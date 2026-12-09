"""Run via lake env python3 verify.py with the pinned dependencies installed."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from graphlib import TopologicalSorter
import os
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
os.chdir(root)
version = subprocess.check_output(["lean", "--version"], text=True).strip()
if "version 4.19.0," not in version:
    raise SystemExit("Use the pinned Lean 4.19.0 toolchain.")
print(version, flush=True)
sources = [*sorted(Path("Graceful").glob("*.lean")), Path("Graceful.lean")]
extras = ['SeparatorBound', 'Pools', 'Peeling', 'TwoDensities', 'EveryRoot', 'DegreeTail', 'Obstruction', 'AverageRounding', 'Move', 'Repairs', 'Distance']
modules = {str(p.with_suffix("")).replace(os.sep, "."): p for p in sources}
deps = {name: re.findall(r"^import (Graceful(?:\.\w+)*)$", path.read_text(), re.M)
        for name, path in modules.items()}
ordered = []


def visit(name):
    if name in ordered:
        return
    for other in deps[name]:
        visit(other)
    ordered.append(name)


visit("Graceful")
if set(ordered) != set(modules):
    raise SystemExit("A project module is missing from the root import.")
for p in sources + [Path("TreeClasses.lean")] + [Path(m + ".lean") for m in extras]:
    if re.search(r"\b(axiom|sorry|admit|native_decide|implemented_by|unsafe)\b", p.read_text()):
        raise SystemExit(f"Check proof source {p}.")
checks = [line for line in Path("Audit.lean").read_text().splitlines()
          if line.startswith("#print axioms ")]
public = sum(len(re.findall(r"^(?:@\[.*?\] )?(?:theorem|lemma) ", p.read_text(), re.M))
             for p in sources + [Path("TreeClasses.lean")] + [Path(m + ".lean") for m in extras])
if len(checks) != public or len(set(checks)) != public:
    raise SystemExit("Update the audit list.")
jobs = max(1, int(os.getenv("LEAN_JOBS", "3")))
env = os.environ.copy()
env["LEAN_NUM_THREADS"] = os.getenv("LEAN_THREADS_PER_JOB", "2")
cmd = ["lean", "-DwarningAsError=true"]


def build(name):
    p = modules[name]
    subprocess.run(cmd + ["-o", str(out / p.with_suffix(".olean")), str(p)],
                   env=env, check=True)
    return name


with tempfile.TemporaryDirectory() as folder:
    out = Path(folder)
    (out / "Graceful").mkdir()
    env["LEAN_PATH"] = folder + os.pathsep + env.get("LEAN_PATH", "")
    queue = TopologicalSorter(deps)
    queue.prepare()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        running = set()
        while queue.is_active():
            running.update(pool.submit(build, m) for m in queue.get_ready())
            finished, running = wait(running, return_when=FIRST_COMPLETED)
            for future in finished:
                m = future.result()
                print("Checked", modules[m], flush=True)
                queue.done(m)
    print("Checking TreeClasses.lean", flush=True)
    statement = subprocess.run(cmd + ["-o", str(out / "TreeClasses.olean"), "TreeClasses.lean"],
                               env=env, check=True, stdout=subprocess.PIPE, text=True)
    print(statement.stdout, end="", flush=True)
    if not re.search(r"'almost_all_trees_up_to_isomorphism' depends on axioms:\s*\[propext, Classical.choice, Quot.sound\]",
                     statement.stdout):
        raise SystemExit("Unexpected axiom report for the public statement.")
    print("Checked the public axiom report.", flush=True)
    reports = {"DegreeTail": "graceful_with_two_densities", "Obstruction": "RandomTree.Prune.obstruction",
               "AverageRounding": "RandomTree.Rounding.round_average"}
    for m in extras:
        res = subprocess.run(cmd + ["-o", str(out / (m + ".olean")), m + ".lean"],
                             env=env, check=True, stdout=subprocess.PIPE, text=True)
        print("Compiled", m + ".lean", flush=True)
        print(res.stdout, end="", flush=True)
        if m in reports:
            expected = f"'{reports[m]}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if expected not in res.stdout:
                raise SystemExit(f"Unexpected axiom report for {m}.")
        if m == "Distance":
            for name in ("RandomTree.Prune.distance_bounds", "RandomTree.Prune.stability_by_edits"):
                if f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in res.stdout:
                    raise SystemExit(f"Unexpected axiom report for {name}.")
    replay = subprocess.run(cmd + ["--run", "Replay.lean"] + ordered + ["TreeClasses"] + extras,
                            env=env, check=True, stdout=subprocess.PIPE, text=True)
    print(replay.stdout, end="", flush=True)
    if f"Lean's axiom collector reached all {len(checks)} listed theorems from the six public theorems." not in replay.stdout:
        raise SystemExit("Incomplete axiom traversal.")
    result = subprocess.run(cmd + ["--run", "Trace.lean"] + ordered + ["TreeClasses"] + extras,
                            env=env, check=True, stdout=subprocess.PIPE, text=True)
    trace = sorted(result.stdout.splitlines())
    if not trace or not all(line.count("\t") == 2 for line in trace):
        raise SystemExit("Malformed dependency report.")
    Path("trace.tsv").write_text("\n".join(trace) + "\n")
    print("Traced",len(trace),"declarations used by the six public theorems.",flush=True)
