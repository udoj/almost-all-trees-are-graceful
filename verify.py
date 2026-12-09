"""Rebuild the proof, replay it, and verify the companion index against the paper."""
from pathlib import Path
import argparse
import csv
import os
import re
import subprocess
import sys

os.chdir(Path(__file__).resolve().parent)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--paper-only", action="store_true",
                    help="Check the source and index against the saved trace without running Lean.")
args = parser.parse_args()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


body, end, _ = Path("TreeClasses.tex").read_text().partition(r"\end{document}")
require(end, "The manuscript has no end-of-document marker.")
# Compare the two 28-entry rows and the omitted residues with the Lean lists.
slots = Path("Graceful/PendantChecks.lean").read_text()
rows = re.findall(r"\[([LH] [^\]]+)\]", slots.split("def row :")[1].split("set_option")[0])
superscripts = re.findall(r"\[([0-7, ]+)\]", slots.split("def number ")[1].split("row.getD")[0])
require(len(rows) == len(superscripts) == 2, "Cannot locate the two rows in PendantChecks.")
for i, key in enumerate(("j=0", "j>0")):
    positions = re.findall(r"([LH]) \(?(-?\d+)\)?", rows[i])
    numbers = superscripts[1-i].replace(" ", "").split(",")
    lines = [line for line in body.splitlines() if line.startswith(r"\(" + key + r"\)&")]
    printed = re.findall(r"([LR])_\{(-?\d+)\}\^\{(\d)\}", "".join(lines))
    require(len(positions) == len(numbers) == len(printed) == 28, f"Row length error for {key}.")
    expected = [(side.replace("H", "R"), d, a) for (side, d), a in zip(positions, numbers)]
    require(expected == printed, f"Periodic table mismatch for {key}.")
residues = re.findall(r"\[([\d,]+)\]", slots.split("def free :")[1].split("theorem free_bounds")[0])
require(len(residues) == 2 and all("R_" + side + r"=\{" + row + r"\}" in body
        for side, row in zip("-+", residues)), "Incorrect omitted residues.")
print("All 56 entries of the periodic table and both residue sets agree with the Lean lists.")

if not args.paper_only:
    subprocess.run([sys.executable, "-u", "check.py"], check=True)
else:
    print("Using the recorded dependency trace. Lean was not run.")

graph = {}
owner = {}
for line in Path("trace.tsv").read_text().splitlines():
    module, name, targets = line.split("\t")
    require(name not in graph, f"Duplicate declaration {name}.")
    graph[name] = set(targets.split())
    owner[name] = module

root = "almost_all_trees_up_to_isomorphism"
def closure(start):
    pending = list(start)
    seen = set()
    while pending:
        name = pending.pop()
        if name not in seen:
            require(name in graph, f"Missing declaration {name}.")
            seen.add(name)
            pending.extend(graph[name])
    return seen


roots = ['almost_all_trees_up_to_isomorphism', 'graceful_with_two_densities', 'RandomTree.Prune.obstruction', 'RandomTree.Rounding.round_average', 'RandomTree.Prune.distance_bounds', 'RandomTree.Prune.stability_by_edits']
extras = ['SeparatorBound', 'Pools', 'Peeling', 'TwoDensities', 'EveryRoot', 'DegreeTail', 'Obstruction', 'AverageRounding', 'Move', 'Repairs', 'Distance']
main_used = closure([root])
seen = closure(roots)
for name in roots:
    print(f"{name} uses {len(closure([name]))} project declarations.")
require(not {owner[n] for n in main_used}.intersection(extras), "Unexpected dependency of the main proof.")
require(seen == set(graph), "Trace contains unreachable declarations.")
require(owner[root] == "TreeClasses", "Unexpected module for the public theorem.")

# Guard the trimmed supporting library against unused additions.
proof_names = {line.split()[-1] for line in Path("Audit.lean").read_text().splitlines()
               if line.startswith("#print axioms ")}
require(proof_names <= seen, "Unused audited result: " + ", ".join(sorted(proof_names - seen)))
source_modules = {"Graceful." + path.stem for path in Path("Graceful").glob("*.lean")}
require(set(extras) <= set(owner.values()), "Unused supplementary module.")
used_modules = set(owner.values()) - {"TreeClasses", *extras}
require(source_modules == used_modules, "Project modules and used modules differ.")
print(f"All {len(proof_names)} listed results and {len(source_modules)+len(extras)} supporting modules occur in the trace.")

labels = set(re.findall(r"\\label\{([^{}]+)\}", body))
require(all(t in ("#1", "#2") or t in labels for t in re.findall(r"\\(?:eqref|ref|sref|pref|tref|lref)\{([^{}]+)\}", body)),
        "Unresolved article reference.")

# The paper gives a single project pointer. Its detailed references live in the companion.
with Path("index.tsv").open(newline="", encoding="utf-8") as source:
    reader = csv.DictReader(source, delimiter="\t")
    require(reader.fieldnames == ["article_label", "module", "declaration"], "Invalid index.tsv header.")
    entries = list(reader)
indexed = {item["declaration"] for item in entries}
require(entries and len(indexed) == len(entries), "Empty index or duplicate declarations.")

page_rows = re.findall(
    r"^\| (Theorem|Lemma|Proposition|Section|Appendix|Equation) [^|]+ \| "
    r"\[(\d+)\]\(TreeClasses\.pdf#page=(\d+)\) \| "
    r"\[`([^`]+)`\]\(([^)#]+)#L(\d+)\) \|$",
    Path("INDEX.md").read_text(), re.M)
locations = {}
for kind, page, target_page, name, file, line in page_rows:
    require(page == target_page and int(page) >= 1, f"Invalid PDF page link for {name}.")
    require(name not in locations, f"Duplicate reference to {name} in INDEX.md.")
    locations[name] = (kind, file, int(line))
require(set(locations) == indexed, "INDEX.md and index.tsv cover different declarations.")

for item in entries:
    key, module, name = (item[field] for field in ("article_label", "module", "declaration"))
    require(key in labels, f"Missing LaTeX label {key}.")
    require(name in main_used and owner[name] == module, f"Invalid dependency {module}: {name}.")
    kind, file, line = locations[name]
    require(file == module.replace(".", "/") + ".lean", f"Incorrect Lean file for {name}.")
    lines = Path(file).read_text().splitlines()
    require(1 <= line <= len(lines) and name.rsplit(".", 1)[-1] in lines[line-1],
            f"Incorrect source line for {name}.")
    if kind in ("Lemma", "Theorem", "Proposition"):
        marker = r"\\begin\{" + kind.lower() + r"\}(?:\[[^\]]+\])?"
    elif kind in ("Section", "Appendix"):
        marker = r"\\(?:sub)*section\{[^}]+\}"
    else:
        marker = r"\\begin\{equation\}"
    require(re.search(marker + r"\s*\\label\{" + re.escape(key) + r"\}", body),
            f"Incorrect result type for {key}.")
required = {"Unrooted." + n for n in ("two_tests", "few_copies", "many_visits", "bad_roots",
                                      "unrooted_count", "bounds", "limits")}
required.update("Unrooted.Matching." + n for n in ("prepare_numbers", "prepare_family",
                "prepare_first", "path_partition", "placement", "complete"))
require(required <= seen, "An intermediate proof is missing from the dependency trace.")
require(required <= indexed, "Incomplete references to TreeClasses.lean.")
print(f"All {len(entries)} companion index entries match manuscript labels and Lean source locations,")
print(f"and all occur in the dependency graph of {root}.")
