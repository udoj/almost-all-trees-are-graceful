# Almost all trees are graceful

Jonathan Dumas · Ubisoft, Montreal, Canada · [jonathan.dumas@ubisoft.com](mailto:jonathan.dumas@ubisoft.com)

[Paper](TreeClasses.pdf) · [LaTeX](TreeClasses.tex) · [Main theorem](TreeClasses.lean#L388) · [Section 8 and rounding](Changes.md) · [Index of the main proof](INDEX.md)

Theorem 1.1 counts unrooted trees up to isomorphism. For some c > 0 and all sufficiently large n, at most a proportion exp(−cn) of the classes on n vertices fail to admit a graceful labelling with zero at every prescribed vertex. Each vertex may have its own labelling. The theorem gives the two limits for graceful and 0-rotatable classes.

[Section 8](TreeClasses.pdf#page=24) studies individual trees. Both theorems in this section use the deterministic labelling theorem in Section 6. Neither uses the enumeration of rooted or unrooted classes. The two families in Theorem 8.2 describe where a possible counterexample may lie. Proximity alone does not give a labelling.

## Where to start

* For the probability space, see the quotient and the three finite images in [TreeClasses.lean](TreeClasses.lean#L388). The cardinalities are taken after identifying isomorphic graphs.
* For the exceptional-root estimate, [Lemma 3.1](TreeClasses.pdf#page=4) bounds the total weight of bad roots by the weight of bad roots satisfying the four-edge condition, divided by 1 − z − z². [ShapePrune.lean](Graceful/ShapePrune.lean) proves both the bound and summability when z > 0 and z + z² < 1.
* For the construction, see the structure Unrooted.Matching.Prepared and the proofs of complete and placement in [TreeClasses.lean](TreeClasses.lean). The prepared partial labelling works for every extension permitted by its last field. The finite counts and concentration estimates in Section 7 are proved in Lean. The paper states several of them without reproducing all the finite calculations.
* For individual trees, [DegreeTail.lean](DegreeTail.lean#L47) states the sufficient condition with the two vertex sets, the degree sum, the labelling and the edge bijection all written out. [Distance.lean](Distance.lean#L156) gives the assertion about edge replacements. [Changes.md](Changes.md) explains the definitions and quantifiers.
* The [section index](INDEX.md) links the article to [TreeClasses.lean](TreeClasses.lean) and the supporting modules in [Graceful](Graceful/). The [guide to Section 8 and Appendix A](Changes.md) covers the supplementary results.

## Reproducing the check

Use Python 3.9 or later, Git and the Lean toolchain selected by [lean-toolchain](lean-toolchain). Mathlib and its dependencies are pinned in [lake-manifest.json](lake-manifest.json). In the directory containing this file, run

~~~sh
lake exe cache get
lake env python3 verify.py
~~~

The first command needs access to external dependencies and their build cache. For machines with limited memory the second command can be run as follows.

~~~sh
LEAN_JOBS=1 LEAN_THREADS_PER_JOB=1 lake env python3 verify.py
~~~

A shorter check compares the article with the saved trace. It needs only Python and does not run Lean.

~~~sh
python3 verify.py --paper-only
~~~

Run pdfLaTeX three times to regenerate the paper.

~~~sh
for i in 1 2 3; do pdflatex -no-shell-escape -halt-on-error TreeClasses.tex; done
~~~

## Verification record

The [record](verification.txt) is the output of a clean Lean 4.19.0 build with warnings treated as errors. The verifier built the main project and the 11 supplementary modules in a fresh output directory, then replayed the declarations from all 299 modules over the pinned external dependencies. The axiom report contains propext, Classical.choice and Quot.sound.

* [check.py](check.py) compiles the sources, checks the six axiom reports and invokes the replay and trace programs. It checks the number and uniqueness of the entries in [Audit.lean](Audit.lean).
* [Replay.lean](Replay.lean) replays the project over the external imports. Repeated generated equation theorems must have identical statements and proofs. Unsafe and partial compiler entries are excluded. Any project axiom or any excluded theorem is an error. The kernel accepted 6,204 project declarations. Lean's axiom collector reached all 1,325 listed theorems from the six statements taken together.
* [Trace.lean](Trace.lean) records direct references in compiled types and proofs. [trace.tsv](trace.tsv) lists the owning module, the full name and the immediate project dependencies of each of the 4,815 reachable declarations. External dependencies are leaves. The main theorem alone uses 4,671 project declarations.
* [verify.py](verify.py) checks all 56 entries in the two rows of the table of largest lengths and both sets of omitted residues against the Lean definitions. It also checks the manuscript labels and the Lean source locations in [INDEX.md](INDEX.md) against [index.tsv](index.tsv). Every indexed declaration must occur in the dependency graph of Theorem 1.1.
* To verify file integrity before regenerating any outputs, run the command below in the extracted directory.

~~~sh
sha256sum -c SHA256SUMS
~~~

The kernel certifies formal statements. Checking that the written definitions and theorems express the intended mathematics remains a task for the reader.
