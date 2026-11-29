# Universal Campbell–Hausdorff Series for Analytic Bol Loops

**Intrinsic exterior-algebra reconstruction** (preliminary manuscript, November 29, 2026).

## Main result

Given an exponential-transversal model of an analytic left Bol loop with tangent operations `b` and `T`, the paper gives a convergent, degree-by-degree rational recursion for its multiplication, independent of the chosen realization. The paper uses the Lie-theoretic representation as input and explicitly states its scope. The novelty and equivalence to the exact 1999 open question have not been independently established.

## Files

- `paper.pdf` — compiled three-page manuscript.
- `paper.tex` — LaTeX source.
- `BolCampbellHausdorff.lean` — proposed core-Lean proof of the elementary complementary projection identities; not a formalization of the full analytic theorem. Not compiler-tested.
- `verify.py` — exact rational verification of the Dynkin identity on homogeneous classical BCH coefficients through degree 7.
- `verification.txt` — observed Python output.

## Local verification

Run from this folder:

```sh
python3 verify.py
pdflatex paper.tex
pdflatex paper.tex
elan toolchain list
```

Use an already installed Lean 4 toolchain, replacing `VERSION` with its exact installed name:

```sh
elan run VERSION lean BolCampbellHausdorff.lean
```

No Lake project, Mathlib, or new toolchain is required by the supplement. No claim of Lean compiler certification is made. A successful Lean check covers only the stated projection lemmas. The Python check is also limited in scope and does not establish convergence.

## Research status

The manuscript provides a proof of the stated reconstruction theorem. Related work includes formal exponential factorization (arXiv:math/9908151) and the general nonassociative BCH formula (arXiv:1605.00953). Independent expert review and publication-priority verification remain pending.
