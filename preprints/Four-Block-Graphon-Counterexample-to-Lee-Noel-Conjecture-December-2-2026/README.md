# A Four-Block Graphon Counterexample to the Lee–Noel Paw-Pair Conjecture

Research note — João Víctor de Mello, December 2, 2026.

The explicit rational graphon in `paper.pdf` gives equal red and blue paw densities `8371849/134217728 < 1/16`. Consequently, every nonempty disjoint union of paws is uncommon. This supplies a counterexample to Conjecture 7.1 in [arXiv:2303.09296v3](https://arxiv.org/html/2303.09296v3), numbered Conjecture 46 in the [journal version](https://doi.org/10.37236/12664). See also [MathDB #357766](https://mathdb.com/p/357766/conjecture-that-two-paw-graphs-are-common).

## Files and verification

- `paper.pdf` — mathematical proof.
- `paper.tex` — complete LaTeX source; compile with `pdflatex paper.tex` twice.
- `verify.py` — dependency-free, exact Python certificate. Run `python3 verify.py`.
- `Submission.lean` — optional finite arithmetic certificate; run `lean Submission.lean` in this folder with Lean 4.19.0. Lean was unavailable in the preparation environment, so this file has not been build-tested. It does **not** formalize the graphon integral or the general theorem.

The Python certificate has been executed successfully. The mathematical proof is independent of either program. Priority and independent peer review remain unverified.
