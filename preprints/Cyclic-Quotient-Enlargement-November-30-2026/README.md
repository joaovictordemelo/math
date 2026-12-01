# Cyclic Quotient Enlargement, Translation-Graph Presentations and Finite-Structure Results in Loop Theory

Preliminary manuscript for João Víctor de Mello, 30 November 2026. No claim of priority or peer-review acceptance.

- `paper.pdf`: compiled seven-page manuscript.
- `paper.tex`: LaTeX source. Build with `pdflatex paper.tex` twice.
- `verify_witnesses.py`: standard-library-only exact checks of the F7 nonassociativity witness and the two order-14 Latin squares. Run `python3 verify_witnesses.py`.
- `f14.csv`, `g14.csv`: verified order-14 tables; indices 0–10 denote Z/11, and 11–13 denote the infinity symbols. No header; row and column order is 0–13.

The Python checks are finite certificates, not a formal verification of the general mathematical theorems. No Lean certification is claimed. The manuscript separates the derived Latin operation from the exact quasigroup-core question and does not claim to resolve every open problem.
