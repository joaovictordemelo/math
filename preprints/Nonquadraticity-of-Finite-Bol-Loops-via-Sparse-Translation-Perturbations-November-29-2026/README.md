# Nonquadraticity of Finite Bol Loops via Sparse Translation Perturbations

Preliminary research note, 29 November 2026. Author (as designated for the manuscript): João Víctor de Mello.

## Main result
For every integer m ≥ 2, there are nonisomorphic finite left Bol loops of order n = 2^(m+1) with multiplication-table Hamming distance exactly n. Thus no universal positive quadratic lower bound on distance exists for nonisomorphic finite Bol loops. Opposite multiplication gives the corresponding right Bol result.

The construction uses V = F₂^m and Q = V × F₂, with product

`(x,s)*(y,t) = (x+y, s+t + [x=e₁] y₂)`.

Compare with the elementary abelian group on the same set. The correction is linear in y, which yields the left Bol identity by cancellation in characteristic two. The group is commutative and the modified loop is not. Exactly n entries differ.

## Contents
- `paper.tex`: complete algebraic proof in LaTeX.
- `verify.py`: dependency-free exhaustive checks for selected finite orders.
- `verification.txt`: output from the exhaustive Python checks.
- The repository-level `.github/workflows/verify-bol-loop-nonquadraticity.yml` runs the checks automatically when this preprint changes.

Run `python3 verify.py` from this directory. Compile the manuscript with `pdflatex paper.tex` if a TeX distribution is installed. The finite checks illustrate the theorem; the proof for all m is algebraic.

## Status and references
The question is listed in [Wikipedia's loop theory problems](https://en.wikipedia.org/wiki/List_of_problems_in_loop_theory_and_quasigroup_theory), attributed to Aleš Drápal (1999). Related constructions and distance examples predate this note: see P. Vojtěchovský, [A class of Bol loops with a subgroup of index two](https://dml.cz/handle/10338.dmlcz/119465), and H. Kiechle, [Relatives of K-loops: Theory and examples](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/CMUC/pdf/cmuc0002/kiechle.pdf). Publication priority for the precise distance conclusion remains unverified. No claim of first discovery, peer review, or machine-checked universal proof is made. This note was inspired by the companion preliminary manuscript *Quadratic Rigidity of Finite Moufang Loops via Translation Operator Stability* (28 November 2026).
