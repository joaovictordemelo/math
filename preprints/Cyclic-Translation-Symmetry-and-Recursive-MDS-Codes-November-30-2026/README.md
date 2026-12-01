# Cyclic Translation Symmetry and Explicit Recursive MDS Codes of Orders 14 and 18

**João Víctor de Mello — November 30, 2026**  
Mathematical preprint, version 1.0.

## Main result

This note gives explicit recursively 1-differentiable quasigroups of orders 14 and 18. The multiplication operation and its first recursive derivative `D(x,y) = y*(x*y)` are Latin squares. The associated full recursive codes have parameters `[4,2,3]_14` and `[4,2,3]_18`. Together with the known cases, this gives the existence statement for every alphabet size at least two other than 2 and 6.

The manuscript derives a finite difference criterion and gives a direct proof. A public report of solutions at these two orders predates this note; no priority or inequivalence claim is made.

## Files

- `paper.pdf`: compiled mathematical preprint.
- `paper.tex`: complete LaTeX source with references.
- `verify.py`: standalone certificate verifier (standard library only).
- `data/`: multiplication, derivative and codeword CSV certificates for orders 14 and 18. For order `q`, the integer `q-1` represents infinity. CSV rows and columns are in increasing label order; codewords have four coordinates and no header.
- `verification.txt`: output of the verification run.

## Reproduce

```sh
python3 verify.py
python3 verify.py --export data
```

The verifier checks both permutation criteria, every row and column of the two tables, translation equivariance, every pair of coordinate projections, and the exact minimum Hamming distance. No solver or external dependency is required.

Build the PDF using a standard TeX Live installation:

```sh
pdflatex paper.tex
pdflatex paper.tex
```

## References and scope

- Couselo, González, Markov and Nechaev (1998), *Recursive MDS-codes and recursively differentiable quasigroups*.
- Markov et al. (2009), *Pseudogeometries with clusters and an example of a recursive [4,2,3]42-code*.
- Klimov (2026), [arXiv:2604.01105](https://arxiv.org/abs/2604.01105).
- Earlier public certificates: [taggarttufte/algebra-hunt](https://github.com/taggarttufte/algebra-hunt), `verify/W20-q14-q18/`.

The explicit witnesses are verified here; the full existence spectrum invokes the cited prior results. Historical novelty and isomorphism or isotopy comparisons with earlier witnesses are not established. This is a preprint, not a peer-reviewed publication.
