# An Averaging Proof of the Cyclic Interval Conjecture for Odd Cycles

**João Víctor de Mello — 2 December 2026**

This repository contains a written proof of Conjecture 2.41 in Fokam Souop Rigobert and Bitjoka Laurent, [arXiv:2606.29391](https://arxiv.org/abs/2606.29391), and [MathDB problem #375643](https://mathdb.com/p/375643/cyclic-interval-conjecture-for-odd-cycles).

## Results

For every odd `m = 2d + 1` and every nonempty proper subset `A` of `Z/mZ`, there is a cyclic interval `W` of length `d` or `d+1` satisfying

$$|W\triangle A| < \min(|W|, m-|W|).$$

For intervals of length `l`, the sum of intersection sizes over all translations is `l * |A|`. Choose length `d` when `|A|` is odd and `d+1` when it is even. In each case integrality implies that some interval has symmetric-difference size at most `d-1`.

The graph-theoretic consequence (using the reduction in Theorem 2.40 of the original preprint) is

$$k_{\min}(C_{2d+1})=2d$$

for **binary** Cayley graphs, not arbitrary finite abelian Cayley graphs.

## Files

| File | Contents |
|---|---|
| [`paper.pdf`](paper.pdf) | Two-page mathematical manuscript |
| [`paper.tex`](paper.tex) | LaTeX source |
| [`Submission.lean`](Submission.lean) | Lean 4 formalization draft of the cyclic interval inequality |
| `lean-toolchain`, `lakefile.toml` | Lean and mathlib v4.19.0 project |
| `tests/check_intervals.py` | Independent exhaustive finite test |
| `tests/results.txt` | Recorded test output through odd order 19 |
| `.github/workflows/verify.yml` | Automated build and finite-test workflow |

## Verification status

- Written proof: complete elementary argument, awaiting independent mathematical review.
- Finite testing: passed for all 699,030 nonempty proper subsets across odd orders 3 through 19. This is supplementary, not a proof.
- Lean: **uncompiled draft**. No Lean executable was available at preparation time. The source attempts the general cyclic interval inequality with no proof placeholders or custom axioms. It does not formalize the graph-embedding corollary. Compilation may require corrections. Do not claim machine verification until the build succeeds and the axiom report has been reviewed.
- Historical priority: not established by independent literature review.

## Build locally

With [elan](https://github.com/leanprover/elan) installed:

```sh
lake update
lake exe cache get
lake build
lake env lean Submission.lean
```

The main declaration is `CyclicInterval.cyclic_interval_conjecture`. It expresses cyclic intervals as translates of the initial interval in `ZMod (2*d+1)`; `mismatch` is the symmetric difference.

To reproduce the finite check (Python 3.10+):

```sh
python3 tests/check_intervals.py --max-order 19
```

To rebuild the paper with a LaTeX installation:

```sh
pdflatex paper.tex
pdflatex paper.tex
```

## MathDB attachment

Publish this directory as a standalone public GitHub repository so that `Submission.lean` is at the repository root. Run the Lean workflow and review the result before submitting the public repository URL to MathDB. No repository has been published by this package itself.
