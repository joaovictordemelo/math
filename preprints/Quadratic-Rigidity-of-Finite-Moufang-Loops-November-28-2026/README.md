# Quadratic Rigidity of Finite Moufang Loops via Translation Operator Stability

Preliminary manuscript, 28 November 2026. Proposed author: João Víctor de Mello.

## Mathematical statement

Let `M` and `N` be finite Moufang loops on a common set of cardinality `n`, and let `D` be the number of differing multiplication-table entries. If `28 * D < n * n`, there is an identity- and multiplication-preserving bijection from `M` to `N`. In particular the class of finite Moufang loops is quadratic with constant `1/28`.

The proof in `paper.pdf` is self-contained. The question is attributed to Aleš Drápal at Loops '99 in the [Wikipedia problem list](https://en.wikipedia.org/wiki/List_of_problems_in_loop_theory_and_quasigroup_theory#Are_two_Bol_loops_with_similar_multiplication_tables_isomorphic). This is the existence-of-a-positive-constant problem, not the quarter-table conjecture for Moufang 2-loops. Publication priority and independent review have not been established.

## Files

- `paper.pdf`: compiled four-page preprint.
- `paper.tex`: editable LaTeX source (bibliography embedded).
- `MoufangRigidity.lean`: proposed end-to-end Lean 4 source, using Mathlib.
- `lakefile.toml`, `lean-toolchain`: project configuration pinned to Lean/Mathlib v4.19.0.
- `.github/workflows/lean.yml`: GitHub Actions build check (not yet run).

## Lean verification status

**Uncompiled draft.** No Lean or Lake executable was available in the preparation environment, and GitHub could not be reached from that environment. The Lean source is intended to prove the entire statement, not merely assert it. It contains no explicit `sorry`, `admit`, or custom `axiom` declarations. This does not guarantee that the file elaborates: syntax, API usage or tactic failures may need repair. Do not describe this as machine-verified until a successful build and dependency audit have been obtained. The manuscript's ordinary mathematical proof is independent of the proposed formalization.

## Run on macOS/Linux

Install Elan if you do not already have it:

```sh
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
source "$HOME/.elan/env"
```

From the extracted directory containing `lakefile.toml`:

```sh
lake update
lake exe cache get
lake build
lake env lean MoufangRigidity.lean
```

The last command includes `#print axioms moufang_quadraticity_unital`. Inspect its output: no `sorryAx` or newly introduced assumptions should appear. Standard Lean axioms such as `Classical.choice`, `propext` and `Quot.sound` may appear. The `.github/workflows/lean.yml` file performs a build on pushes and pull requests if the directory contents are put at the root of a GitHub repository.

## Lean proof map

| Manuscript | Lean declaration |
|---|---|
| Moufang identity and flexibility | `MoufangTable.middle`, `MoufangTable.flex` |
| Translation identities | `MoufangTable.L_mul`, `MoufangTable.R_mul` |
| Bi-invariant Hamming distance | `dist_triangle`, `dist_pre`, `dist_post`, `dist_inv` |
| Separation | `pair_separation` |
| Product stability | `product_bound` |
| Averaging and matching | `MoufangTable.partner`, `left_sum`, `right_sum`, `exists_match` |
| Main theorem | `moufang_quadraticity` |
| Identity-preserving isomorphism | `moufang_quadraticity_unital` |

All names above are in the `MoufangRigidity` namespace. The internal metric is `n` times the ordinary (unnormalized) Hamming distance, so its unit separation for one translation is `n*n`.

## Compile the paper

```sh
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Suggested repository name: `Quadratic-Rigidity-of-Finite-Moufang-Loops-November-28-2026`.
