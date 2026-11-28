# Minimal Isotopic Universality of Loops and Counterexamples to Parastrophic Containment

**Author:** João Víctor de Mello  
**Date:** November 28, 2026  
**Status:** proposed resolution; mathematical preprint and uncompiled Lean formalization draft.

## Problem

The two questions attributed to Tomáš Kepka and Petr Němec (Loops ’03, Prague, 2003) are listed in [Wikipedia's open-problem list](https://en.wikipedia.org/wiki/List_of_problems_in_loop_theory_and_quasigroup_theory#Minimal_isotopically_universal_varieties_of_quasigroups). They ask whether loops form a minimal isotopically universal variety and whether every isotopically universal quasigroup variety contains the loop variety or one of its parastrophes.

The manuscript proposes **yes** to the first question and **no** to the second, under the usual nonempty, unrestricted quasigroup convention (not a finite-only version). It gives a complete mathematical argument using restricted direct powers and a concrete equational counterexample. Priority and peer review are pending.

## Contents

| File | Purpose |
| --- | --- |
| `paper.pdf` | Four-page manuscript |
| `paper.tex` | Editable LaTeX source |
| `IsotopicUniversality.lean` | Lean 4 candidate proofs, including both general arguments and all six finite witnesses |
| `lean-toolchain`, `lakefile.toml` | Reproducible Lean/Mathlib version pins |
| `verify_witnesses.py` | Independent exhaustive Python check of the finite witnesses |
| `.github/workflows/lean.yml` | CI for Python and Lean compilation (for a repository-root installation) |

## Theorem map

| Lean declaration | Statement |
| --- | --- |
| `loops_universal` | Every nonempty quasigroup has a loop isotope |
| `minimality` | A homomorphic-image-closed, isotopically universal class contained in loops contains every loop |
| `W_equational` | On nonempty quasigroups, the counterexample class is specified by two identities |
| `W_universal` | Every nonempty quasigroup has an isotope in the counterexample class |
| `excludes_all_parastrophes` | For each parastrophe an explicit finite loop has a parastrophe outside the class |

All these declarations are in namespace `IsotopicUniversality`. Varieties are handled through their defining equations and the standard closure property of equational classes. The minimality theorem explicitly assumes closure under surjective multiplication homomorphisms, which is justified for varieties by `hom_preserves_divisions` and the standard equational argument. The general results are universe-polymorphic; finite witnesses use `Fin 3` and `Fin 5`. The source uses no intentionally admitted lemmas or newly declared axioms.

## Reproduce

Install [Elan](https://github.com/leanprover/elan), then run in this directory:

```sh
python3 verify_witnesses.py
lake update
lake exe cache get
lake build
lake env lean IsotopicUniversality.lean
```

The final command prints the axiom dependencies of the principal theorems. Inspect them and require that `sorryAx` is absent. The initial dependency download requires internet access. To reproduce the manuscript: `pdflatex paper.tex` twice.

**Verification status at packaging:** PDF compilation and the Python checks succeeded. Lean is not installed in the preparation environment, and external downloads were unavailable. No successful Lean build, CI run or kernel verification is claimed; elaboration errors may require correction. A successful build and independent mathematical review are prerequisites for claiming formal verification. The original conference proceedings and novelty have not been independently verified.

## Suggested Git submission

Folder name (following the dated preprint convention):

`Minimal-Isotopic-Universality-of-Loops-and-Parastrophic-Containment-November-28-2026`

Commit title:

`Add proposed resolution of Kepka–Němec isotopic universality questions and Lean draft`

For an existing preprints repository, copy this directory into `preprints/` under the suggested name and commit it. The workflow in this package assumes a standalone repository. For a nested preprint, relocate the workflow to the repository-root `.github/workflows/` and set the job's default working directory to the preprint folder; also set the upload-artifact path relative to the repository root. Alternatively run the Lean commands locally in the preprint directory.

This package is prepared for submission; it has not been pushed to GitHub. No software or manuscript license is assigned without the author's approval.
