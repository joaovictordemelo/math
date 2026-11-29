# Radial Layers and Maximum-Leaf Spanning Trees

**A Proof and Strengthening of Graffiti.pc Conjecture 157** — João Víctor de Mello, November 29, 2026. Developed with AI assistance.

## Result

The paper proves the full statement of Conjecture 157 in Ermelinda DeLaVina's *Written on the Wall II* (announced August 8, 2005, listed open in the November 6, 2026 PDF, p. 90). The proof also establishes a stronger bound attained by all complete graphs of order at least three. The argument is elementary; historical priority and independent acceptance are not asserted.

[Original catalogue (PDF)](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf)

## Contents and verification status

- `paper.pdf`: complete mathematical proof and sharpness example.
- `paper.tex`: editable LaTeX source; compile with `pdflatex paper.tex` twice.
- `verify_examples.py`: finite verification of the BFS construction and inequalities, using NetworkX's graph atlas and complete graphs. See `verification.txt` for the actual run. This is not a universal computational proof.
- `lean/Main.lean`: uncompiled Lean 4/mathlib draft for the abstract finite-set counting lemmas and maximal-depth observation. The existence of a BFS spanning tree, graph-specific edge enumeration and maximum-leaf definition have not yet been formalized. It must not be described as a complete machine-checked proof.

## Reproduce the checks

```sh
python3 -m pip install networkx
python3 verify_examples.py
```

To try the Lean draft, copy `lean/Main.lean` into an existing Lean 4 project with mathlib installed and execute `lake env lean Main.lean` from that project's root. No Lean compilation was available in the preparation environment. No claim that the Lean source compiles is made.

## Status

Complete written proof, pending external review. Historical originality has not been confirmed. The catalogue's dated open label should not be treated as proof that no previous solution exists.
