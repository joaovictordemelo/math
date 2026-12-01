# Strongly connected counterexamples to the secure domination conjecture

Research note · 1 December 2026

**Result:** Both inequalities in Conjecture 6.4 of Manrique, Ebadi and Ebrahimi (2015) are false, even for strongly connected oriented graphs.

- Problem: [MathDB #330096](https://mathdb.com/p/330096/the-secure-domination-conjecture-for-digraphs-with-minimum-s)
- Original statement and definitions: [arXiv:1503.04048v1](https://arxiv.org/abs/1503.04048)
- Full typeset proof: [paper.pdf](paper.pdf) ([LaTeX source](paper.tex))
- Exact finite verification: [verify.py](verify.py) ([recorded output](verification.txt))

## Statement and conventions

The minimum semidegree of a digraph is the minimum of its minimum indegree and minimum outdegree. The conjecture asserts that positive minimum semidegree implies both secure out-domination parameters are at most the ceiling of 2n/3.

A set S is out-dominating when every vertex outside S receives an arc from S. An OSODS is an out-dominating set in which each outside vertex v admits a defender u in S with an arc u → v and the exchange S − u + v still out-dominates. An ISODS instead requires v → u, with the same exchange condition. Their minimum cardinalities are γ_oso and γ_iso. These are Definitions 1.3 and 1.4 in the cited paper.

## The elementary disconnected counterexample

A directed four-cycle has both parameters equal to 3. An out-dominating set cannot omit two adjacent vertices; if two opposite vertices are omitted, either kind of required exchange destroys out-domination. Any three vertices form a secure set in both senses.

Both parameters are additive over disjoint unions, because all domination and defense operations stay in their own component. Thus three disjoint directed four-cycles have n = 12, minimum semidegree 1, and both parameters equal to 9 > 8 = ceil(2n/3). This observation follows also from Propositions 2.9 and 5.9 of the original paper; no priority claim is made for it.

## Strongly connected family

For any integer t ≥ 1, let D_t consist of t directed four-cycles

    a_i → b_i → c_i → d_i → a_i   (1 ≤ i ≤ t)

and one additional vertex h. Add the arcs h → a_i and b_i → h for every i, and no other arcs. Then D_t has 4t+1 vertices, 6t arcs and minimum semidegree 1. Every cycle reaches h, and h reaches every cycle, so D_t is strongly connected.

**Theorem.** γ_oso(D_t) = γ_iso(D_t) = 3t for every t ≥ 1.

**OSODS lower bound.** Let S be an OSODS. In any block, the opposite pair a_i,c_i cannot both be omitted: defending c_i requires exchanging b_i for c_i, leaving b_i without its only in-neighbor a_i. Similarly b_i,d_i cannot both be omitted: defense of d_i by c_i leaves c_i undominated. Two adjacent omitted vertices must form the pair d_i,a_i, because only a_i has an external in-neighbor. Three omissions are impossible since they contain an opposite pair. If d_i,a_i are omitted, h is selected and must defend a_i. There cannot be two such blocks, since exchanging h for a_i would leave a_j undominated in the other block. Thus each block contributes at least three selected vertices, with at most one exception contributing two, and in the exceptional case h is selected. Hence |S| ≥ 3t.

**ISODS lower bound.** Again, adjacent omissions must be d_i,a_i, which is impossible because d_i has no selected out-neighbor. If a_i,c_i are omitted, defending a_i by b_i leaves c_i undominated after the exchange. If b_i,d_i are omitted, defending d_i by a_i leaves b_i undominated. These cases exhaust all pairs. Each block contributes at least three selected vertices, proving |S| ≥ 3t.

**Common upper bound.** Take S = union of {a_i,b_i,c_i} over all i. The omitted vertices d_i receive arcs from c_i, and h receives arcs from all b_i. For OSODS, defend d_i by c_i (which is subsequently dominated by b_i), and defend h by b_1 (which is subsequently dominated by a_1). For ISODS, defend d_i by a_i (which is subsequently dominated by d_i), and defend h by a_1 (which is subsequently dominated by h). All other outside vertices remain dominated in each exchange. Hence S is secure in both senses and has size 3t. This completes the proof.

For t ≥ 5 we have ceil(2(4t+1)/3) < 3t. In particular, D_5 has n = 21 and both domination numbers 15 > 14. The ratios tend to 3/4 as t tends to infinity. This proves both assertions false, including with strong connectivity added.

## Reproduce the exact checks

Python 3.10+; no external packages needed:

```sh
python3 verify.py
```

The verifier examines all subsets (with safe pruning when the size cannot improve a minimum, or when a set is not dominating). It independently computes both parameters, verifies the graph hypotheses, and checks explicit witnesses. The largest case uses 2^21 = 2,097,152 subsets. The output in `verification.txt` was obtained by actually executing the program. The CI workflow reruns these checks on pushes and pull requests.

To rebuild the typeset paper with a TeX installation:

```sh
pdflatex -halt-on-error paper.tex
pdflatex -halt-on-error paper.tex
```

## Lean / MathDB automatic verification

The original MathDB page did not expose a linked official Lean target when checked. The file `lean/Counterexample.lean` is an **uncompiled standalone candidate** using finite Boolean enumeration of the 12-vertex example. It is not a verified formalization of the MathDB target. Lean was unavailable in the preparation environment. To attempt the standalone check with the pinned toolchain:

```sh
lean lean/Counterexample.lean
```

No official root-level `Submission.lean` is claimed or supplied. To attach a machine-checked MathDB solution, obtain the official formal statement and its required environment, prove the exact expected theorem in `Submission.lean` at the repository root, and check it with the specified Lean version. Python verification and a standalone Lean candidate are not equivalent to MathDB acceptance.

## Publication and priority

This is a mathematical disproof of the two bounds, not a priority claim. The elementary disconnected disproof is implicit in the 2015 paper's own cycle formulas. The stronger strongly connected family has an elementary proof here, but its historical originality has not been independently established. The related parameter γ_so is not treated.
