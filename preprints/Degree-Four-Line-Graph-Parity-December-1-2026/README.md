# A six-cycle parity obstruction for the degree-four line-graph conjecture

Research note — 1 December 2026

**Result:** both assertions of Conjecture 1 in Akbar, Akrobotu and Brewer (2021) are false. This note gives self-contained parity certificates. The three-page triangular book counterexample was already identified as non-word-representable at the line-graph level by Mozhui and Krishna (2026, Lemma 10); no priority claim is made for that example. The historical novelty of the proofs and the connected counterexample to the second assertion has not been established.

[Read the paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Exact verifier](verify.py) · [Verification output](verification.txt)

## Problem and definitions

All graphs are finite and simple. The line graph $L(G)$ has the edges of $G$ as vertices, with two vertices adjacent when their corresponding edges meet. A 3-semi-transitive orientation is acyclic and, whenever it contains $a\to b\to c\to d$ and $a\to d$, also contains $a\to c$ and $b\to d$ (the definition in [1], p. 3).

The two assertions in [1, Conjecture 1, p. 9] are:

1. If $\Delta(G)\le4$, then $L(G)$ admits a 3-semi-transitive orientation.
2. If $G$ is planar, non-word-representable, and $\Delta(G)\le4$, then $L(G)$ is word-representable.

A word-representable graph admits a semi-transitive orientation [3], which in particular is 3-semi-transitive. Therefore a failure of 3-semi-transitivity implies non-word-representability. Both properties are hereditary under taking induced subgraphs.

## Lemma: parity of a noncomplete four-cycle

Given an orientation, let $s(x,y)=1$ if $x\to y$, and $-1$ otherwise. Then $s(y,x)=-s(x,y)$.

If $(a,b,c,d,a)$ is a four-cycle whose four vertices do not induce a clique, then a 3-semi-transitive orientation must satisfy

$$s(a,b)s(b,c)s(c,d)s(d,a)=1.$$

**Proof.** An odd number of reversed edges means precisely one or three reversed edges. Reading the cycle in a suitable direction and from a suitable starting vertex gives a directed three-edge path together with a shortcut from its first to its last vertex. At least one of the two possible chords is missing, violating 3-semi-transitivity. Hence the number of reversed edges is even. □

## Theorem 1: an edge in three triangles is an obstruction

Suppose $uv\in E(G)$ and $u,v$ have three distinct common neighbors $w_1,w_2,w_3$. In $L(G)$ label the vertices corresponding to the seven selected edges by

$$e=uv,\qquad A_i=uw_i,\qquad B_i=vw_i\quad (i=1,2,3).$$

The $A_i$ form a triangle, the $B_i$ form a triangle, $e$ is universal in the seven-vertex induced subgraph, and the only edges between the triangles are $A_iB_i$. Additional edges of $G$ cannot change adjacency between these seven selected edges.

For each ordered pair $i\ne j$, $(e,A_i,A_j,B_j,e)$ is a noncomplete four-cycle, since $A_iB_j$ is absent. The lemma gives

$$s(e,A_i)s(A_i,A_j)s(A_j,B_j)s(B_j,e)=1.$$

Multiply these six equations. Every factor other than the $s(A_i,A_j)$ occurs twice in the same direction and cancels. The remaining product is

$$1=\prod_{i\ne j}s(A_i,A_j)=\prod_{i<j}s(A_i,A_j)s(A_j,A_i)=(-1)^3=-1,$$

which is impossible. Hence $L(G)$ admits no 3-semi-transitive orientation. □

In particular, take $B=K_2\vee\overline{K_3}$ (the three-page triangular book). It has five vertices, seven edges, maximum degree four, and is planar. Its line graph is not 3-semi-transitively orientable. This refutes assertion 1. The example itself has prior literature [2].

## Theorem 2: the second assertion also has a connected counterexample

Let $H$ have vertex set $\{0,1,2,3,4,5,6\}$ and edge set

```text
03 04 06 13 15 16 24 25 26 34 35 45
```

The vertices 3, 4, 5 form a triangle; vertices 0, 1, 2 attach to its sides 34, 35, 45, respectively; vertex 6 is adjacent to 0, 1, 2. This gives a planar drawing: attach the three side vertices outside the central triangle, then put vertex 6 in the exterior face and connect it to the three side vertices. The degrees of 0, 1, 2, 6 are three and those of 3, 4, 5 are four.

The following six noncomplete four-cycles give a second parity contradiction. Orient every edge provisionally from the smaller label to the larger; the last column records the number of traversals opposite that reference direction.

| Cycle (closed at the first vertex) | Missing chord | Reverse traversals |
|---|---|---:|
| 0,3,1,6 | 01 | 2 |
| 0,3,5,4 | 05 | 2 |
| 0,4,2,6 | 02 | 2 |
| 1,3,4,5 | 14 | 1 |
| 1,5,2,6 | 12 | 2 |
| 2,4,3,5 | 23 | 2 |

Each of the twelve edges of $H$ occurs twice among these six cycles. For an arbitrary orientation, write $s(a,b)=x_{\{a,b\}}$ for $a<b$ and $s(a,b)=-x_{\{a,b\}}$ for $a>b$. Multiplication of the six required parity equations would give

$$1=(-1)^{11}\prod_{e\in E(H)}x_e^2=-1.$$

Thus $H$ is not 3-semi-transitively orientable, hence not word-representable.

Now take disjoint copies of $H$ and $B$, and join vertex 0 of $H$ to a page vertex $w_1$ of $B$ by a single bridge. Call the resulting graph $G_*$. It is connected, planar (the bridge joins two planar embeddings on their outer faces), has 12 vertices and 20 edges, and has maximum degree four: the new endpoint degrees are 4 and 3. The graph $H$ is induced in $G_*$, so $G_*$ is non-word-representable. The seven book edges still induce $L(B)$ in $L(G_*)$, so $L(G_*)$ is not 3-semi-transitively orientable and hence is not word-representable. This refutes assertion 2, even for connected graphs. □

## Reproduction

Run `python3 verify.py`. The script uses only the Python standard library. It verifies the six-cycle certificates, exhausts their finite sign assignments and independently enumerates all 7! topological orders for each seven-vertex obstruction. The mathematical proof above is independent of these computations. The script checks graph incidence and degrees; planarity is justified by the construction, not by the script.

## References

1. M. M. Akbar, P. D. Akrobotu and C. P. Brewer, *On the Existence of Word-representable Line Graphs of Non-word-representable Graphs*, arXiv:2108.02363 (2021), pp. 3, 9. <https://arxiv.org/abs/2108.02363>
2. K. Mozhui and K. V. Krishna, *Word-Representation of Melon Graphs*, arXiv:2602.14179v1 (15 February 2026), Lemma 10, Fig. 9. <https://arxiv.org/abs/2602.14179v1>
3. M. M. Halldórsson, S. Kitaev and A. Pyatkin, *Semi-transitive orientations and word-representable graphs*, Discrete Applied Mathematics **201** (2016), 164–171.
4. MathDB, problem 351536, <https://mathdb.com/p/351536/the-degree-four-planar-line-graph-conjecture> (index of the two assertions, not a priority record).

**Status:** complete mathematical counterexamples to both assertions, with prior work acknowledged. Not peer reviewed; no claim of first discovery. Review before publication.
