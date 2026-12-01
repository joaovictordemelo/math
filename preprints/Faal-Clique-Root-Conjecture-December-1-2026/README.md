# Clique-Tree Factorization and the Sharp Real-Rootedness Threshold for Chordal Graphs

**João Víctor de Mello — December 1, 2026**

Research note addressing [MathDB #352973](https://mathdb.com/p/352973/clique-root-conjecture-for-l-connected-chordal-k-l-3-free-gr), Conjecture 4.3 in Hossein Teimoori Faal, [Sums of Polynomials and Clique Roots (2021)](https://arxiv.org/abs/2112.09744).

- [Paper (PDF)](paper.pdf) and [LaTeX source](paper.tex)
- [Finite regression checks](verify.py) and [actual output](verification.txt)

## Theorem

Every finite simple chordal graph that is $\ell$-connected and has clique number at most $\ell+2$, for $\ell\ge 1$, has a real-rooted clique polynomial.

## Proof

Let $T$ be a clique tree on the maximal cliques of $G$, whose existence follows from the classical clique-tree theorem (Blair and Peyton, 1993). For each clique $Q$, the nodes containing $Q$ form a nonempty connected subtree, including the entire tree when $Q$ is empty. If it has $r$ nodes, it has $r-1$ edges. Thus counting every clique via nodes minus edges yields

$$C(G,x)=\sum_{A\in V(T)}(1+x)^{|A|}-\sum_{AB\in E(T)}(1+x)^{|A\cap B|}.$$

For a complete graph the result is immediate from $C(K_n,x)=(1+x)^n$. Otherwise, removing a clique-tree edge $AB$ separates the nodes into two components. The corresponding unions of cliques intersect precisely in $A\cap B$ by the running-intersection property. Both sides contain exclusive vertices, and no graph edge joins the exclusive vertices on opposite sides, since every edge belongs to a maximal clique. Thus $A\cap B$ is a vertex separator. Connectivity forces its size to be at least $\ell$; maximality and the clique-number bound force its size to be at most $\ell+1$. Every maximal clique has size $\ell+1$ or $\ell+2$.

Let $a,b$ count maximal cliques of sizes $\ell+2,\ell+1$, and $c,d$ count clique-tree edges with intersections of sizes $\ell+1,\ell$. Substitution with $y=1+x$ gives

$$C(G,x)=y^{\ell}\left(ay^2+(b-c)y-d\right).$$

If $a>0$, the discriminant $(b-c)^2+4ad$ is nonnegative. If $a=0$, the residual factor is at most linear and is nonzero because $C(G,0)=1$. Thus all roots are real. **QED.**

## Sharpness

For every $\ell\ge1$, the graph $H_\ell=K_\ell\vee(K_3\sqcup K_3)$ is chordal, has connectivity $\ell$ and clique number $\ell+3$. Its two maximal cliques intersect in $K_\ell$. Consequently,

$$C(H_\ell,x)=(1+x)^\ell\left(2(1+x)^3-1\right),$$

which has two nonreal roots. Hence the universal threshold is sharp.

## Reproduce

```sh
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
python verify.py
pdflatex paper.tex
pdflatex paper.tex
```

The finite regression checks use exact integer coefficients; they supplement the mathematical proof and do not constitute a universal formal verification. No `Submission.lean` is provided, because an official MathDB Lean target has not been obtained or checked.

## Literature and priority

Faal (2021) states the conjecture. His later [2026 preprint](https://arxiv.org/abs/2602.24151v1) claims a stronger bivariate real-stability property, which as stated fails for a complete graph with all vertices marked: $(1+xy)^n$ vanishes at $x=y=i$. The proof here is independent of that claim and uses the classical clique-tree theorem. Earlier special cases and references are discussed in the paper. Historical priority for this proof has not been established; the note has not been peer reviewed.
