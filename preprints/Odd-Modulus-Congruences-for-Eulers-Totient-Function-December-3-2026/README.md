# Craig–Merca totient congruences — Lean 4

**Author:** João Víctor de Mello

**Date:** December 3, 2026

**Repository:** [joaovictordemelo/math](https://github.com/joaovictordemelo/math/tree/main/preprints)

Formalization draft of the totient statement (Conjecture 2) in William Craig and Mircea Merca,
*On Ramanujan-type Congruences for Multiplicative Functions*, arXiv:2112.05649v2,
page 8 (https://arxiv.org/abs/2112.05649).

## Verification status

**Not yet compiler-verified.** The authoring environment had neither Lean/Lake
nor access to GitHub. The source is a complete proof-script attempt (no admitted
lemmas or custom axioms), but version-specific theorem names or elaboration
issues may require local corrections. Do not report this as machine-checked
until the build succeeds. Historical originality is not established.

## Main declarations

- `CraigMerca.craig_merca`: For every prime p > 2 and coprime A,B with A > 0,
  some n >= 0 has p not dividing phi(A*n+B).
- `CraigMerca.craig_merca_mod`: The same statement using nonzero remainder.
- `CraigMerca.exists_large_totient_witness`: Arbitrarily large witnesses,
  coprime to any specified positive g.
- `CraigMerca.prime_power_classification`: The prime-power result in a
  factored progression.
- `CraigMerca.prime_power_gcd_classification`: For A > 0, universal divisibility
  by p^k is equivalent to p^k dividing phi(gcd(A,B)).

`Submission.lean` is at the preprint folder root. Lean and Mathlib are pinned to
v4.19.0; this version was selected as a reproducible starting point. If theorem
APIs differ, use a compatible matching Lean/Mathlib release and update both pins.

## Build locally

Install Lean via elan (https://lean-lang.org/install/), then in the extracted folder:

```sh
lake update
lake exe cache get
lake build
lake env lean Submission.lean
```

The final command also prints the axioms used by the two principal declarations.
Check that no `sorryAx` or unexpected axioms appear. Mathlib's proved Dirichlet
theorem is the analytic dependency. Commit `lake-manifest.json` after a successful
update/build to preserve the resolved dependency versions.

## Mathematical argument

If p does not divide A, CRT combines the residue B modulo A with -1 modulo p.
Dirichlet supplies a prime q in this class, so p does not divide q-1.
If p divides A but B is not 1 modulo p, use a prime q congruent to B modulo A.
If p divides A and B is 1 modulo p, choose distinct primes q and r congruent to
-1 and -B modulo A, respectively. Their product is B modulo A, while
phi(q*r) = (q-1)(r-1) is 4 modulo p. Since p is odd this is nonzero.
All primes can be chosen larger than any prescribed bound; in particular they
can avoid the prime divisors of any given positive g.

For the extension, let g=gcd(A,B). Every member of the progression is divisible
by g, so its totient is divisible by phi(g). Conversely, apply the witness lemma
to the reduced progression and require the witness u to be coprime to g. Then
phi(g*u)=phi(g)*phi(u) and phi(u) is coprime to p. This shows that if p^k divides
every totient, it must divide phi(g). Applying the prime-power theorem to every
prime-power factor also gives the classification for arbitrary positive odd
moduli. The Lean source explicitly targets the prime-power formulation.

## Files and publication

- `paper.pdf`: two-page mathematical proof note.
- `paper.tex`: corresponding LaTeX source.
- `Submission.lean`: Lean formalization draft.
- `lean-toolchain`, `lakefile.toml`: pinned project configuration.

The ZIP is rooted at `preprints/`. Extract it into the root of your existing
`joaovictordemelo/math` checkout, not into `preprints/` itself. No new Git
repository is needed. Run the Lean build commands from within the preprint
folder. Then, from the existing math repository root:

```sh
git remote get-url origin
git add preprints/Odd-Modulus-Congruences-for-Eulers-Totient-Function-December-3-2026
git commit -m "Add Craig-Merca totient preprint"
git push origin main
```

The intended remote is `https://github.com/joaovictordemelo/math.git` (or the
corresponding SSH URL). The intended preprint URL after pushing is:

https://github.com/joaovictordemelo/math/tree/main/preprints/Odd-Modulus-Congruences-for-Eulers-Totient-Function-December-3-2026

`Submission.lean` is at the preprint folder root. MathDB may require this file
at the public Git repository root; a nested tree link is not guaranteed to
pass its automated verification. This archive does not modify the existing
repository root or install a CI workflow there.
