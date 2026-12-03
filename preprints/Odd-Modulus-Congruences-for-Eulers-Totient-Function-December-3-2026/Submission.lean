import Mathlib

/-!
# Odd-modulus congruences of Euler's totient

Author: João Víctor de Mello
Date: December 3, 2026

A formalization draft of the positive-progression form of Conjecture 2 in
Craig–Merca, arXiv:2112.05649v2, and its prime-power extension.
The analytic input is Mathlib's Dirichlet theorem, not an additional axiom.
-*/

set_option maxHeartbeats 2000000

namespace CraigMerca

private theorem prime_in_progression (N A B : ℕ) (hA : A ≠ 0)
    (hB : B.Coprime A) : ∃ q > N, q.Prime ∧ q ≡ B [MOD A] := by
  first
  | exact Nat.forall_exists_prime_gt_and_modEq N hA hB
  | exact?

private theorem coprime_of_congruent {a b m : ℕ}
    (h : a ≡ b [MOD m]) (hb : b.Coprime m) : a.Coprime m := by
  unfold Nat.Coprime at *
  rw [h.gcd_eq]
  exact hb

private theorem coprime_pred (m : ℕ) (hm : 0 < m) : (m - 1).Coprime m := by
  unfold Nat.Coprime
  have h := Nat.dvd_sub (Nat.gcd_dvd_right (m - 1) m)
    (Nat.gcd_dvd_left (m - 1) m)
  have he : m - (m - 1) = 1 := by omega
  rw [he] at h
  exact Nat.dvd_one.mp h

private theorem prime_coprime_small {q g : ℕ} (hq : q.Prime)
    (hg : 0 < g) (h : g < q) : q.Coprime g := by
  apply (Nat.Prime.coprime_iff_not_dvd hq).2
  intro hd
  exact (not_le_of_gt h) (Nat.le_of_dvd hg hd)

private theorem prime_totient_avoids {p q : ℕ} (hp : 2 < p)
    (hq : q.Prime) (h : q % p ≠ 1) : ¬ p ∣ q.totient := by
  rw [Nat.totient_prime hq]
  intro hd
  have hz : (q - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hd
  have hqpos := hq.pos
  have he : q - 1 + 1 = q := by omega
  have h1 : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  apply h
  calc
    q % p = (q - 1 + 1) % p := by rw [he]
    _ = ((q - 1) % p + 1 % p) % p := Nat.add_mod _ _ _
    _ = 1 := by rw [hz, h1, Nat.zero_add, h1]

private theorem pred_square_mod (m : ℕ) (hm : 2 ≤ m) :
    (m - 1) * (m - 1) ≡ 1 [MOD m] := by
  have he : (m - 1) * (m - 1) = 1 + m * (m - 2) := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
    rw [hk, show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega]
    ring
  have hle : 1 ≤ (m - 1) * (m - 1) := by
    have hpos : 0 < (m - 1) * (m - 1) := Nat.mul_pos (by omega) (by omega)
    omega
  exact ((Nat.modEq_iff_exists_eq_add hle).2 ⟨m - 2, he⟩).symm

private theorem residue_pred_of_dvd {p A : ℕ} (hp : 2 < p)
    (hA : 0 < A) (hd : p ∣ A) : A - 1 ≡ p - 1 [MOD p] := by
  have h0 : A ≡ p [MOD p] := by
    simp [Nat.ModEq, Nat.mod_eq_zero_of_dvd hd]
  exact Nat.ModEq.sub (by omega) (by omega) h0 (Nat.ModEq.refl 1)

private theorem mod_ne_one_of_pred {p q : ℕ} (hp : 2 < p)
    (h : q ≡ p - 1 [MOD p]) : q % p ≠ 1 := by
  have hlt : p - 1 < p := by omega
  have he : q % p = p - 1 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt] using h
  omega

/-- Arbitrarily large members of a reduced progression with totient prime to p.
The additional parameter g allows the witness to avoid a fixed finite set of primes. -/
theorem exists_large_totient_witness (p A B g N : ℕ) (hp : p.Prime)
    (hp2 : 2 < p) (hA : 0 < A) (hg : 0 < g) (hAB : A.Coprime B) :
    ∃ u : ℕ, N < u ∧ B < u ∧ u ≡ B [MOD A] ∧
      u.Coprime g ∧ ¬ p ∣ u.totient := by
  let L := max N (max B g)
  have hNL : N ≤ L := le_max_left _ _
  have hBL : B ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hgL : g ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
  by_cases hdiv : p ∣ A
  · by_cases hB : B % p = 1
    · -- Every prime in the progression has residue 1 modulo p.
      -- Use two distinct primes in the negative residue classes instead.
      have hpA : p ≤ A := Nat.le_of_dvd hA hdiv
      have hc : (A - 1).Coprime A := coprime_pred A hA
      have hcr : ((A - 1) * B).Coprime A := hc.mul_left hAB.symm
      obtain ⟨q, hqL, hq, hqA⟩ := prime_in_progression L A (A - 1) (by omega) hc
      obtain ⟨r, hrq, hr, hrA⟩ := prime_in_progression q A ((A - 1) * B) (by omega) hcr
      have hqr : q.Coprime r := (Nat.coprime_primes hq hr).2 (by omega)
      have hneg : A - 1 ≡ p - 1 [MOD p] := residue_pred_of_dvd hp2 hA hdiv
      have hqmod := (Nat.ModEq.of_dvd hdiv hqA).trans hneg
      have hBmod : B ≡ 1 [MOD p] := by
        simpa [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < p by omega)] using hB
      have hrmod : r ≡ p - 1 [MOD p] := by
        have hh := (Nat.ModEq.of_dvd hdiv hrA).trans (hneg.mul hBmod)
        simpa using hh
      have hprod : q * r ≡ B [MOD A] := by
        apply (hqA.mul hrA).trans
        calc
          (A - 1) * ((A - 1) * B) = ((A - 1) * (A - 1)) * B := by ring
          _ ≡ B [MOD A] := by
            simpa using (pred_square_mod A (by omega)).mul_right B
      have hqg : q.Coprime g := prime_coprime_small hq hg (by omega)
      have hrg : r.Coprime g := prime_coprime_small hr hg (by omega)
      have hqle : q ≤ q * r := by
        simpa using Nat.mul_le_mul_left q (show 1 ≤ r from hr.pos)
      refine ⟨q * r, by omega, by omega, hprod, hqg.mul_left hrg, ?_⟩
      rw [Nat.totient_mul hqr]
      intro hh
      rcases (hp.dvd_mul).1 hh with hh | hh
      · exact prime_totient_avoids hp2 hq (mod_ne_one_of_pred hp2 hqmod) hh
      · exact prime_totient_avoids hp2 hr (mod_ne_one_of_pred hp2 hrmod) hh
    · -- A single prime suffices when B is not 1 modulo p.
      obtain ⟨q, hqL, hq, hqA⟩ := prime_in_progression L A B (by omega) hAB.symm
      have hqp : q % p = B % p := Nat.ModEq.of_dvd hdiv hqA
      refine ⟨q, by omega, by omega, hqA, prime_coprime_small hq hg (by omega), ?_⟩
      exact prime_totient_avoids hp2 hq (by rwa [hqp])
  · -- CRT imposes residue -1 modulo p when p does not divide A.
    have hAp : A.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hdiv).symm
    obtain ⟨c, hcA, hcp⟩ := Nat.chineseRemainder hAp B (p - 1)
    have hca : c.Coprime A := coprime_of_congruent hcA hAB.symm
    have hcp' : c.Coprime p := coprime_of_congruent hcp (coprime_pred p hp.pos)
    have hc : c.Coprime (A * p) := hca.mul_right hcp'
    have hM : A * p ≠ 0 := Nat.mul_ne_zero (by omega) hp.ne_zero
    obtain ⟨q, hqL, hq, hqM⟩ := prime_in_progression L (A * p) c hM hc
    have hqA : q ≡ B [MOD A] := (Nat.ModEq.of_dvd (show A ∣ A * p from ⟨p, rfl⟩) hqM).trans hcA
    have hqp : q ≡ p - 1 [MOD p] := (Nat.ModEq.of_dvd (show p ∣ A * p from ⟨A, by ring⟩) hqM).trans hcp
    exact ⟨q, by omega, by omega, hqA, prime_coprime_small hq hg (by omega),
      prime_totient_avoids hp2 hq (mod_ne_one_of_pred hp2 hqp)⟩

/-- Craig–Merca Conjecture 2, for positive arithmetic progressions. -/
theorem craig_merca (p A B : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hA : 0 < A) (hAB : A.Coprime B) :
    ∃ n : ℕ, ¬ p ∣ (A * n + B).totient := by
  obtain ⟨u, _, huB, huA, _, hu⟩ :=
    exists_large_totient_witness p A B 1 0 hp hp2 hA (by decide) hAB
  obtain ⟨n, hn⟩ := (Nat.modEq_iff_exists_eq_add huB.le).1 huA.symm
  refine ⟨n, ?_⟩
  simpa [hn, Nat.add_comm] using hu

/-- Equivalent nonvanishing formulation using modular arithmetic. -/
theorem craig_merca_mod (p A B : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (hA : 0 < A) (hAB : A.Coprime B) :
    ∃ n : ℕ, (A * n + B).totient % p ≠ 0 := by
  obtain ⟨n, hn⟩ := craig_merca p A B hp hp2 hA hAB
  exact ⟨n, fun h => hn (Nat.dvd_of_mod_eq_zero h)⟩

/-- Stronger prime-power classification in a factored progression.
For arbitrary positive A,B, take g=gcd(A,B) and divide out g. -/
theorem prime_power_classification (p k g A B : ℕ) (hp : p.Prime)
    (hp2 : 2 < p) (hg : 0 < g) (hA : 0 < A) (hAB : A.Coprime B) :
    (∀ n : ℕ, p ^ k ∣ (g * (A * n + B)).totient) ↔ p ^ k ∣ g.totient := by
  constructor
  · intro hall
    obtain ⟨u, _, huB, huA, hug, hu⟩ :=
      exists_large_totient_witness p A B g 0 hp hp2 hA hg hAB
    obtain ⟨n, hn⟩ := (Nat.modEq_iff_exists_eq_add huB.le).1 huA.symm
    have h := hall n
    have he : A * n + B = u := by rw [hn]; ring
    rw [he, Nat.totient_mul hug.symm] at h
    have hc : p.Coprime u.totient := (Nat.Prime.coprime_iff_not_dvd hp).2 hu
    exact (hc.pow_left k).dvd_of_dvd_mul_right h
  · intro hgdiv n
    exact dvd_trans hgdiv (Nat.totient_dvd_of_dvd ⟨A * n + B, rfl⟩)

/-- The classification for a general arithmetic progression. -/
theorem prime_power_gcd_classification (p k A B : ℕ) (hp : p.Prime)
    (hp2 : 2 < p) (hA : 0 < A) :
    (∀ n : ℕ, p ^ k ∣ (A * n + B).totient) ↔
      p ^ k ∣ (Nat.gcd A B).totient := by
  let g := Nat.gcd A B
  have hga : g ∣ A := Nat.gcd_dvd_left A B
  have hgb : g ∣ B := Nat.gcd_dvd_right A B
  have hg : 0 < g := by
    by_contra! hh
    have he : g = 0 := by omega
    rw [he] at hga
    have : A = 0 := by simpa using hga
    omega
  have ha : g * (A / g) = A := by
    simpa [Nat.mul_comm] using Nat.div_mul_cancel hga
  have hb : g * (B / g) = B := by
    simpa [Nat.mul_comm] using Nat.div_mul_cancel hgb
  have ha' : 0 < A / g := by
    by_contra! hh
    have hz : A / g = 0 := by omega
    rw [hz, Nat.mul_zero] at ha
    omega
  have hab : (A / g).Coprime (B / g) := by
    dsimp [g]
    first
    | exact Nat.coprime_div_gcd_div_gcd (by omega : A ≠ 0)
    | exact Nat.coprime_div_gcd_div_gcd (by omega : 0 < A)
    | exact?
  have H := prime_power_classification p k g (A / g) (B / g) hp hp2 hg ha' hab
  have eqn (n : ℕ) : g * (A / g * n + B / g) = A * n + B := by
    rw [Nat.mul_add, ← Nat.mul_assoc, ha, hb]
  simpa only [eqn] using H

end CraigMerca

#print axioms CraigMerca.craig_merca
#print axioms CraigMerca.prime_power_gcd_classification
