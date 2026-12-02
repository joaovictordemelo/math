import Mathlib

/-! Cyclic interval conjecture (MathDB #375643).
    Formalization draft; see README for verification status. -/

open Finset
open scoped BigOperators

namespace CyclicInterval

section Averaging
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Translation of a finite set by a group element. -/
def translate (B : Finset G) (j : G) : Finset G :=
  B.map (Equiv.addLeft j).toEmbedding

@[simp] theorem card_translate (B : Finset G) (j : G) :
    (translate B j).card = B.card := by
  simp [translate]

theorem mem_translate (B : Finset G) (j x : G) :
    x ∈ translate B j ↔ x - j ∈ B := by
  rw [translate, Finset.mem_map]
  constructor
  · rintro ⟨y, hy, h⟩
    change j + y = x at h
    have he : x - j = y := by rw [← h]; abel
    simpa [he] using hy
  · intro hx
    refine ⟨x - j, hx, ?_⟩
    change j + (x - j) = x
    abel

/-- Uniform incidence identity, valid in any finite abelian group. -/
theorem sum_inter_translate (A B : Finset G) :
    (∑ j : G, (A ∩ translate B j).card) = A.card * B.card := by
  classical
  have hrow (j : G) : (A ∩ translate B j).card =
      ∑ x ∈ A, (if x - j ∈ B then 1 else 0 : ℕ) := by
    rw [← Finset.sum_filter]
    have hset : A.filter (fun x => x - j ∈ B) = A ∩ translate B j := by
      ext x
      simp [mem_translate]
    rw [hset]
    simp
  have hcol (x : G) : (∑ j : G, (if x - j ∈ B then 1 else 0 : ℕ)) = B.card := by
    let e : G ≃ G :=
      { toFun := fun j => x - j
        invFun := fun j => x - j
        left_inv := by intro j; abel
        right_inv := by intro j; abel }
    calc
      _ = ∑ y : G, (if y ∈ B then 1 else 0 : ℕ) :=
        Fintype.sum_equiv e _ _ (by intro j; rfl)
      _ = B.card := by
        rw [← Finset.sum_filter]
        simp
  calc
    _ = ∑ j : G, ∑ x ∈ A, (if x - j ∈ B then 1 else 0 : ℕ) := by
      exact Finset.sum_congr rfl (fun j _ => hrow j)
    _ = ∑ x ∈ A, ∑ j : G, (if x - j ∈ B then 1 else 0 : ℕ) := by
      rw [Finset.sum_comm]
    _ = A.card * B.card := by simp [hcol]

/-- An integer-valued average strictly exceeding q has a term above q. -/
theorem exists_inter_gt (A B : Finset G) (q : ℕ)
    (h : Fintype.card G * q < A.card * B.card) :
    ∃ j : G, q < (A ∩ translate B j).card := by
  classical
  by_contra hn
  push_neg at hn
  have hs : (∑ j : G, (A ∩ translate B j).card) ≤
      ∑ _j : G, q := Finset.sum_le_sum (fun j _ => hn j)
  rw [sum_inter_translate] at hs
  have hs' : A.card * B.card ≤ Fintype.card G * q := by
    simpa [Nat.mul_comm] using hs
  exact (not_lt_of_ge hs') h

/-- Symmetric difference, written explicitly using finite set operations. -/
def mismatch (A W : Finset G) : Finset G := (A \ W) ∪ (W \ A)

theorem card_mismatch (A W : Finset G) :
    (mismatch A W).card + 2 * (A ∩ W).card = A.card + W.card := by
  classical
  have hd : Disjoint (A \ W) (W \ A) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  have hA : (A ∩ W).card ≤ A.card := Finset.card_le_card (by
    intro x hx; exact (Finset.mem_inter.mp hx).1)
  have hW : (A ∩ W).card ≤ W.card := Finset.card_le_card (by
    intro x hx; exact (Finset.mem_inter.mp hx).2)
  rw [mismatch, Finset.card_union_of_disjoint hd, Finset.card_sdiff,
      Finset.card_sdiff, Finset.inter_comm W A]
  omega

end Averaging

/-- The initial interval of length l, with l ≤ m ensuring distinct residues. -/
def initial (m l : ℕ) (hm : 0 < m) (hl : l ≤ m) : Finset (ZMod m) := by
  letI : NeZero m := ⟨by omega⟩
  exact (Finset.univ : Finset (Fin l)).map
    { toFun := fun i => (i.val : ZMod m)
      inj' := by
        intro i j h
        apply Fin.ext
        have hv := congrArg ZMod.val h
        simpa [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hl),
          ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hl)] using hv }

@[simp] theorem card_initial (m l : ℕ) (hm : 0 < m) (hl : l ≤ m) :
    (initial m l hm hl).card = l := by
  simp [initial]

/-- Main result: a balanced cyclic interval is strictly closer to A than
    its shorter length. The two lengths are chosen according to parity. -/
theorem cyclic_interval_conjecture (d : ℕ) (hd : 0 < d)
    (A : Finset (ZMod (2*d+1))) (hA : 0 < A.card)
    (hproper : A.card < 2*d+1) :
    ∃ (l : ℕ) (hl : l ≤ 2*d+1) (j : ZMod (2*d+1)),
      (l = d ∨ l = d+1) ∧
      (mismatch A (translate (initial (2*d+1) l (by omega) hl) j)).card <
        min l (2*d+1-l) := by
  classical
  let m := 2*d+1
  letI : NeZero m := ⟨by dsimp [m]; omega⟩
  have hm : 0 < m := by dsimp [m]; omega
  have hcard : Fintype.card (ZMod m) = m := ZMod.card m
  let a := A.card
  let q := a / 2
  have ha : 0 < a := hA
  have hap : a < m := hproper
  by_cases he : a % 2 = 0
  · have haq : a = 2*q := by dsimp [q]; omega
    have hl : d+1 ≤ m := by dsimp [m]; omega
    let B := initial m (d+1) hm hl
    have hb : B.card = d+1 := card_initial _ _ _ _
    have hmul : Fintype.card (ZMod m) * q < A.card * B.card := by
      rw [hcard, hb]
      change m*q < a*(d+1)
      have hq : 0 < q := by omega
      rw [haq]
      dsimp [m]
      nlinarith
    obtain ⟨j,hj⟩ := exists_inter_gt A B q hmul
    have hw : (translate B j).card = d+1 := by simp [hb]
    have hdist := card_mismatch A (translate B j)
    rw [hw] at hdist
    change (mismatch A (translate B j)).card + 2 * (A ∩ translate B j).card = a + (d+1) at hdist
    refine ⟨d+1, hl, j, Or.inr rfl, ?_⟩
    change (mismatch A (translate B j)).card < min (d+1) (m-(d+1))
    have hmin : min (d+1) (m-(d+1)) = d := by dsimp [m]; omega
    rw [hmin]
    omega
  · have haq : a = 2*q+1 := by dsimp [q]; omega
    have hl : d ≤ m := by dsimp [m]; omega
    let B := initial m d hm hl
    have hb : B.card = d := card_initial _ _ _ _
    have hmul : Fintype.card (ZMod m) * q < A.card * B.card := by
      rw [hcard, hb]
      change m*q < a*d
      have hq : q < d := by dsimp [m] at hap; omega
      rw [haq]
      dsimp [m]
      nlinarith
    obtain ⟨j,hj⟩ := exists_inter_gt A B q hmul
    have hw : (translate B j).card = d := by simp [hb]
    have hdist := card_mismatch A (translate B j)
    rw [hw] at hdist
    change (mismatch A (translate B j)).card + 2 * (A ∩ translate B j).card = a + d at hdist
    refine ⟨d, hl, j, Or.inl rfl, ?_⟩
    change (mismatch A (translate B j)).card < min d (m-d)
    have hmin : min d (m-d) = d := by dsimp [m]; omega
    rw [hmin]
    omega

#print axioms cyclic_interval_conjecture
end CyclicInterval
