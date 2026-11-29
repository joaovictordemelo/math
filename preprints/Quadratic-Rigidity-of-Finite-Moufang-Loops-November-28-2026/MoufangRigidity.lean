import Mathlib

/-!
# Quadratic rigidity of finite Moufang loops
Proposed end-to-end formalization; this file has not yet been compiler checked.
The distance used internally is n times the unnormalized Hamming distance.
The only algebraic assumptions are the loop axioms and the middle Moufang
identity; flexibility is derived from them.
-/

open scoped BigOperators

namespace MoufangRigidity

universe u
variable {α : Type u}

/-- An ordinary Moufang loop, presented by bijective translations and
    the middle Moufang identity. Flexibility is derived below. -/
structure MoufangTable (α : Type u) where
  mul : α → α → α
  one : α
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  left_bij : ∀ a, Function.Bijective (mul a)
  right_bij : ∀ a, Function.Bijective (fun x => mul x a)
  middle : ∀ a b z, mul (mul a b) (mul z a) = mul a (mul (mul b z) a)

namespace MoufangTable

noncomputable def L (M : MoufangTable α) (a : α) : Equiv.Perm α :=
  Equiv.ofBijective (M.mul a) (M.left_bij a)

noncomputable def R (M : MoufangTable α) (a : α) : Equiv.Perm α :=
  Equiv.ofBijective (fun x => M.mul x a) (M.right_bij a)

@[simp] theorem L_apply (M : MoufangTable α) (a x : α) : M.L a x = M.mul a x := rfl
@[simp] theorem R_apply (M : MoufangTable α) (a x : α) : M.R a x = M.mul x a := rfl

theorem flex (M : MoufangTable α) (a b : α) :
    M.mul (M.mul a b) a = M.mul a (M.mul b a) := by
  simpa only [M.one_mul, M.mul_one] using M.middle a b M.one

/-- Lean's `trans` composes from left to right. -/
theorem L_mul (M : MoufangTable α) (a b : α) :
    M.L (M.mul a b) = (M.R a).symm.trans ((M.L b).trans ((M.R a).trans (M.L a))) := by
  apply Equiv.ext
  intro x
  have hx : M.mul ((M.R a).symm x) a = x := (M.R a).apply_symm_apply x
  have h := M.middle a b ((M.R a).symm x)
  rw [hx] at h
  simpa only [Equiv.trans_apply, L_apply, R_apply] using h

theorem R_mul (M : MoufangTable α) (a b : α) :
    M.R (M.mul a b) = (M.L b).symm.trans ((M.R a).trans ((M.L b).trans (M.R b))) := by
  apply Equiv.ext
  intro x
  have hx : M.mul b ((M.L b).symm x) = x := (M.L b).apply_symm_apply x
  have h := M.middle b ((M.L b).symm x) a
  rw [hx, ← M.flex b (M.mul ((M.L b).symm x) a)] at h
  simpa only [Equiv.trans_apply, L_apply, R_apply] using h

/-- The partner of a in the factorization a*b=x, as a permutation of Q. -/
noncomputable def partner (M : MoufangTable α) (x : α) : Equiv.Perm α where
  toFun a := (M.L a).symm x
  invFun b := (M.R b).symm x
  left_inv a := by
    change (M.R ((M.L a).symm x)).symm x = a
    apply (M.R ((M.L a).symm x)).injective
    rw [Equiv.apply_symm_apply]
    exact ((M.L a).apply_symm_apply x).symm
  right_inv b := by
    change (M.L ((M.R b).symm x)).symm x = b
    apply (M.L ((M.R b).symm x)).injective
    rw [Equiv.apply_symm_apply]
    exact ((M.R b).apply_symm_apply x).symm

@[simp] theorem mul_partner (M : MoufangTable α) (x a : α) :
    M.mul a (M.partner x a) = x := (M.L a).apply_symm_apply x

end MoufangTable

section Distance
variable [Fintype α] [DecidableEq α]

/-- Indicator of a disagreement. -/
def bit (x y : α) : ℕ := if x = y then 0 else 1

private theorem bit_comm (x y : α) : bit x y = bit y x := by
  by_cases h : x = y
  · subst y; simp [bit]
  · simp [bit, h, Ne.symm h]

private theorem bit_triangle (x y z : α) : bit x z ≤ bit x y + bit y z := by
  by_cases h : x = y
  · subst y; simp [bit]
  · by_cases k : x = z <;> by_cases l : y = z <;> simp [bit, h, k, l]

/-- n times the Hamming distance. Thus distinct translations are n² apart. -/
def dist (f g : Equiv.Perm α) : ℕ :=
  Fintype.card α * ∑ x : α, bit (f x) (g x)

theorem dist_comm (f g : Equiv.Perm α) : dist f g = dist g f := by
  unfold dist
  apply congrArg (fun n : ℕ => Fintype.card α * n)
  exact Finset.sum_congr rfl (fun x _ => bit_comm (f x) (g x))

theorem dist_triangle (f g h : Equiv.Perm α) : dist f h ≤ dist f g + dist g h := by
  unfold dist
  rw [← Nat.mul_add, ← Finset.sum_add_distrib]
  apply Nat.mul_le_mul_left
  exact Finset.sum_le_sum (fun x _ => bit_triangle (f x) (g x) (h x))

theorem dist_pre (e f g : Equiv.Perm α) : dist (e.trans f) (e.trans g) = dist f g := by
  unfold dist
  apply congrArg (fun n : ℕ => Fintype.card α * n)
  exact Equiv.sum_comp e (fun x => bit (f x) (g x))

theorem dist_post (e f g : Equiv.Perm α) : dist (f.trans e) (g.trans e) = dist f g := by
  unfold dist
  apply congrArg (fun n : ℕ => Fintype.card α * n)
  apply Finset.sum_congr rfl
  intro x _
  change bit (e (f x)) (e (g x)) = bit (f x) (g x)
  by_cases h : f x = g x
  · simp [bit, h]
  · have h' : e (f x) ≠ e (g x) := fun k => h (e.injective k)
    simp [bit, h, h']

theorem dist_inv (e f : Equiv.Perm α) : dist e.symm f.symm = dist e f := by
  calc
    dist e.symm f.symm = dist (f.trans e.symm) (f.trans f.symm) := (dist_pre f _ _).symm
    _ = dist ((f.trans e.symm).trans e) ((f.trans f.symm).trans e) := (dist_post e _ _).symm
    _ = dist f e := by
      unfold dist
      apply congrArg (fun n : ℕ => Fintype.card α * n)
      apply Finset.sum_congr rfl
      intro x _
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    _ = dist e f := dist_comm f e

theorem dist_trans (e f g h : Equiv.Perm α) :
    dist (e.trans f) (g.trans h) ≤ dist e g + dist f h := by
  calc
    dist (e.trans f) (g.trans h) ≤ dist (e.trans f) (g.trans f) + dist (g.trans f) (g.trans h) :=
      dist_triangle _ _ _
    _ = dist e g + dist f h := by rw [dist_post, dist_pre]

/-- Four-factor Lipschitz inequality, used by the reconstruction identities. -/
theorem dist_trans4 (a b c d e f g h : Equiv.Perm α) :
    dist (a.trans (b.trans (c.trans d))) (e.trans (f.trans (g.trans h))) ≤
      dist a e + dist b f + dist c g + dist d h := by
  have h1 := dist_trans a (b.trans (c.trans d)) e (f.trans (g.trans h))
  have h2 := dist_trans b (c.trans d) f (g.trans h)
  have h3 := dist_trans c d g h
  omega

def tableDistance (M N : MoufangTable α) : ℕ :=
  ∑ a : α, ∑ b : α, bit (M.mul a b) (N.mul a b)

noncomputable def leftError (M N : MoufangTable α) (a : α) : ℕ := dist (M.L a) (N.L a)
noncomputable def rightError (M N : MoufangTable α) (a : α) : ℕ := dist (M.R a) (N.R a)
noncomputable def pairDist (M N : MoufangTable α) (a b : α) : ℕ :=
  dist (M.L a) (N.L b) + dist (M.R a) (N.R b)

theorem left_sum (M N : MoufangTable α) :
    (∑ a : α, leftError M N a) = Fintype.card α * tableDistance M N := by
  simp only [leftError, dist, tableDistance, Finset.mul_sum, MoufangTable.L_apply]

theorem right_sum (M N : MoufangTable α) :
    (∑ a : α, rightError M N a) = Fintype.card α * tableDistance M N := by
  simp only [rightError, dist, tableDistance, Finset.mul_sum, MoufangTable.R_apply]
  exact Finset.sum_comm

theorem pair_comm (M N : MoufangTable α) (a b : α) : pairDist M N a b = pairDist N M b a := by
  unfold pairDist
  rw [dist_comm (M.L a), dist_comm (M.R a)]

theorem pair_triangle (M N P : MoufangTable α) (a b c : α) :
    pairDist M P a c ≤ pairDist M N a b + pairDist N P b c := by
  unfold pairDist
  have hL := dist_triangle (M.L a) (N.L b) (P.L c)
  have hR := dist_triangle (M.R a) (N.R b) (P.R c)
  omega

/-- All rows and all columns of a Latin square are pointwise disjoint. -/
theorem pair_separation (M : MoufangTable α) {a b : α} (hab : a ≠ b) :
    pairDist M M a b = 2 * (Fintype.card α * Fintype.card α) := by
  have hL : ∀ x : α, M.L a x ≠ M.L b x := by
    intro x h
    exact hab ((M.R x).injective h)
  have hR : ∀ x : α, M.R a x ≠ M.R b x := by
    intro x h
    exact hab ((M.L x).injective h)
  simp only [pairDist, dist, bit, hL, hR, if_false]
  simp [nsmul_eq_mul, two_mul]

/-- Product estimate for arbitrary, possibly differently labelled elements. -/
theorem product_bound (M N : MoufangTable α) (a b c d : α) :
    pairDist M N (M.mul a b) (N.mul c d) ≤
      dist (M.L a) (N.L c) + 3 * dist (M.R a) (N.R c) +
      3 * dist (M.L b) (N.L d) + dist (M.R b) (N.R d) := by
  have hL := dist_trans4 (M.R a).symm (M.L b) (M.R a) (M.L a)
    (N.R c).symm (N.L d) (N.R c) (N.L c)
  have hR := dist_trans4 (M.L b).symm (M.R a) (M.L b) (M.R b)
    (N.L d).symm (N.R c) (N.L d) (N.R d)
  rw [← M.L_mul, ← N.L_mul, dist_inv] at hL
  rw [← M.R_mul, ← N.R_mul, dist_inv] at hR
  unfold pairDist
  omega

private theorem exists_le_of_sum_le (w : α → ℕ) (K : ℕ)
    (hn : 0 < Fintype.card α)
    (h : (∑ a : α, w a) ≤ Fintype.card α * K) : ∃ a, w a ≤ K := by
  by_contra! hh
  have hlo : (∑ _a : α, (K + 1)) ≤ ∑ a : α, w a :=
    Finset.sum_le_sum (fun a _ => by have ha := hh a; omega)
  have hc : (∑ _a : α, (K + 1)) = Fintype.card α * (K + 1) := by
    simp [nsmul_eq_mul]
  rw [hc, Nat.mul_add, Nat.mul_one] at hlo
  omega

/-- Every element has a translation-pair match within 8D in scaled distance. -/
theorem exists_match (M N : MoufangTable α) (x : α) :
    ∃ y : α, pairDist M N x y ≤ 8 * tableDistance M N := by
  let e := M.partner x
  let l := leftError M N
  let r := rightError M N
  let w : α → ℕ := fun a => l a + 3 * r a + 3 * l (e a) + r (e a)
  have hl : (∑ a : α, l a) = Fintype.card α * tableDistance M N := left_sum M N
  have hr : (∑ a : α, r a) = Fintype.card α * tableDistance M N := right_sum M N
  have hle : (∑ a : α, l (e a)) = ∑ a : α, l a := Equiv.sum_comp e l
  have hre : (∑ a : α, r (e a)) = ∑ a : α, r a := Equiv.sum_comp e r
  have hw : (∑ a : α, w a) = Fintype.card α * (8 * tableDistance M N) := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hle, hre, hl, hr]
    ring
  have hn : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨M.one⟩
  obtain ⟨a, ha⟩ := exists_le_of_sum_le w _ hn hw.le
  refine ⟨N.mul a (e a), ?_⟩
  have hp := product_bound M N a (e a) a (e a)
  change pairDist M N (M.mul a (e a)) (N.mul a (e a)) ≤ w a at hp
  have he : M.mul a (e a) = x := M.mul_partner x a
  rw [he] at hp
  exact hp.trans ha

/-- Main theorem. The strict hypothesis is exactly D < n²/28. -/
theorem moufang_quadraticity (M N : MoufangTable α)
    (h : 28 * tableDistance M N < Fintype.card α * Fintype.card α) :
    ∃ f : α ≃ α, ∀ a b : α, f (M.mul a b) = N.mul (f a) (f b) := by
  classical
  let f : α → α := fun x => Classical.choose (exists_match M N x)
  have hf : ∀ x, pairDist M N x (f x) ≤ 8 * tableDistance M N :=
    fun x => Classical.choose_spec (exists_match M N x)
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    have ht := pair_triangle M N M a (f a) b
    rw [pair_comm N M (f a) b, hab] at ht
    have hs := pair_separation M hne
    have hfa := hf a
    have hfb := hf b
    rw [hab] at hfa
    omega
  let F : α ≃ α := Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
  refine ⟨F, ?_⟩
  intro a b
  change f (M.mul a b) = N.mul (f a) (f b)
  by_contra hne
  have hs := pair_separation N hne
  have hp := product_bound M N a b (f a) (f b)
  have ha := hf a
  have hb := hf b
  have hc := hf (M.mul a b)
  unfold pairDist at ha hb
  have hp' : pairDist M N (M.mul a b) (N.mul (f a) (f b)) ≤ 48 * tableDistance M N := by
    omega
  have ht := pair_triangle N M N (f (M.mul a b)) (M.mul a b) (N.mul (f a) (f b))
  rw [pair_comm N M (f (M.mul a b)) (M.mul a b)] at ht
  omega

/-- The bijection preserves the identity as well as multiplication. -/
theorem moufang_quadraticity_unital (M N : MoufangTable α)
    (h : 28 * tableDistance M N < Fintype.card α * Fintype.card α) :
    ∃ f : α ≃ α, f M.one = N.one ∧
      ∀ a b : α, f (M.mul a b) = N.mul (f a) (f b) := by
  obtain ⟨f, hf⟩ := moufang_quadraticity M N h
  obtain ⟨a, ha⟩ := f.surjective N.one
  have he := hf M.one a
  rw [M.one_mul, ha, N.mul_one] at he
  exact ⟨f, he.symm, hf⟩

end Distance

#print axioms moufang_quadraticity_unital

end MoufangRigidity
