import Mathlib

/-! Candidate formalization of the two Kepka–Němec questions (Loops '03).
    See README for compilation status. All quantification is universe-polymorphic. -/

set_option maxHeartbeats 0
set_option maxRecDepth 4096

universe u
namespace IsotopicUniversality

structure QG (A : Type u) where
  m : A → A → A
  l : A → A → A
  r : A → A → A
  ml : ∀ x y, m x (l x y) = y
  lm : ∀ x y, l x (m x y) = y
  mr : ∀ x y, m (r x y) y = x
  rm : ∀ x y, r (m x y) y = x

def IsLoop {A : Type u} (Q : QG A) (e : A) : Prop :=
  (∀ x, Q.m e x = x) ∧ (∀ x, Q.m x e = x)

abbrev QClass := (A : Type u) → QG A → Prop

def Loops : QClass.{u} := fun _ Q => ∃ e, IsLoop Q e

structure Isotopy {A B : Type u} (Q : QG A) (P : QG B) where
  alpha : B → A
  beta : B → A
  gamma : B → A
  ba : Function.Bijective alpha
  bb : Function.Bijective beta
  bg : Function.Bijective gamma
  compat : ∀ x y, Q.m (alpha x) (beta y) = gamma (P.m x y)

def Isotopy.trans {A B C : Type u} {Q : QG A} {P : QG B} {R : QG C}
    (i : Isotopy Q P) (j : Isotopy P R) : Isotopy Q R where
  alpha := i.alpha ∘ j.alpha
  beta := i.beta ∘ j.beta
  gamma := i.gamma ∘ j.gamma
  ba := i.ba.comp j.ba
  bb := i.bb.comp j.bb
  bg := i.bg.comp j.bg
  compat x y := by
    change Q.m (i.alpha (j.alpha x)) (i.beta (j.beta y)) = i.gamma (j.gamma (R.m x y))
    rw [i.compat, j.compat]

def Universal (V : QClass.{u}) : Prop :=
  ∀ (A : Type u) (Q : QG A), Nonempty A →
    ∃ (B : Type u) (P : QG B), V B P ∧ Nonempty (Isotopy Q P)

-- For quasigroups, a surjective multiplication homomorphism also preserves divisions.
def Closed (V : QClass.{u}) : Prop :=
  ∀ (A B : Type u) (Q : QG A) (P : QG B), V A Q →
    ∀ f : A → B, Function.Surjective f →
      (∀ x y, f (Q.m x y) = P.m (f x) (f y)) → V B P

theorem hom_preserves_divisions {A B : Type u} (Q : QG A) (P : QG B)
    (f : A → B) (hm : ∀ x y, f (Q.m x y) = P.m (f x) (f y)) :
    (∀ x y, f (Q.l x y) = P.l (f x) (f y)) ∧
    (∀ x y, f (Q.r x y) = P.r (f x) (f y)) := by
  constructor
  · intro x y
    have h := hm x (Q.l x y)
    rw [Q.ml] at h
    calc
      f (Q.l x y) = P.l (f x) (P.m (f x) (f (Q.l x y))) := (P.lm _ _).symm
      _ = P.l (f x) (f y) := by rw [← h]
  · intro x y
    have h := hm (Q.r x y) y
    rw [Q.mr] at h
    calc
      f (Q.r x y) = P.r (P.m (f (Q.r x y)) (f y)) (f y) := (P.rm _ _).symm
      _ = P.r (f x) (f y) := by rw [← h]

-- Principal normalization of an arbitrary quasigroup.
def principal {A : Type u} (Q : QG A) (a b : A) : QG A where
  m x y := Q.m (Q.r x b) (Q.l a y)
  l x z := Q.m a (Q.l (Q.r x b) z)
  r z y := Q.m (Q.r z (Q.l a y)) b
  ml x y := by simp only [Q.lm, Q.ml]
  lm x y := by simp only [Q.lm, Q.ml]
  mr x y := by simp only [Q.rm, Q.mr]
  rm x y := by simp only [Q.rm, Q.mr]

theorem principal_loop {A : Type u} (Q : QG A) (a b : A) :
    IsLoop (principal Q a b) (Q.m a b) := by
  constructor
  · intro x
    change Q.m (Q.r (Q.m a b) b) (Q.l a x) = x
    rw [Q.rm, Q.ml]
  · intro x
    change Q.m (Q.r x b) (Q.l a (Q.m a b)) = x
    rw [Q.lm, Q.mr]

def principal_iso {A : Type u} (Q : QG A) (a b : A) :
    Isotopy Q (principal Q a b) where
  alpha x := Q.r x b
  beta y := Q.l a y
  gamma := id
  ba := by
    constructor
    · intro x y h
      have h' := congrArg (fun z => Q.m z b) h
      simpa only [Q.mr] using h'
    · intro x
      exact ⟨Q.m x b, Q.rm x b⟩
  bb := by
    constructor
    · intro x y h
      have h' := congrArg (Q.m a) h
      simpa only [Q.ml] using h'
    · intro x
      exact ⟨Q.m a x, Q.lm a x⟩
  bg := Function.bijective_id
  compat _ _ := rfl

theorem loops_universal : Universal (Loops : QClass.{u}) := by
  intro A Q hA
  obtain ⟨a⟩ := hA
  exact ⟨A, principal Q a a, ⟨Q.m a a, principal_loop Q a a⟩,
    ⟨principal_iso Q a a⟩⟩

-- Restricted direct power, with eventually neutral coordinates.
def Restricted (A : Type u) (e : A) :=
  { f : Nat → A // ∃ N : Nat, ∀ n, N ≤ n → f n = e }

def pointwise {A : Type u} {e : A} (op : A → A → A) (h : op e e = e)
    (x y : Restricted A e) : Restricted A e :=
  ⟨fun n => op (x.val n) (y.val n), by
    obtain ⟨N, hN⟩ := x.property
    obtain ⟨M, hM⟩ := y.property
    refine ⟨max N M, ?_⟩
    intro n hn
    change op (x.val n) (y.val n) = e
    rw [hN n (le_trans (le_max_left N M) hn),
        hM n (le_trans (le_max_right N M) hn), h]⟩

def restrictedQG {A : Type u} (Q : QG A) (e : A) (he : IsLoop Q e) :
    QG (Restricted A e) := by
  have hm : Q.m e e = e := he.1 e
  have hl : Q.l e e = e := by
    have h := Q.lm e e
    rwa [hm] at h
  have hr : Q.r e e = e := by
    have h := Q.rm e e
    rwa [hm] at h
  exact {
    m := pointwise Q.m hm
    l := pointwise Q.l hl
    r := pointwise Q.r hr
    ml := fun x y => Subtype.ext (funext fun n => Q.ml (x.val n) (y.val n))
    lm := fun x y => Subtype.ext (funext fun n => Q.lm (x.val n) (y.val n))
    mr := fun x y => Subtype.ext (funext fun n => Q.mr (x.val n) (y.val n))
    rm := fun x y => Subtype.ext (funext fun n => Q.rm (x.val n) (y.val n)) }

def neutral {A : Type u} (e : A) : Restricted A e := ⟨fun _ => e, ⟨0, fun _ _ => rfl⟩⟩

theorem coord_surjective {A : Type u} (e : A) (k : Nat) :
    Function.Surjective (fun x : Restricted A e => x.val k) := by
  intro x
  refine ⟨⟨fun j => if j = k then x else e, ⟨k+1, ?_⟩⟩, ?_⟩
  · intro n hn
    have h : n ≠ k := by omega
    simp [h]
  · simp

/-- Any class closed under surjective homomorphisms and universal under isotopy,
    if contained in loops, contains every loop. No free algebra assumptions. -/
theorem minimality (V : QClass.{u}) (hC : Closed V) (hU : Universal V)
    (hSub : ∀ (A : Type u) (Q : QG A), V A Q → Loops A Q) :
    ∀ (A : Type u) (Q : QG A), Loops A Q → V A Q := by
  intro A Q hQ
  obtain ⟨e, he⟩ := hQ
  let R := restrictedQG Q e he
  obtain ⟨B, P, hP, ⟨i⟩⟩ := hU (Restricted A e) R ⟨neutral e⟩
  obtain ⟨p, hp⟩ := hSub B P hP
  obtain ⟨N, hN⟩ := (i.alpha p).property
  obtain ⟨M, hM⟩ := (i.beta p).property
  let k := max N M
  have ha : (i.alpha p).val k = e := hN k (le_max_left N M)
  have hb : (i.beta p).val k = e := hM k (le_max_right N M)
  have hα (x : B) : (i.alpha x).val k = (i.gamma x).val k := by
    have h := congrArg (fun z : Restricted A e => z.val k) (i.compat x p)
    rw [hp.2 x] at h
    change Q.m ((i.alpha x).val k) ((i.beta p).val k) = (i.gamma x).val k at h
    rw [hb, he.2] at h
    exact h
  have hβ (y : B) : (i.beta y).val k = (i.gamma y).val k := by
    have h := congrArg (fun z : Restricted A e => z.val k) (i.compat p y)
    rw [hp.1 y] at h
    change Q.m ((i.alpha p).val k) ((i.beta y).val k) = (i.gamma y).val k at h
    rw [ha, he.1] at h
    exact h
  let f : B → A := fun x => (i.gamma x).val k
  apply hC B A P Q hP f
  · intro x
    obtain ⟨z, hz⟩ := coord_surjective e k x
    obtain ⟨y, hy⟩ := i.bg.2 z
    exact ⟨y, by change (i.gamma y).val k = x; rw [hy]; exact hz⟩
  · intro x y
    have h := congrArg (fun z : Restricted A e => z.val k) (i.compat x y)
    change Q.m ((i.alpha x).val k) ((i.beta y).val k) = (i.gamma (P.m x y)).val k at h
    rw [hα x, hβ y] at h
    exact h.symm

-- The counterexample variety. The distinguished left identity is term-definable.
def rho {A : Type u} (Q : QG A) (e x : A) : A := Q.l (Q.r x e) e

def W {A : Type u} (Q : QG A) : Prop :=
  ∃ e, (∀ x, Q.m e x = x) ∧ (∀ x, Q.m x e = rho Q e (rho Q e x))

def WEquations {A : Type u} (Q : QG A) : Prop :=
  (∀ x y, Q.r x x = Q.r y y) ∧
  (∀ z x, Q.m x (Q.r z z) = rho Q (Q.r z z) (rho Q (Q.r z z) x))

theorem W_equational {A : Type u} (Q : QG A) (hA : Nonempty A) : W Q ↔ WEquations Q := by
  constructor
  · rintro ⟨e, hl, hr⟩
    have h (x : A) : Q.r x x = e := by
      have h' := Q.rm e x
      rwa [hl x] at h'
    exact ⟨fun x y => (h x).trans (h y).symm, fun z x => by rw [h z]; exact hr x⟩
  · intro h
    obtain ⟨z⟩ := hA
    refine ⟨Q.r z z, ?_, h.2 z⟩
    intro x
    rw [h.1 z x, Q.mr]

def rightInv {A : Type u} (Q : QG A) (e : A) : A ≃ A where
  toFun x := Q.l x e
  invFun x := Q.r e x
  left_inv x := by
    change Q.r e (Q.l x e) = x
    have h := Q.rm x (Q.l x e)
    rwa [Q.ml] at h
  right_inv x := by
    change Q.l (Q.r e x) e = x
    have h := Q.lm (Q.r e x) x
    rwa [Q.mr] at h

def twist {A : Type u} (Q : QG A) (f : A ≃ A) : QG A where
  m x y := Q.m (f x) y
  l x y := Q.l (f x) y
  r x y := f.symm (Q.r x y)
  ml x y := Q.ml (f x) y
  lm x y := Q.lm (f x) y
  mr x y := by simp only [Equiv.apply_symm_apply, Q.mr]
  rm x y := by simp only [Q.rm, Equiv.symm_apply_apply]

def twist_iso {A : Type u} (Q : QG A) (f : A ≃ A) : Isotopy Q (twist Q f) where
  alpha := f
  beta := id
  gamma := id
  ba := f.bijective
  bb := Function.bijective_id
  bg := Function.bijective_id
  compat _ _ := rfl

theorem twist_mem {A : Type u} (Q : QG A) (e : A) (h : IsLoop Q e) :
    W (twist Q ((rightInv Q e).trans (rightInv Q e))) := by
  let r := rightInv Q e
  let f := r.trans r
  have hre : r e = e := by
    change Q.l e e = e
    have hh := Q.lm e e
    rwa [h.1 e] at hh
  have hfe : f e = e := by
    change r (r e) = e
    rw [hre, hre]
  have hrd (x : A) : Q.r x e = x := by
    have hh := Q.rm x e
    rwa [h.2 x] at hh
  have hρ (x : A) : rho (twist Q f) e x = r x := by
    change Q.l (f (f.symm (Q.r x e))) e = Q.l x e
    rw [Equiv.apply_symm_apply, hrd]
  refine ⟨e, ?_, ?_⟩
  · intro x
    change Q.m (f e) x = x
    rw [hfe, h.1]
  · intro x
    change Q.m (f x) e = rho (twist Q f) e (rho (twist Q f) e x)
    calc
      Q.m (f x) e = f x := h.2 (f x)
      _ = r (r x) := rfl
      _ = rho (twist Q f) e (rho (twist Q f) e x) := by
        rw [hρ, hρ]

theorem W_universal : Universal ((fun _ Q => W Q) : QClass.{u}) := by
  intro A Q hA
  obtain ⟨a⟩ := hA
  let L := principal Q a a
  let e := Q.m a a
  let f := (rightInv L e).trans (rightInv L e)
  exact ⟨A, twist L f, twist_mem L e (principal_loop Q a a),
    ⟨(principal_iso Q a a).trans (twist_iso L f)⟩⟩

-- Parastrophes in the fixed (multiplication,left division,right division) convention.
inductive Parastrophe where
  | mul | opposite | left | revLeft | right | revRight
  deriving DecidableEq, Repr

def parMul {A : Type u} (p : Parastrophe) (Q : QG A) : A → A → A :=
  match p with
  | .mul => Q.m
  | .opposite => fun x y => Q.m y x
  | .left => Q.l
  | .revLeft => fun x y => Q.l y x
  | .right => Q.r
  | .revRight => fun x y => Q.r y x

def loop5M : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 1, 2, 3, 4], ![1, 0, 3, 4, 2], ![2, 3, 4, 0, 1], ![3, 4, 1, 2, 0], ![4, 2, 0, 1, 3]]

def loop5L : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 1, 2, 3, 4], ![1, 0, 4, 2, 3], ![3, 4, 0, 1, 2], ![4, 2, 3, 0, 1], ![2, 3, 1, 4, 0]]

def loop5R : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 1, 4, 2, 3], ![1, 0, 3, 4, 2], ![2, 4, 0, 3, 1], ![3, 2, 1, 0, 4], ![4, 3, 2, 1, 0]]

def loop5 : QG (Fin 5) where
  m := loop5M
  l := loop5L
  r := loop5R
  ml := by decide
  lm := by decide
  mr := by decide
  rm := by decide

def opp5M : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 1, 2, 3, 4], ![1, 0, 3, 4, 2], ![2, 3, 4, 1, 0], ![3, 4, 0, 2, 1], ![4, 2, 1, 0, 3]]

def opp5L : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 1, 2, 3, 4], ![1, 0, 4, 2, 3], ![4, 3, 0, 1, 2], ![2, 4, 3, 0, 1], ![3, 2, 1, 4, 0]]

def opp5R : Fin 5 → Fin 5 → Fin 5 :=
  ![![0, 1, 3, 4, 2], ![1, 0, 4, 2, 3], ![2, 4, 0, 3, 1], ![3, 2, 1, 0, 4], ![4, 3, 2, 1, 0]]

def opp5 : QG (Fin 5) where
  m := opp5M
  l := opp5L
  r := opp5R
  ml := by decide
  lm := by decide
  mr := by decide
  rm := by decide

def cyc3M : Fin 3 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]]

def cyc3L : Fin 3 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![2, 0, 1], ![1, 2, 0]]

def cyc3R : Fin 3 → Fin 3 → Fin 3 :=
  ![![0, 2, 1], ![1, 0, 2], ![2, 1, 0]]

def cyc3 : QG (Fin 3) where
  m := cyc3M
  l := cyc3L
  r := cyc3R
  ml := by decide
  lm := by decide
  mr := by decide
  rm := by decide

def minus3M : Fin 3 → Fin 3 → Fin 3 :=
  ![![0, 2, 1], ![1, 0, 2], ![2, 1, 0]]

def minus3L : Fin 3 → Fin 3 → Fin 3 :=
  ![![0, 2, 1], ![1, 0, 2], ![2, 1, 0]]

def minus3R : Fin 3 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]]

def minus3 : QG (Fin 3) where
  m := minus3M
  l := minus3L
  r := minus3R
  ml := by decide
  lm := by decide
  mr := by decide
  rm := by decide

def revMinus3M : Fin 3 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![2, 0, 1], ![1, 2, 0]]

def revMinus3L : Fin 3 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]]

def revMinus3R : Fin 3 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![2, 0, 1], ![1, 2, 0]]

def revMinus3 : QG (Fin 3) where
  m := revMinus3M
  l := revMinus3L
  r := revMinus3R
  ml := by decide
  lm := by decide
  mr := by decide
  rm := by decide

theorem loop5_loop : IsLoop loop5 0 := by unfold IsLoop; decide
theorem cyc3_loop : IsLoop cyc3 0 := by unfold IsLoop; decide

-- Unfold W so that finite quantifiers receive decidability instances.
theorem loop5_not_W : ¬ W loop5 := by unfold W rho; decide
theorem opp5_not_W : ¬ W opp5 := by unfold W rho; decide
theorem minus3_not_W : ¬ W minus3 := by unfold W rho; decide
theorem revMinus3_not_W : ¬ W revMinus3 := by unfold W rho; decide

/-- For each of the six parastrophes, a loop has a parastrophe outside W.
    The finite counterexamples are given explicitly, with every quasigroup law checked. -/
theorem excludes_all_parastrophes (p : Parastrophe) :
    ∃ (A : Type) (Q P : QG A) (e : A), IsLoop Q e ∧
      (∀ x y, P.m x y = parMul p Q x y) ∧ ¬ W P := by
  cases p with
  | mul => exact ⟨Fin 5, loop5, loop5, 0, loop5_loop, by decide, loop5_not_W⟩
  | opposite => exact ⟨Fin 5, loop5, opp5, 0, loop5_loop, by decide, opp5_not_W⟩
  | left => exact ⟨Fin 3, cyc3, revMinus3, 0, cyc3_loop, by decide, revMinus3_not_W⟩
  | revLeft => exact ⟨Fin 3, cyc3, minus3, 0, cyc3_loop, by decide, minus3_not_W⟩
  | right => exact ⟨Fin 3, cyc3, minus3, 0, cyc3_loop, by decide, minus3_not_W⟩
  | revRight => exact ⟨Fin 3, cyc3, revMinus3, 0, cyc3_loop, by decide, revMinus3_not_W⟩

#print axioms loops_universal
#print axioms minimality
#print axioms W_equational
#print axioms W_universal
#print axioms excludes_all_parastrophes

end IsotopicUniversality
