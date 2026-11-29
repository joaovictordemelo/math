/-
Supplement to the preliminary manuscript. Core Lean only (no Mathlib).
Proposed formalization of the complementary projection identities on B × E.
This is NOT a formalization of the analytic reconstruction theorem.
Not compiler-tested at preparation time.
-/
import Lean

namespace BolCampbellHausdorff

variable {B E : Type}

def tangent (add : B → B → B) (beta : E → B) (w : B × E) : B :=
  add w.1 (beta w.2)

def proj (add : B → B → B) (beta : E → B) (zE : E)
    (w : B × E) : B × E :=
  (tangent add beta w, zE)

def rem (neg : B → B) (beta : E → B) (w : B × E) : B × E :=
  (neg (beta w.2), w.2)

-- P(P(w)) = P(w), using beta(0)=0 and the additive identity.
theorem proj_idempotent (add : B → B → B) (beta : E → B)
    (zB : B) (zE : E) (hb : beta zE = zB)
    (hz : ∀ x : B, add x zB = x) (w : B × E) :
    proj add beta zE (proj add beta zE w) = proj add beta zE w := by
  simp [proj, tangent, hb, hz]

-- R(R(w)) = R(w) holds directly.
theorem rem_idempotent (neg : B → B) (beta : E → B) (w : B × E) :
    rem neg beta (rem neg beta w) = rem neg beta w := by
  rfl

-- P(R(w)) = 0.
theorem proj_rem_zero (add : B → B → B) (neg : B → B)
    (beta : E → B) (zB : B) (zE : E)
    (hc : ∀ x : B, add (neg x) x = zB) (w : B × E) :
    proj add beta zE (rem neg beta w) = (zB, zE) := by
  simp [proj, tangent, rem, hc]

-- R(P(w)) = 0.
theorem rem_proj_zero (add : B → B → B) (neg : B → B)
    (beta : E → B) (zB : B) (zE : E)
    (hb : beta zE = zB) (hn : neg zB = zB) (w : B × E) :
    rem neg beta (proj add beta zE w) = (zB, zE) := by
  simp [rem, proj, hb, hn]

-- P(w)+R(w)=w, using componentwise addition.
theorem split_sum (add : B → B → B) (addE : E → E → E)
    (neg : B → B) (beta : E → B) (zE : E)
    (hc : ∀ x y : B, add (add x y) (neg y) = x)
    (he : ∀ p : E, addE zE p = p) (w : B × E) :
    (add (proj add beta zE w).1 (rem neg beta w).1,
      addE (proj add beta zE w).2 (rem neg beta w).2) = w := by
  cases w with
  | mk x p => simp [proj, tangent, rem, hc, he]

#print axioms proj_idempotent
#print axioms rem_idempotent
#print axioms proj_rem_zero
#print axioms rem_proj_zero
#print axioms split_sum

end BolCampbellHausdorff
