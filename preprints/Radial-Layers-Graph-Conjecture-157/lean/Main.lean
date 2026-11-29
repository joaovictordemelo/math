import Mathlib

/-!
# Graffiti.pc 157: abstract counting lemmas (draft)

This file formalizes the finite-set counting step conditional on the leaf
inclusions supplied by the BFS construction in paper.tex. It does not yet
formalize the graph, the BFS construction, or the maximum over spanning trees.
No compilation was performed in the preparation environment.
-/

namespace RadialLeaves

/-- A vertex in a maximal distance layer has no child of greater depth. -/
theorem maximal_depth_no_child {V : Type*} (depth : V → ℕ)
    (u : V) (hmax : ∀ v : V, depth v ≤ depth u) :
    ¬ ∃ v : V, depth v = depth u + 1 := by
  rintro ⟨v, hv⟩
  have h := hmax v
  omega

/-- Pendant and outer-layer vertices are counted only once. -/
theorem leaf_union_bound {V : Type*} [DecidableEq V]
    (P R L : Finset V) (hP : P ⊆ L) (hR : R ⊆ L) :
    P.card + (R \ P).card ≤ L.card := by
  have hd : Disjoint P (R \ P) := by
    refine Finset.disjoint_left.mpr ?_
    intro v hvP hvR
    exact (Finset.mem_sdiff.mp hvR).2 hvP
  have hs : P ∪ (R \ P) ⊆ L := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact hP h
    · exact hR (Finset.mem_sdiff.mp h).1
  calc
    P.card + (R \ P).card = (P ∪ (R \ P)).card :=
      (Finset.card_union_of_disjoint hd).symm
    _ ≤ L.card := Finset.card_le_card hs

/-- Directed edge pairs have both endpoints in the non-pendant outer layer.
The equality `E.card = 2 * m` expresses the two orientations per undirected
edge. The conclusion is the squared form of the conjecture's bound for L. -/
theorem radial_squared_bound {V : Type*} [DecidableEq V]
    (P R L : Finset V) (E : Finset (V × V)) (m : ℕ)
    (hP : P ⊆ L) (hR : R ⊆ L)
    (hE : E ⊆ (R \ P) ×ˢ (R \ P)) (hdouble : E.card = 2 * m) :
    2 * m ≤ (L.card - P.card) * (L.card - P.card) := by
  have hcount := leaf_union_bound P R L hP hR
  have hk : (R \ P).card ≤ L.card - P.card := by omega
  have he : E.card ≤ (R \ P).card * (R \ P).card := by
    simpa only [Finset.card_product] using (Finset.card_le_card hE)
  calc
    2 * m = E.card := hdouble.symm
    _ ≤ (R \ P).card * (R \ P).card := he
    _ ≤ (L.card - P.card) * (L.card - P.card) := Nat.mul_le_mul hk hk

end RadialLeaves

#print axioms RadialLeaves.leaf_union_bound
#print axioms RadialLeaves.radial_squared_bound
