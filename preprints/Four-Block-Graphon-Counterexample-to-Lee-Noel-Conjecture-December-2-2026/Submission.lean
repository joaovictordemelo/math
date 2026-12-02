import Std

/-! Finite arithmetic certificate only. The analytic interpretation as a
four-block graphon is proved in paper.tex, not formalized here. -/

def matrix : List (List Nat) :=
  [[61, 1, 32, 32], [1, 61, 32, 32],
   [32, 32, 3, 63], [32, 32, 63, 3]]

def entry (i j : Nat) : Nat := (((matrix[i]?).getD [])[j]?).getD 0

def complementEntry (i j : Nat) : Nat := 64 - entry i j

def numerator (A : Nat → Nat → Nat) : Nat :=
  (List.range 4).foldl (fun acc i =>
    acc + (List.range 4).foldl (fun acc j =>
      acc + (List.range 4).foldl (fun acc k =>
        acc + (List.range 4).foldl (fun acc l =>
          acc + A i j * A j k * A k i * A i l) 0) 0) 0) 0

def denominator : Nat := 4^4 * 64^4

theorem red_numerator : numerator entry = 267899168 := by native_decide

theorem blue_numerator : numerator complementEntry = 267899168 := by native_decide

theorem paw_pair_certificate :
    128 * (numerator entry ^ 2 + numerator complementEntry ^ 2) <
      denominator ^ 2 := by native_decide
