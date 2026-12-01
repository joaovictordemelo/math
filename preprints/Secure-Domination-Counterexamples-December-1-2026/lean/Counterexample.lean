import Lean

/-!
Standalone finite-check candidate, NOT compiled or matched to MathDB's official target.
The 12 vertices 0,...,11 form three disjoint directed 4-cycles.
A subset is encoded as a natural-number bit mask below 2^12.
`native_decide` is intended for this finite computational certificate; this is
not a claim of compatibility with any external verifier's axiom policy.
-/
namespace SecureDominationCandidate

def vertices : List Nat := List.range 12

def arc (u v : Nat) : Bool :=
  decide (u / 4 = v / 4 ∧ v % 4 = (u + 1) % 4)

def chosen (s v : Nat) : Bool := s.testBit v

def outDominating (s : Nat) : Bool :=
  vertices.all fun v => chosen s v ||
    (vertices.any fun u => chosen s u && arc u v)

def exchange (s u v : Nat) : Nat := s - 2^u + 2^v

def secure (incoming : Bool) (s : Nat) : Bool :=
  outDominating s && (vertices.all fun v => chosen s v ||
    (vertices.any fun u => chosen s u &&
      (if incoming then arc u v else arc v u) &&
      outDominating (exchange s u v)))

def size (s : Nat) : Nat := (vertices.filter fun v => chosen s v).length

def positiveSemidegree : Bool := vertices.all fun v =>
  (vertices.any fun u => arc u v) && (vertices.any fun u => arc v u)

def noSmallSecure (incoming : Bool) : Bool :=
  (List.range (2^12)).all fun s => decide (8 < size s) || !secure incoming s

def witness : Nat := 7 + 7*16 + 7*256

-- Expected finite result; run Lean before treating it as checked.
theorem finiteCertificate :
    (positiveSemidegree && noSmallSecure true && noSmallSecure false &&
      secure true witness && secure false witness && decide (size witness = 9)) = true := by
  native_decide

end SecureDominationCandidate
