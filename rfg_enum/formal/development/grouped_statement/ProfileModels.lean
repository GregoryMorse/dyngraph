module
public import CountingModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Total vertex mass and number of cycles of a finite permutation profile. -/
def cycleMass (p : NumericCycleProfile) : Nat :=
  ((List.finRange (p.bound+1)).map (fun i => i.val*p.multiplicity i.val)).sum

def cycleCount (p : NumericCycleProfile) : Nat :=
  ((List.finRange (cycleMass p+1)).map (fun i => p.multiplicity i.val)).sum

/-- The literal canonical carrier: one position for each vertex of each cycle. -/
abbrev CycleVertices (p : NumericCycleProfile) :=
  (i : (length : Fin (p.bound+1)) × Fin (p.multiplicity length.val)) × Fin i.1.val

theorem cycle_vertex_positive (p : NumericCycleProfile) (v : CycleVertices p) : 0<v.1.1.val := by
  have bound := v.2.isLt
  omega

/-- Rotate each cycle by one. No graph-counting operation occurs here. -/
def cycleSuccessor (p : NumericCycleProfile) (v : CycleVertices p) : CycleVertices p :=
  ⟨v.1,⟨(v.2.val+1)%v.1.1.val,Nat.mod_lt _ (cycle_vertex_positive p v)⟩⟩

/-- A fresh fixed root together with the given canonical private cycles. -/
def rootedCycleSuccessor (p : NumericCycleProfile) : Option (CycleVertices p) → Option (CycleVertices p) :=
  Option.map (cycleSuccessor p)

/-- Actual invariant loopless strongly connected graphs with a valid fresh root.
This fixes the meaning of the recursive fixed-header table independently. -/
def cycleFixedStrong (p : NumericCycleProfile) : Nat :=
  Nat.card {E : Option (CycleVertices p) → Option (CycleVertices p) → Prop //
    Strong E ∧ Loopless E ∧ T1T2Collapse E none ∧
      ∀ a b, E a b ↔ E (rootedCycleSuccessor p a) (rootedCycleSuccessor p b)}

/-- Bilinear number of cross-edge orbits, with ordinary gcd coefficients. -/
def cycleKernel (p q : NumericCycleProfile) : Nat :=
  ((List.finRange (cycleMass p+1)).map (fun i =>
    ((List.finRange (cycleMass q+1)).map (fun j =>
      p.multiplicity i.val*(q.multiplicity j.val*Nat.gcd i.val j.val))).sum)).sum

end ReducibleFlow.Statement
