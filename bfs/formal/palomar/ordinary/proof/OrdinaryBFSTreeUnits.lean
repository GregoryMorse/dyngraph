module
public import VirtualCleanupStep
public import VirtualReparent

@[expose] public section

set_option autoImplicit false

/-! BFS:revised:accounting. These numerical consequences of the indexed
tree programs use their existing cost models. The functional invariants
for the same programs remain the responsibility of the calling proofs. -/
namespace DynamicLexBFS.OrdinaryBFSTreeUnits
variable {α : Type} [DecidableEq α]

theorem detach_units (r p v : α) (s : VirtualTree.State α) :
    (VirtualEdges.removeEdge r s p v).2 ≤ 13 := by
  unfold VirtualEdges.removeEdge
  split
  · change 8 ≤ 13
    decide
  · change 13 ≤ 13
    decide

theorem attach_units (r p v : α) (s : VirtualTree.State α) :
    (VirtualEdges.addEdge r s p v).2 ≤ 13 := by
  unfold VirtualEdges.addEdge
  split
  · change 7 ≤ 13
    decide
  · change 13 ≤ 13
    decide

theorem prepare_units (r v : α) (s : VirtualTree.State α) :
    (VirtualPrepare.prepare r s v).2 ≤ 17 := by
  cases parent : s.parent v with
  | none =>
    simp only [VirtualPrepare.prepare,parent]
    change 14 ≤ 17
    decide
  | some p =>
    simp only [VirtualPrepare.prepare,parent]
    split
    · have bound := detach_units r p v s
      change (VirtualEdges.removeEdge r s p v).2+4 ≤ 17
      omega
    · change 4 ≤ 17
      decide

theorem cleanup_tree_units (r v : α) (s : VirtualTree.State α) :
    (VirtualCleanupStep.erase r s v).2 ≤ 30 := by
  have prepared := prepare_units r v s
  change (VirtualPrepare.prepare r s v).2 + 11 + 2 ≤ 30
  omega

theorem reparent_units (r owner v : α) (s : VirtualTree.State α) :
    (VirtualReparent.reparent r s owner v).2 ≤ 36 := by
  have prepared := prepare_units r v s
  have attached := attach_units r owner v (VirtualPrepare.prepare r s v).1
  change (VirtualPrepare.prepare r s v).2 +
    (VirtualEdges.addEdge r (VirtualPrepare.prepare r s v).1 owner v).2 + 2 + 4 ≤ 36
  omega

end DynamicLexBFS.OrdinaryBFSTreeUnits
