module
public import CircularTreeReparent
public import VirtualCleanupStep

@[expose] public section

/-! Circular cleanup executes preparation followed by indexed node
removal. Validity of a completed removal is supplied by the leaf-safe
cleanup invariant when this procedure is composed over a deletion stream. -/
namespace DynamicLexBFS.CircularCleanupStep
variable {α : Type} [DecidableEq α]

def erase (r : α) (state : CircularTree.State α) (v : α) : CircularTree.State α × Nat :=
  let prepared := CircularTreePrepare.prepare r state v
  let removed := CircularTreeNodes.removeNode r prepared.1 v
  (removed.1,prepared.2+removed.2+2)

theorem refines (r : α) (state : CircularTree.State α) (reference : VirtualTree.State α) (v : α)
    (hr : CircularTree.Related r state reference) (hm : VirtualTree.Model r reference) (hv : v ≠ r) :
    CircularTree.Related r (erase r state v).1 (VirtualCleanupStep.erase r reference v).1 ∧
      (erase r state v).2 ≤ 4*(VirtualCleanupStep.erase r reference v).2 := by
  let prepared := CircularTreePrepare.prepare r state v
  let oldPrepared := VirtualPrepare.prepare r reference v
  have hc := CircularTreePrepare.refines r state reference v hr hm hv
  have hp := VirtualPrepare.correct_cost r reference v hm hv
  have he := CircularTreeNodes.remove_refines r prepared.1 oldPrepared.1 v hc.1 hp.1.raw
  refine ⟨he.1,?_⟩
  change prepared.2+(CircularTreeNodes.removeNode r prepared.1 v).2+2 ≤
    4*(oldPrepared.2+(VirtualNodeRemoval.removeNode r oldPrepared.1 v).2+2)
  have hb : prepared.2 ≤ 4*oldPrepared.2 := hc.2
  have hd := he.2
  omega

end DynamicLexBFS.CircularCleanupStep
