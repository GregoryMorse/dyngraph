module
public import CircularTreePrepare

@[expose] public section

/-! Reparenting composes preparation, actual indexed edge attachment and
the delayed level write. Assignment retains the same-parent fast path. -/
namespace DynamicLexBFS.CircularTreeReparent
open CircularTree
variable {α : Type} [DecidableEq α]

def reparent (r : α) (state : State α) (p v : α) : State α × Nat :=
  let prepared := CircularTreePrepare.prepare r state v
  let attached := CircularTreeEdges.addEdge r prepared.1 p v
  let leveled := CircularTreeLevels.setLevel attached.1 v ((attached.1.level p).getD 0+1)
  (leveled.1,prepared.2+attached.2+leveled.2+4)

def assign (r : α) (state : State α) (p v : α) : State α × Nat :=
  if state.parent v = some p then
    let leveled := CircularTreeLevels.setLevel state v ((state.level p).getD 0+1)
    (leveled.1,leveled.2+2)
  else
    let attached := reparent r state p v
    (attached.1,attached.2+2)

theorem reparent_refines (r : α) (state : State α) (reference : VirtualTree.State α) (p v : α)
    (hr : Related r state reference) (hm : VirtualTree.Model r reference) (hv : v ≠ r) :
    Related r (reparent r state p v).1 (VirtualReparent.reparent r reference p v).1 ∧
      (reparent r state p v).2 ≤ 4*(VirtualReparent.reparent r reference p v).2 := by
  let prepared := CircularTreePrepare.prepare r state v
  let oldPrepared := VirtualPrepare.prepare r reference v
  let attached := CircularTreeEdges.addEdge r prepared.1 p v
  let oldAttached := VirtualEdges.addEdge r oldPrepared.1 p v
  have hp := CircularTreePrepare.refines r state reference v hr hm hv
  have hvp := VirtualPrepare.correct_cost r reference v hm hv
  have ha := CircularTreeEdges.add_refines r prepared.1 oldPrepared.1 p v hp.1 hvp.1.raw hvp.1.dummy
  have hlevel : attached.1.level p = oldAttached.1.level p := congrFun ha.1.level p
  have hl := CircularTreeLevels.set_refines r attached.1 oldAttached.1 v
    ((oldAttached.1.level p).getD 0+1) ha.1
  constructor
  · change Related r
      (CircularTreeLevels.setLevel attached.1 v ((attached.1.level p).getD 0+1)).1
      (VirtualLevels.setLevel oldAttached.1 v ((oldAttached.1.level p).getD 0+1)).1
    rw [hlevel]
    exact hl.1
  · change prepared.2+attached.2+2+4 ≤ 4*(oldPrepared.2+oldAttached.2+2+4)
    have hpb : prepared.2 ≤ 4*oldPrepared.2 := hp.2
    have hab : attached.2 ≤ 4*oldAttached.2 := ha.2
    omega

theorem assign_refines (r : α) (state : State α) (reference : VirtualTree.State α) (p v : α)
    (hr : Related r state reference) (hm : VirtualTree.Model r reference) (hv : v ≠ r) :
    Related r (assign r state p v).1 (VirtualReparent.assign r reference p v).1 ∧
      (assign r state p v).2 ≤ 4*(VirtualReparent.assign r reference p v).2 := by
  by_cases hs : reference.parent v = some p
  · have hl : state.level p = reference.level p := congrFun hr.level p
    have hc := CircularTreeLevels.set_refines r state reference v ((reference.level p).getD 0+1) hr
    simp only [assign,VirtualReparent.assign,hr.parent,ite_eq_left hs,hl]
    exact ⟨hc.1,by change 2+2 ≤ 4*(2+2); decide⟩
  · have hc := reparent_refines r state reference p v hr hm hv
    simp only [assign,VirtualReparent.assign,hr.parent,ite_eq_right hs]
    refine ⟨hc.1,?_⟩
    have hb := hc.2
    omega

end DynamicLexBFS.CircularTreeReparent
