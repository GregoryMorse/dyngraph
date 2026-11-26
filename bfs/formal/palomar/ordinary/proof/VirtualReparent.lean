module
public import VirtualPrepare

@[expose] public section

/-! Concrete reparenting and level assignment refine the logical first-hit
field operation. The same-parent branch keeps all links. Other branches
create or detach the target, attach its new real edge, and write its level. -/
namespace DynamicLexBFS.VirtualReparent
open VirtualTree VirtualTreeFacts VirtualLevels OwnedChildOwners
variable {α : Type} [DecidableEq α]

def reparent (r : α) (state : State α) (p v : α) : State α × Nat :=
  let prepared := VirtualPrepare.prepare r state v
  let attached := VirtualEdges.addEdge r prepared.1 p v
  let leveled := setLevel attached.1 v ((attached.1.level p).getD 0+1)
  (leveled.1,prepared.2+attached.2+leveled.2+4)

theorem reparent_correct_cost (r : α) (state : State α) (p v : α) (hm : Model r state)
    (hv : v ≠ r) (hpv : p ≠ v) (hp : state.present p = true) :
    Model r (reparent r state p v).1 ∧
      fields r (reparent r state p v).1 =
        AuxFields.put (fields r state) v (some p) (some ((state.level p).getD 0+1)) ∧
      (reparent r state p v).2 ≤ 36 := by
  let prepared := VirtualPrepare.prepare r state v
  let attached := VirtualEdges.addEdge r prepared.1 p v
  have hc := VirtualPrepare.correct_cost r state v hm hv
  have ha := VirtualEdges.add_correct_cost r prepared.1 p v hc.1.valid hc.1.raw hc.1.dummy (hc.1.monotone p hp)
  have hactive : attached.1.present v = true := (congrFun ha.2.2.2.1 v).trans hc.1.present
  have hlevel : attached.1.level p = state.level p := (congrFun ha.2.2.1 p).trans (hc.1.levels p hpv)
  have hlevels : ∀ w, w ≠ v → attached.1.level w = state.level w := by
    intro w hw
    exact (congrFun ha.2.2.1 w).trans (hc.1.levels w hw)
  have hparents : parent r attached.1 = writeParent (parent r state) v (some p) := by
    rw [ha.2.1,hc.1.parents,write_twice]
  refine ⟨set_model r attached.1 v ((attached.1.level p).getD 0+1) ha.1 hv hactive,?_,?_⟩
  · have hf := fields_after r state attached.1 v p ((attached.1.level p).getD 0+1) hparents hlevels
    rw [hlevel] at hf
    change fields r (setLevel attached.1 v ((attached.1.level p).getD 0+1)).1 = _
    rw [hlevel]
    exact hf
  · have hprepare := hc.2
    have hattached := ha.2.2.2.2
    change prepared.2+attached.2+2+4 ≤ 36
    change prepared.2 ≤ 17 at hprepare
    change attached.2 ≤ 13 at hattached
    omega

def assign (r : α) (state : State α) (p v : α) : State α × Nat :=
  if state.parent v = some p then
    let leveled := setLevel state v ((state.level p).getD 0+1)
    (leveled.1,leveled.2+2)
  else
    let attached := reparent r state p v
    (attached.1,attached.2+2)

theorem assign_correct_cost (r : α) (state : State α) (p v : α) (hm : Model r state)
    (hv : v ≠ r) (hpr : p ≠ r) (hpv : p ≠ v) (hp : state.present p = true) :
    Model r (assign r state p v).1 ∧
      fields r (assign r state p v).1 = FirstHitStore.assign (fields r state) p v ∧
      (assign r state p v).2 ≤ 38 := by
  by_cases hsame : state.parent v = some p
  · have hnormal : (fields r state).parent v = some p := (raw_nonroot r state v p hpr).mpr hsame
    have hactive := (hm.parent_present v p hsame).1
    simp only [assign,ite_eq_left hsame]
    refine ⟨set_model r state v ((state.level p).getD 0+1) hm hv hactive,?_,by change 2+2 ≤ 38; decide⟩
    rw [FirstHitStore.assign,ite_eq_left hnormal]
    simpa only [fields] using set_fields r state v ((state.level p).getD 0+1)
  · have hnormal : (fields r state).parent v ≠ some p := by
      intro hh
      exact hsame ((raw_nonroot r state v p hpr).mp hh)
    have hc := reparent_correct_cost r state p v hm hv hpv hp
    simp only [assign,ite_eq_right hsame]
    refine ⟨hc.1,?_,?_⟩
    · rw [FirstHitStore.assign,ite_eq_right hnormal]
      simpa only [fields] using hc.2.1
    · have hcost := hc.2.2
      omega

end DynamicLexBFS.VirtualReparent
