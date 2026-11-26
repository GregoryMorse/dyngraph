module
public import CircularHeadInsert
public import VirtualHeadDelete

@[expose] public section

/-! The circular deletion head executes the incoming scan. On a completed
old state its result is proved absent by the old first-parent invariant. -/
namespace DynamicLexBFS.CircularHeadDelete
variable {α : Type} [DecidableEq α]

def run (r : α) (position : PositionStore.Store α) (tree : CircularTree.State α)
    (x y : α) (neighbors : List α) : CircularTree.State α × Nat :=
  let T := (position x).getD 0
  if CircularHeadTests.deleteTest r tree x y then
    let cut := CircularTreeEdges.removeEdge r tree x y
    let found := DeletionPrefixScan.scan position T y neighbors none
    match found.1 with
    | none => (cut.1,cut.2+found.2+5)
    | some p =>
      let attached := CircularTreeEdges.addEdge r cut.1 p y
      let leveled := CircularTreeLevels.setLevel attached.1 y ((attached.1.level p).getD 0+1)
      (leveled.1,cut.2+found.2+attached.2+leveled.2+10)
  else (tree,3)

theorem refines (E : α → α → Bool) (r x y : α) (V pre post : List α)
    (state : AuxCore.State α) (tree : CircularTree.State α) (reference : VirtualTree.State α)
    (neighbors : List α)
    (hm : AuxCore.Model E r V (pre ++ x :: post) state) (ht : VirtualTree.Model r reference)
    (hf : VirtualTree.fields r reference = state.values)
    (he : ∀ p, p ∈ neighbors ↔ Dynamic.update false E x y p y = true)
    (hr : CircularTree.Related r tree reference) :
    CircularTree.Related r (run r state.base.core.globalOrder.position tree x y neighbors).1
      (VirtualHeadDelete.run r state.base.core.globalOrder.position reference x y neighbors).1 ∧
      (run r state.base.core.globalOrder.position tree x y neighbors).2 ≤
        4*(VirtualHeadDelete.run r state.base.core.globalOrder.position reference x y neighbors).2 := by
  have heq := CircularHeadTests.delete_iff r tree reference x y hr
  by_cases htest : VirtualHeadTests.deleteTest r reference x y
  · have hphysical := heq.mpr htest
    have hlogical := (VirtualHeadTests.delete_iff E r x y V (pre ++ x :: post) state reference hm ht hf).mp htest
    have hparent : VirtualTree.parent r reference y = some x :=
      (congrArg (fun s : AuxFields.State α => s.parent y) hf).trans hlogical
    have hc := CircularTreeEdges.remove_refines r tree reference x y hr hparent
    have hs := DeletionPrefixScan.actual_scan E r x y V pre post state neighbors hm hlogical he
    have hx := GlobalOrder.pivot_position state.base.core.globalOrder pre post x hm.core.core.globalOrder
    have hscan : (DeletionPrefixScan.scan state.base.core.globalOrder.position
        ((state.base.core.globalOrder.position x).getD 0) y neighbors none).1 = none := by
      simpa only [hx,Option.getD_some] using hs.1
    simp only [run,VirtualHeadDelete.run,ite_eq_left hphysical,ite_eq_left htest,hscan]
    refine ⟨hc.1,?_⟩
    have hb := hc.2
    omega
  · have hphysical : ¬ CircularHeadTests.deleteTest r tree x y := fun hh => htest (heq.mp hh)
    simp only [run,VirtualHeadDelete.run,ite_eq_right hphysical,ite_eq_right htest]
    exact ⟨hr,by decide⟩

end DynamicLexBFS.CircularHeadDelete
