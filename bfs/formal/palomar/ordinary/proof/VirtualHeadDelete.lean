module
public import VirtualHeadInsert

@[expose] public section

/-! Concrete deletion head correction. The incoming scan is executed,
although its absence result follows from the old first-parent invariant.
The scan's alternative branch remains in the executable definition. -/
namespace DynamicLexBFS.VirtualHeadDelete
variable {α : Type} [DecidableEq α]

def run (r : α) (position : PositionStore.Store α) (tree : VirtualTree.State α)
    (x y : α) (neighbors : List α) : VirtualTree.State α × Nat :=
  let T := (position x).getD 0
  if VirtualHeadTests.deleteTest r tree x y then
    let cut := VirtualEdges.removeEdge r tree x y
    let found := DeletionPrefixScan.scan position T y neighbors none
    match found.1 with
    | none => (cut.1,cut.2+found.2+5)
    | some p =>
      let attached := VirtualEdges.addEdge r cut.1 p y
      let leveled := VirtualLevels.setLevel attached.1 y ((attached.1.level p).getD 0+1)
      (leveled.1,cut.2+found.2+attached.2+leveled.2+10)
  else (tree,3)

theorem removed_fields (r : α) (tree : VirtualTree.State α) (x y : α)
    (ht : VirtualTree.Model r tree) (hp : VirtualTree.parent r tree y = some x) :
    VirtualTree.fields r (VirtualEdges.removeEdge r tree x y).1 =
      HeadFields.putParent (VirtualTree.fields r tree) y none := by
  have hc := VirtualEdges.remove_correct_cost r tree x y ht hp
  apply VirtualLevels.fields_ext
  · exact hc.2.1
  · exact hc.2.2.1

theorem correct_cost (E : α → α → Bool) (r x y : α) (V pre post : List α)
    (state : AuxCore.State α) (tree : VirtualTree.State α) (neighbors : List α)
    (hm : AuxCore.Model E r V (pre ++ x :: post) state) (ht : VirtualTree.Model r tree)
    (hf : VirtualTree.fields r tree = state.values)
    (he : ∀ p, p ∈ neighbors ↔ Dynamic.update false E x y p y = true) :
    VirtualTree.Model r (run r state.base.core.globalOrder.position tree x y neighbors).1 ∧
      VirtualTree.fields r (run r state.base.core.globalOrder.position tree x y neighbors).1 =
        (HeadFields.delete state x y neighbors).1 ∧
      (run r state.base.core.globalOrder.position tree x y neighbors).2 ≤ 10*neighbors.length+18 := by
  have heq := VirtualHeadTests.delete_iff E r x y V (pre ++ x :: post) state tree hm ht hf
  by_cases htest : VirtualHeadTests.deleteTest r tree x y
  · have hlogical := heq.mp htest
    have hparent : VirtualTree.parent r tree y = some x :=
      (congrArg (fun s : AuxFields.State α => s.parent y) hf).trans hlogical
    have hc := VirtualEdges.remove_correct_cost r tree x y ht hparent
    have hs := DeletionPrefixScan.actual_scan E r x y V pre post state neighbors hm hlogical he
    have hx := GlobalOrder.pivot_position state.base.core.globalOrder pre post x hm.core.core.globalOrder
    have hscan : (DeletionPrefixScan.scan state.base.core.globalOrder.position
        ((state.base.core.globalOrder.position x).getD 0) y neighbors none).1 = none := by
      simpa only [hx,Option.getD_some] using hs.1
    have hcharge := DeletionPrefixScan.scan_charge state.base.core.globalOrder.position
      ((state.base.core.globalOrder.position x).getD 0) y neighbors none
    simp only [run,ite_eq_left htest,hscan]
    refine ⟨hc.1,?_,?_⟩
    · simp only [HeadFields.delete,ite_eq_left hlogical,hscan]
      rw [removed_fields r tree x y ht hparent,hf]
    · rw [hcharge]
      have hcost := hc.2.2.2.2
      omega
  · have hlogical : state.values.parent y ≠ some x := fun hh => htest (heq.mpr hh)
    simp only [run,ite_eq_right htest]
    refine ⟨ht,?_,by omega⟩
    rw [HeadFields.delete,ite_eq_right hlogical]
    exact hf

end DynamicLexBFS.VirtualHeadDelete
