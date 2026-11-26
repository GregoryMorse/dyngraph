module
public import VirtualHeadTests

@[expose] public section

/-! Concrete insertion head correction, with the raw-parent rank test
and the same node/edge/level writes used during suffix resumption. -/
namespace DynamicLexBFS.VirtualHeadInsert
variable {α : Type} [DecidableEq α]

def run (r : α) (position : PositionStore.Store α) (tree : VirtualTree.State α) (x y : α) :
    VirtualTree.State α × Nat :=
  let T := (position x).getD 0
  if VirtualHeadTests.insertTest r position T tree y then
    let changed := VirtualReparent.reparent r tree x y
    (changed.1,changed.2+6)
  else (tree,6)

theorem correct_cost (E : α → α → Bool) (r x y : α) (V pre post : List α)
    (state : AuxCore.State α) (tree : VirtualTree.State α)
    (hm : AuxCore.Model E r V (pre ++ x :: post) state) (ht : VirtualTree.Model r tree)
    (hf : VirtualTree.fields r tree = state.values) (hy : y ∉ pre ++ [x]) :
    VirtualTree.Model r (run r state.base.core.globalOrder.position tree x y).1 ∧
      VirtualTree.fields r (run r state.base.core.globalOrder.position tree x y).1 =
        (HeadFields.insert state x y).1 ∧
      (run r state.base.core.globalOrder.position tree x y).2 ≤ 42 := by
  have heq := VirtualHeadTests.insert_iff E r x y V pre post state tree hm ht hf
  by_cases htest : VirtualHeadTests.insertTest r state.base.core.globalOrder.position
      ((state.base.core.globalOrder.position x).getD 0) tree y = true
  · have hlogical := heq.mp htest
    have hroot := HeadFields.root_in_cut E r x V pre post hm.core.core.rooted
    have hyr : y ≠ r := fun he => hy (he ▸ hroot)
    have hxy : x ≠ y := by intro he; exact hy (by simp [← he])
    have hx := (VirtualCompleted.present_iff E r V (pre ++ x :: post) state tree hm ht hf x).mpr (by simp)
    have hc := VirtualReparent.reparent_correct_cost r tree x y ht hyr hxy hx
    have hl : tree.level x = state.values.level x := congrArg (fun s : AuxFields.State α => s.level x) hf
    simp only [run,ite_eq_left htest]
    refine ⟨hc.1,?_,?_⟩
    · rw [HeadFields.insert,ite_eq_left hlogical]
      rw [hc.2.1,hf,hl]
    · have hcost := hc.2.2
      omega
  · have hlogical : SelectiveParentView.indexedRetain state.base.core.globalOrder.position
        ((state.base.core.globalOrder.position x).getD 0) (state.values.parent y) ≠ none :=
      fun hh => htest (heq.mpr hh)
    simp only [run,ite_eq_right htest]
    refine ⟨ht,?_,by decide⟩
    rw [HeadFields.insert,ite_eq_right hlogical]
    exact hf

end DynamicLexBFS.VirtualHeadInsert
