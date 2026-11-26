module
public import HeadInsert

@[expose] public section

/-! Correctness of the selective deletion pre-step. The incoming scan is
executed, and its absence result is derived from the actual old parent.
Unsettled levels are deliberately retained for the subsequent first hit. -/
namespace DynamicLexBFS.HeadDelete
open Completion HeadFields SelectiveParentView
variable {α : Type} [DecidableEq α]

theorem correct_cost (E : α → α → Bool) (r x y : α) (V pre post : List α) (state : AuxCore.State α)
    (neighbors : List α) (hm : AuxCore.Model E r V (pre ++ x :: post) state)
    (hy : y ∉ pre ++ [x]) (ha : E x y = true)
    (hn : ∀ p, p ∈ neighbors ↔ Dynamic.update false E x y p y = true) :
    view state.base.core.globalOrder.position (pre.length+1) (delete state x y neighbors).1 =
      ParentState.first (Dynamic.update false E x y) r (pre ++ [x]) ∧
      (delete state x y neighbors).2 ≤ 10*neighbors.length+5 := by
  have hp := GlobalOrder.pivot_position state.base.core.globalOrder pre post x hm.core.core.globalOrder
  have ho := old_view E r x V pre post state hm
  have hflag := pivot_flag E r x V pre post state hm
  have hx : x ∉ pre := by
    intro hx
    exact (List.nodup_append.mp hm.core.core.rooted.2.1).2.2 x hx x (by simp) rfl
  have hyr : y ≠ r := by
    intro he
    apply hy
    simpa only [he] using root_in_cut E r x V pre post hm.core.core.rooted
  have hchange := ParentPrefixEdit.delete_head E r x y pre hx hyr ha
  have hhead : view state.base.core.globalOrder.position (pre.length+1) (delete state x y neighbors).1 y =
      ParentState.first (Dynamic.update false E x y) r (pre ++ [x]) y := by
    by_cases hc : state.values.parent y = some x
    · have hs := DeletionPrefixScan.actual_scan E r x y V pre post state neighbors hm hc hn
      have hout : (delete state x y neighbors).1 = putParent state.values y none := by
        simp only [delete,hp,Option.getD_some,ite_eq_left hc,hs.1]
      have hcurrent : view state.base.core.globalOrder.position (pre.length+1) state.values y = some x := by
        simp [view,hc,indexedRetain,hflag]
      have hfirst := (congrFun ho y).symm.trans hcurrent
      rw [hout,hchange,hfirst,ite_eq_left rfl]
      simp [view,putParent,indexedRetain]
    · have hout : (delete state x y neighbors).1 = state.values := by simp [delete,hc]
      have hnot : ParentState.first E r (pre ++ [x]) y ≠ some x := by
        intro hh
        have hv := (congrFun ho y).trans hh
        exact hc ((retained_pivot _ _ x (state.values.parent y) hflag).mp hv)
      rw [hout,ho,hchange,ite_eq_right hnot]
  constructor
  · exact view_changed false E r x y (pre ++ [x]) _ _ state.values (delete state x y neighbors).1 ho hhead
      (fun v hv => (delete_frame state x y v neighbors hv).1)
  · by_cases hc : state.values.parent y = some x
    · have hs := DeletionPrefixScan.actual_scan E r x y V pre post state neighbors hm hc hn
      simp only [delete,hp,Option.getD_some,ite_eq_left hc,hs.1,hs.2,Nat.le_refl]
    · simp only [delete,ite_eq_right hc]
      omega

theorem levels_unchanged (E : α → α → Bool) (r x y : α) (V pre post : List α)
    (state : AuxCore.State α) (neighbors : List α) (hm : AuxCore.Model E r V (pre ++ x :: post) state)
    (hn : ∀ p, p ∈ neighbors ↔ Dynamic.update false E x y p y = true) :
    (delete state x y neighbors).1.level = state.values.level := by
  by_cases hc : state.values.parent y = some x
  · have hp := GlobalOrder.pivot_position state.base.core.globalOrder pre post x hm.core.core.globalOrder
    have hs := DeletionPrefixScan.actual_scan E r x y V pre post state neighbors hm hc hn
    simp only [delete,hp,Option.getD_some,ite_eq_left hc,hs.1,putParent]
  · simp only [delete,ite_eq_right hc]

theorem prefix_fields (state : AuxCore.State α) (x y : α) (pre neighbors : List α) (hy : y ∉ pre ++ [x]) :
    ∀ v ∈ pre ++ [x], (delete state x y neighbors).1.parent v = state.values.parent v ∧
      (delete state x y neighbors).1.level v = state.values.level v := by
  intro v hv
  exact delete_frame state x y v neighbors (fun he => hy (he ▸ hv))

end DynamicLexBFS.HeadDelete
