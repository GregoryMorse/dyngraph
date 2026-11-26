module
public import HeadFields

@[expose] public section

/-! The selective insertion pre-step derives its new prefix-parent view
from the old fields and maintained cut index. It writes only the changed
head when the old parent is absent or lies after the pivot. -/
namespace DynamicLexBFS.HeadInsert
open Completion HeadFields SelectiveParentView
variable {α : Type} [DecidableEq α]

theorem correct_cost (E : α → α → Bool) (r x y : α) (V pre post : List α) (state : AuxCore.State α)
    (hm : AuxCore.Model E r V (pre ++ x :: post) state)
    (hy : y ∉ pre ++ [x]) (ha : E x y = false) :
    view state.base.core.globalOrder.position (pre.length+1) (insert state x y).1 =
      ParentState.first (Dynamic.update true E x y) r (pre ++ [x]) ∧
      (insert state x y).2 ≤ 12 := by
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
  have hchange := ParentPrefixEdit.insert_head E r x y pre hx hyr ha
  have hhead : view state.base.core.globalOrder.position (pre.length+1) (insert state x y).1 y =
      ParentState.first (Dynamic.update true E x y) r (pre ++ [x]) y := by
    by_cases hc : indexedRetain state.base.core.globalOrder.position (pre.length+1) (state.values.parent y) = none
    · have hnone : ParentState.first E r (pre ++ [x]) y = none := (congrFun ho y).symm.trans hc
      have hout : (insert state x y).1 =
          AuxFields.put state.values y (some x) (some ((state.values.level x).getD 0+1)) := by
        simp only [HeadFields.insert,hp,Option.getD_some,ite_eq_left hc]
      rw [hout,hchange,hnone]
      simp [view,AuxFields.put,indexedRetain,hflag]
    · have hout : (insert state x y).1 = state.values := by simp [HeadFields.insert,hp,hc]
      have hnot : ParentState.first E r (pre ++ [x]) y ≠ none := by
        intro hh
        exact hc ((congrFun ho y).trans hh)
      rw [hout,ho,hchange]
      cases hf : ParentState.first E r (pre ++ [x]) y with
      | none => exact False.elim (hnot hf)
      | some p => rfl
  constructor
  · exact view_changed true E r x y (pre ++ [x]) _ _ state.values (insert state x y).1 ho hhead
      (fun v hv => (insert_frame state x y v hv).1)
  · by_cases hc : indexedRetain state.base.core.globalOrder.position (pre.length+1) (state.values.parent y) = none
    · simp [HeadFields.insert,hp,hc]
    · simp [HeadFields.insert,hp,hc]

theorem prefix_fields (state : AuxCore.State α) (x y : α) (pre : List α) (hy : y ∉ pre ++ [x]) :
    ∀ v ∈ pre ++ [x], (insert state x y).1.parent v = state.values.parent v ∧
      (insert state x y).1.level v = state.values.level v := by
  intro v hv
  exact insert_frame state x y v (fun he => hy (he ▸ hv))

end DynamicLexBFS.HeadInsert
