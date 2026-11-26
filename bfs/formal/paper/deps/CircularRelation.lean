module
public import CircularIndexValues
public import OwnedChildFamily

@[expose] public section

/-! Observational refinement of the sentinel child-list machine. The two
representations have the same ordered vertex rows. The relation does not
equate inactive sentinel fields with optional node fields and introduces
no executable reconstruction or shadow tree. -/
namespace DynamicLexBFS.CircularRelation
open CircularIndex CircularIndexValues
variable {α : Type} [DecidableEq α]

def Related (state : State α α) (heap : OwnedChildLists.Heap α) : Prop :=
  ∃ rows : α → List Nat, Model state rows ∧ OwnedChildLists.Model heap (values state rows)

omit [DecidableEq α] in
theorem empty_related : Related (empty : State α α) OwnedChildLists.empty := by
  exact ⟨fun _ => [],CircularIndex.empty_model,OwnedChildLists.empty_model⟩

theorem append_refines (state : State α α) (heap : OwnedChildLists.Heap α) (p v : α)
    (hr : Related state heap) (hv : state.index p v = none) :
    Related (CircularIndexAppend.append state p v).1 (OwnedChildLists.append heap p v).1 ∧
      (CircularIndexAppend.append state p v).2 ≤ 4*(OwnedChildLists.append heap p v).2 := by
  obtain ⟨rows,hm,hrep⟩ := hr
  have hc := CircularIndexAppend.correct_cost state rows hm p v hv
  have ha := OwnedChildLists.append_correct_cost heap (values state rows) p v hrep
    ((CircularIndexValues.lookup_none state rows hm p v).mp hv)
  have he : values (CircularIndexAppend.append state p v).1 (CircularIndexAppend.rowsAfter rows p state.nextId) =
      OwnedChildLists.writeRow (values state rows) p (values state rows p ++ [v]) := by
    funext q
    exact CircularIndexValues.append_values state rows hm p v hv q
  refine ⟨⟨CircularIndexAppend.rowsAfter rows p state.nextId,hc.1,?_⟩,?_⟩
  · rw [he]
    exact ha.1
  · rw [ha.2]
    have hb := hc.2.2
    omega

theorem erase_refines (state : State α α) (heap : OwnedChildLists.Heap α) (p v : α)
    (hr : Related state heap) (hv : state.index p v ≠ none) :
    Related (CircularIndexErase.erase state p v).1 (OwnedChildRelease.remove heap p v).1 ∧
      (CircularIndexErase.erase state p v).2 ≤ 4*(OwnedChildRelease.remove heap p v).2 := by
  obtain ⟨rows,hm,hrep⟩ := hr
  obtain ⟨h,pre,post,hi,hrow,hout,hnone,hnull,hcost⟩ :=
    CircularIndexErase.correct_cost state rows hm p v hv
  have hvalue := CircularIndexValues.erase_values state rows hm p v h pre post hi hrow p
  have ha := OwnedChildRelease.correct_cost heap (values state rows) p v
    (pre.filterMap state.payload) (post.filterMap state.payload) hrep hvalue.1
  have he : values (CircularIndexErase.erase state p v).1 (CircularFamily.replace rows p (pre ++ post)) =
      OwnedChildLists.writeRow (values state rows) p (pre.filterMap state.payload ++ post.filterMap state.payload) := by
    funext q
    exact (CircularIndexValues.erase_values state rows hm p v h pre post hi hrow q).2
  refine ⟨⟨CircularFamily.replace rows p (pre ++ post),hout,?_⟩,?_⟩
  · rw [he]
    exact ha.1
  · rw [ha.2]
    omega

theorem append_erase_refines (state : State α α) (heap : OwnedChildLists.Heap α) (p q v : α)
    (hr : Related state heap) (hpq : p ≠ q)
    (hp : state.index p v ≠ none) (hq : state.index q v = none) :
    Related (CircularIndexTransfer.appendErase state p q v).1 (OwnedChildMove.appendRemove heap p q v).1 ∧
      (CircularIndexTransfer.appendErase state p q v).2 ≤ 4*(OwnedChildMove.appendRemove heap p q v).2 := by
  obtain ⟨rows,hm,hrep⟩ := hr
  cases hi : state.index p v with
  | none => exact False.elim (hp hi)
  | some h =>
    have hh := (hm.coherent p v h).mp hi
    obtain ⟨pre,post,hrow⟩ := List.mem_iff_append.mp hh.1
    have hvalue := CircularIndexValues.erase_values state rows hm p v h pre post hi hrow p
    have hnot := (CircularIndexValues.lookup_none state rows hm q v).mp hq
    have ha := OwnedChildMove.append_remove_correct_cost heap (values state rows) p q v
      (pre.filterMap state.payload) (post.filterMap state.payload) hrep hpq hvalue.1 hnot
    have hc := CircularIndexTransfer.append_erase_known state rows hm p q v h pre post hpq hi hq hrow
    have had := append_refines state heap q v ⟨rows,hm,hrep⟩ hq
    have hsource : (CircularIndexAppend.append state q v).1.index p v ≠ none := by
      rw [CircularIndexAppend.append_run state rows hm q v hq]
      change putIndex state.index q v (some state.nextId) p v ≠ none
      rw [put_index_other_owner _ q p v v _ hpq,hi]
      simp
    have hcut := erase_refines (CircularIndexAppend.append state q v).1
      (OwnedChildLists.append heap q v).1 p v had.1 hsource
    refine ⟨hcut.1,?_⟩
    rw [ha.2]
    have hb := hc.2.2.2.2.2
    omega

theorem erase_append_refines (state : State α α) (heap : OwnedChildLists.Heap α) (p q v : α)
    (hr : Related state heap) (hpq : p ≠ q)
    (hp : state.index p v ≠ none) (hq : state.index q v = none) :
    Related (CircularIndexTransfer.eraseAppend state p q v).1 (OwnedChildMove.removeAppend heap p q v).1 ∧
      (CircularIndexTransfer.eraseAppend state p q v).2 ≤ 4*(OwnedChildMove.removeAppend heap p q v).2 := by
  obtain ⟨rows,hm,hrep⟩ := hr
  cases hi : state.index p v with
  | none => exact False.elim (hp hi)
  | some h =>
    have hh := (hm.coherent p v h).mp hi
    obtain ⟨pre,post,hrow⟩ := List.mem_iff_append.mp hh.1
    have hvalue := CircularIndexValues.erase_values state rows hm p v h pre post hi hrow p
    have hnot := (CircularIndexValues.lookup_none state rows hm q v).mp hq
    have ha := OwnedChildMove.remove_append_correct_cost heap (values state rows) p q v
      (pre.filterMap state.payload) (post.filterMap state.payload) hrep hpq hvalue.1 hnot
    have hc := CircularIndexTransfer.erase_append_known state rows hm p q v h pre post hpq hi hq hrow
    have hcut := erase_refines state heap p v ⟨rows,hm,hrep⟩ hp
    have htarget : (CircularIndexErase.erase state p v).1.index q v = none := by
      rw [CircularIndexErase.erase_run state p v h hi]
      change putIndex state.index p v none q v = none
      rw [put_index_other_owner _ p q v v none (Ne.symm hpq)]
      exact hq
    have had := append_refines (CircularIndexErase.erase state p v).1
      (OwnedChildRelease.remove heap p v).1 q v hcut.1 htarget
    refine ⟨had.1,?_⟩
    rw [ha.2]
    have hb := hc.2.2.2.2.2
    omega

end DynamicLexBFS.CircularRelation
