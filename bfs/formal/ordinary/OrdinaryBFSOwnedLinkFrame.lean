module
public import OwnedChildRelease

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. The two link maps have a default value
at every nonmember address. The append and release instructions preserve
that support property. Sentinel addresses are reserved per owner. -/
namespace DynamicLexBFS.OrdinaryBFSOwnedLinkFrame
open OwnedChildLists
variable {α : Type} [DecidableEq α]

def MemberSupport (heap : Heap α) (rows : α → List α) : Prop :=
  ∀ p v, v ∉ rows p → heap.next (member p v) = member p v ∧ heap.prev (member p v) = member p v

omit [DecidableEq α] in
theorem empty_support : MemberSupport (OwnedChildLists.empty : Heap α) (fun _ => []) :=
  fun _ _ _ => ⟨rfl,rfl⟩

omit [DecidableEq α] in
theorem absent_address (rows : α → List α) (q w : α) (outside : w ∉ rows q) (p : α) :
    member q w ∉ sentinel p :: (rows p).map (member p) := by
  intro seen
  rcases List.mem_cons.mp seen with root | inside
  · cases root
  · obtain ⟨v,present,same⟩ := List.mem_map.mp inside
    have own := Sum.inr.inj same
    have eqP : p = q := congrArg Prod.fst own
    have eqV : v = w := congrArg Prod.snd own
    exact outside (eqP ▸ eqV ▸ present)

theorem append_support (heap : Heap α) (rows : α → List α) (p v : α) (h : Model heap rows)
    (sparse : MemberSupport heap rows) :
    MemberSupport (append heap p v).1 (writeRow rows p (rows p ++ [v])) := by
  let newRows := writeRow rows p (rows p ++ [v])
  intro q w outside
  change w ∉ newRows q at outside
  have noOld : w ∉ rows q := by
    intro old
    apply outside
    by_cases owner : q = p
    · subst q
      simp [newRows,writeRow,old]
    · simpa [newRows,writeRow,owner] using old
  have noNew := absent_address newRows q w outside p
  have offSentinel : member q w ≠ sentinel p := by simp [member,sentinel]
  have offFresh : member q w ≠ member p v := by
    intro eq
    apply noNew
    rw [eq]
    simp [newRows,writeRow]
  have leftIn : heap.prev (sentinel p) ∈ sentinel p :: ((rows p).map (member p)).reverse := by
    rw [IndexedLinks.path_first heap.prev (sentinel p) (sentinel p) _ (h p).2.2]
    cases ((rows p).map (member p)).reverse <;> simp
  have offLeft : member q w ≠ heap.prev (sentinel p) := by
    intro eq
    apply absent_address rows q w noOld p
    rw [eq]
    simpa only [List.mem_cons,List.mem_reverse] using leftIn
  have ready := sparse q w noOld
  simpa only [append,IndexedLinks.insert_run,IndexedLinks.insertBeforeState,IndexedLinks.write,
    ite_eq_right offSentinel,ite_eq_right offFresh,ite_eq_right offLeft] using ready

theorem release_support (heap : Heap α) (rows : α → List α) (p v : α) (pre post : List α)
    (h : Model heap rows) (row : rows p = pre ++ v :: post) (sparse : MemberSupport heap rows) :
    MemberSupport (OwnedChildRelease.remove heap p v).1 (writeRow rows p (pre ++ post)) := by
  let newRows := writeRow rows p (pre ++ post)
  intro q w outside
  change w ∉ newRows q at outside
  by_cases removed : member q w = member p v
  · simp [OwnedChildRelease.remove,IndexedLinks.initList,IndexedLinks.run,IndexedLinks.setField,IndexedLinks.write,removed]
  · have noOld : w ∉ rows q := by
      intro old
      by_cases owner : q = p
      · subst q
        rw [row] at old
        rcases List.mem_append.mp old with inPre | rest
        · exact outside (by simp [newRows,writeRow,inPre])
        · rcases List.mem_cons.mp rest with same | inPost
          · exact removed (by simp [same])
          · exact outside (by simp [newRows,writeRow,inPost])
      · exact outside (by simpa [newRows,writeRow,owner] using old)
    have shaped : IndexedLinks.Rep heap (sentinel p)
        (pre.map (member p) ++ member p v :: post.map (member p)) := by
      simpa only [row,List.map_append,List.map_cons] using h p
    have sides := IndexedLinks.links_at heap (sentinel p) (member p v) _ _ shaped
    have avoids := absent_address newRows q w outside p
    have isLeft : heap.prev (member p v) ∈ sentinel p :: (newRows p).map (member p) := by
      rw [sides.1]
      have old := IndexedLinks.last_member (sentinel p) (pre.map (member p))
      simpa only [newRows,writeRow,ite_true,List.map_append,List.cons_append] using
        List.mem_append_left (post.map (member p)) old
    have isRight : heap.next (member p v) ∈ sentinel p :: (newRows p).map (member p) := by
      rw [sides.2]
      cases post <;> simp [newRows,writeRow]
    have offLeft : member q w ≠ heap.prev (member p v) := fun eq => avoids (eq.symm ▸ isLeft)
    have offRight : member q w ≠ heap.next (member p v) := fun eq => avoids (eq.symm ▸ isRight)
    have original := sparse q w noOld
    simpa only [OwnedChildRelease.remove,OwnedChildLists.remove,IndexedLinks.unlink_run,IndexedLinks.unlinkState,
      IndexedLinks.initList,IndexedLinks.run,IndexedLinks.setField,IndexedLinks.write,ite_eq_right removed,ite_eq_right offLeft,
      ite_eq_right offRight] using original

end DynamicLexBFS.OrdinaryBFSOwnedLinkFrame
