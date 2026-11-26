module
public import OwnedChildRelease

@[expose] public section

/-! The two transfer orders used by ordinary tree edge edits. The new
occurrence has its destination owner's address, so appending it cannot
overwrite the old occurrence before that occurrence is removed. Charges
here count link instructions; dictionary and allocation steps are separate. -/
namespace DynamicLexBFS.OwnedChildMove
open OwnedChildLists
variable {α : Type} [DecidableEq α]

def appendRemove (heap : Heap α) (source target v : α) : Heap α × Nat :=
  let added := append heap target v
  let removed := OwnedChildRelease.remove added.1 source v
  (removed.1,added.2+removed.2)

def removeAppend (heap : Heap α) (source target v : α) : Heap α × Nat :=
  let removed := OwnedChildRelease.remove heap source v
  let added := append removed.1 target v
  (added.1,removed.2+added.2)

theorem append_remove_correct_cost (heap : Heap α) (rows : α → List α) (p q v : α)
    (pre post : List α) (hm : Model heap rows) (hpq : p ≠ q)
    (hp : rows p = pre ++ v :: post) (hq : v ∉ rows q) :
    Model (appendRemove heap p q v).1 (writeRow (writeRow rows q (rows q ++ [v])) p (pre ++ post)) ∧
      (appendRemove heap p q v).2 = 11 := by
  have ha := append_correct_cost heap rows q v hm hq
  have hsource : writeRow rows q (rows q ++ [v]) p = pre ++ v :: post := by
    simp only [writeRow,ite_eq_right hpq,hp]
  have hr := OwnedChildRelease.correct_cost (append heap q v).1 (writeRow rows q (rows q ++ [v])) p v pre post ha.1 hsource
  refine ⟨hr.1,?_⟩
  change (append heap q v).2+(OwnedChildRelease.remove (append heap q v).1 p v).2 = 11
  rw [ha.2,hr.2]

theorem remove_append_correct_cost (heap : Heap α) (rows : α → List α) (p q v : α)
    (pre post : List α) (hm : Model heap rows) (hpq : p ≠ q)
    (hp : rows p = pre ++ v :: post) (hq : v ∉ rows q) :
    Model (removeAppend heap p q v).1 (writeRow (writeRow rows p (pre ++ post)) q (rows q ++ [v])) ∧
      (removeAppend heap p q v).2 = 11 := by
  have hr := OwnedChildRelease.correct_cost heap rows p v pre post hm hp
  have htarget : writeRow rows p (pre ++ post) q = rows q := by
    simp only [writeRow,ite_eq_right (Ne.symm hpq)]
  have hfresh : v ∉ writeRow rows p (pre ++ post) q := by rw [htarget]; exact hq
  have ha := append_correct_cost (OwnedChildRelease.remove heap p v).1 (writeRow rows p (pre ++ post)) q v hr.1 hfresh
  refine ⟨?_,?_⟩
  · change Model (append (OwnedChildRelease.remove heap p v).1 q v).1 _
    simpa only [htarget] using ha.1
  · change (OwnedChildRelease.remove heap p v).2+(append (OwnedChildRelease.remove heap p v).1 q v).2 = 11
    rw [hr.2,ha.2]

omit [DecidableEq α] in
theorem row_nodup (heap : Heap α) (rows : α → List α) (hm : Model heap rows) (p : α) : (rows p).Nodup := by
  exact List.Pairwise.of_map (member p) (fun _ _ hn he => hn (congrArg (member p) he))
    (List.nodup_cons.mp (hm p).1).2

def Owners (rows : α → List α) (parents : α → Option α) : Prop :=
  ∀ p v, v ∈ rows p ↔ parents v = some p

omit [DecidableEq α] in
theorem owner_unique (rows : α → List α) (parents : α → Option α) (ho : Owners rows parents)
    (v p q : α) (hp : v ∈ rows p) (hq : v ∈ rows q) : p = q := by
  exact Option.some.inj (((ho p v).mp hp).symm.trans ((ho q v).mp hq))

end DynamicLexBFS.OwnedChildMove
