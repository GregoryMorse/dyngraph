module
public import OwnedChildMove

@[expose] public section

/-! Relate arbitrary sibling rows to actual owner fields. List witnesses
are used only in proofs; the indexed edit programs need owner and child
handles, not a scan or a decomposition supplied at execution time. -/
namespace DynamicLexBFS.OwnedChildOwners
open OwnedChildLists OwnedChildMove
variable {α : Type} [DecidableEq α]

def writeParent (parents : α → Option α) (v : α) (value : Option α) : α → Option α :=
  fun w => if w = v then value else parents w

omit [DecidableEq α] in
theorem empty_owners : Owners (fun _ : α => []) (fun _ => none) := by
  intro p v
  simp

theorem write_twice (parents : α → Option α) (v : α) (a b : Option α) :
    writeParent (writeParent parents v a) v b = writeParent parents v b := by
  funext w
  by_cases hw : w = v <;> simp [writeParent,hw]

theorem row_comm (rows : α → List α) (p q : α) (xs ys : List α) (hpq : p ≠ q) :
    writeRow (writeRow rows p xs) q ys = writeRow (writeRow rows q ys) p xs := by
  funext w
  by_cases hp : w = p
  · subst w
    simp [writeRow,hpq]
  · by_cases hq : w = q <;> simp [writeRow,hp,hq,Ne.symm hpq]

omit [DecidableEq α] in
theorem erased_not_member (pre post : List α) (v : α) (hn : (pre ++ v :: post).Nodup) :
    v ∉ pre ++ post := by
  intro hv
  rcases List.mem_append.mp hv with hp | hq
  · exact (List.nodup_append.mp hn).2.2 v hp v (by simp) rfl
  · exact (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1 hq

theorem remove_owners (rows : α → List α) (parents : α → Option α) (p v : α) (pre post : List α)
    (ho : Owners rows parents) (hr : rows p = pre ++ v :: post) (hn : (rows p).Nodup) :
    Owners (writeRow rows p (pre ++ post)) (writeParent parents v none) := by
  have hp : parents v = some p := (ho p v).mp (by rw [hr]; simp)
  have hnov : v ∉ pre ++ post := erased_not_member pre post v (by simpa only [← hr] using hn)
  intro q w
  by_cases hq : q = p
  · subst q
    by_cases hw : w = v
    · subst w
      simp [writeRow,writeParent,hnov]
    · have hmem : w ∈ pre ++ v :: post ↔ w ∈ pre ++ post := by simp [hw]
      have hh := ho p w
      rw [hr,hmem] at hh
      simpa only [writeRow,ite_true,writeParent,ite_eq_right hw] using hh
  · by_cases hw : w = v
    · subst w
      have hnot : v ∉ rows q := by
        intro hv
        exact hq (Option.some.inj (((ho q v).mp hv).symm.trans hp))
      simp [writeRow,hq,writeParent,hnot]
    · simpa only [writeRow,ite_eq_right hq,writeParent,ite_eq_right hw] using ho q w

theorem append_owners (rows : α → List α) (parents : α → Option α) (p v : α)
    (ho : Owners rows parents) (hv : parents v = none) :
    Owners (writeRow rows p (rows p ++ [v])) (writeParent parents v (some p)) := by
  intro q w
  by_cases hq : q = p
  · subst q
    by_cases hw : w = v
    · subst w
      simp [writeRow,writeParent]
    · simpa only [writeRow,ite_true,List.mem_append,List.mem_singleton,hw,or_false,
        writeParent,ite_false] using ho p w
  · by_cases hw : w = v
    · subst w
      have hn : v ∉ rows q := by
        intro hm
        have hh := (ho q v).mp hm
        rw [hv] at hh
        cases hh
      simp [writeRow,hq,writeParent,hn,Ne.symm hq]
    · simpa only [writeRow,ite_eq_right hq,writeParent,ite_eq_right hw] using ho q w

theorem move_owners (rows : α → List α) (parents : α → Option α) (p q v : α) (pre post : List α)
    (ho : Owners rows parents) (hr : rows p = pre ++ v :: post) (hn : (rows p).Nodup) (hpq : p ≠ q) :
    Owners (writeRow (writeRow rows p (pre ++ post)) q (rows q ++ [v])) (writeParent parents v (some q)) := by
  have hd := remove_owners rows parents p v pre post ho hr hn
  have hp : writeParent parents v none v = none := by simp [writeParent]
  have ha := append_owners (writeRow rows p (pre ++ post)) (writeParent parents v none) q v hd hp
  simpa only [writeRow,ite_eq_right (Ne.symm hpq),write_twice] using ha

theorem move_owners_reversed (rows : α → List α) (parents : α → Option α) (p q v : α) (pre post : List α)
    (ho : Owners rows parents) (hr : rows p = pre ++ v :: post) (hn : (rows p).Nodup) (hpq : p ≠ q) :
    Owners (writeRow (writeRow rows q (rows q ++ [v])) p (pre ++ post)) (writeParent parents v (some q)) := by
  rw [← row_comm rows p q (pre ++ post) (rows q ++ [v]) hpq]
  exact move_owners rows parents p q v pre post ho hr hn hpq

end DynamicLexBFS.OwnedChildOwners
