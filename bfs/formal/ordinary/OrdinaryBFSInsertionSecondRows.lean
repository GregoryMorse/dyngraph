module
public import OrdinaryBFSInsertionFirstRows
public import OrdinaryBFSSecondComplete
public import OrdinaryBFSInsertionLevelArray

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. The second sweep leaves ordered physical rows for all
owners in the first written order. The head uses its actual dispatch
row. The other owners use the retained sublists from the head edit. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionSecondRows
open OrdinaryBFSState OrdinaryBFSInsertionWindow OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerExit
open OrdinaryBFSSecondWindow OrdinaryBFSInsertionLabels OrdinaryBFSInsertionLevelArray
open OrdinaryBFSSecondBeforeHead OrdinaryBFSAfterHeadRows OrdinaryBFSSecondComplete OrdinaryBFSPostTailRows
open OrdinaryBFSInsertionOwnerRows OrdinaryBFSCountedRowFrame OrdinaryBFSParentLoop
open OrdinaryBFSSecondHead
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem segment_contains_row (r : α) (rows : α → List α) (order : List α) (start count j : Nat)
    (lower : start ≤ j) (upper : j < start+count) :
    (rows (Relabel.position order r j)).Sublist (segment r rows order start count) := by
  induction count with
  | zero => omega
  | succ n ih =>
    rw [segment]
    by_cases earlier : j < start+n
    · exact (ih earlier).trans (List.sublist_append_left _ _)
    · have same : j = start+n := by omega
      rw [same]
      exact List.sublist_append_right _ _

theorem seen_rows_segment (r : α) (old : State α) (x y : α) (done : List α) (start count : Nat) :
    seenRows r old x y done start count = segment r (afterRows old x y) done start count := by
  induction count with
  | zero => rfl
  | succ n ih => rw [seenRows,segment,ih]

theorem second_processed_rows (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α) (f t : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t) (labels : Labels (Dynamic.update true E x y) r done f.tree)
    (firstRows : ∀ p ∈ done, storedLevel f.tree p < target → PrefixRow r f.tree done p)
    (headRow : ChildRow r t.tree y (headChildren old x y f)) (model : VirtualTree.Model r t.tree)
    (unique : (done ++ secondLayer r old x y w done f).Nodup) :
    ∀ p ∈ done, PrefixRow r t.tree (done ++ secondLayer r old x y w done f) p := by
  let G := Dynamic.update true E x y
  let early := seenRows r old x y done w.last (done.idxOf y-w.last)
  let late := segment r (keptRows old x y f) done (done.idxOf y+1) (done.length-(done.idxOf y+1))
  let layer := secondLayer r old x y w done f
  have shape : layer = (early ++ headChildren old x y f) ++ late := rfl
  have before := (layer_semantics E r old valid x y target w done f seed.begins seed.read seed.cut).1
  have bounded (p : α) (mem : p ∈ done) : storedLevel f.tree p ≤ target :=
    stored_levels_bounded G r done f.tree labels target (fun v hv => (before v).mp hv) p mem
  obtain ⟨headLower,headUpper,_⟩ := head_bounds E r old valid x y target w done f t seed
  have lowerCut := (second_window E r old valid x y target w done f seed.begins seed.read seed.cut).2.1
  intro p member
  by_cases head : p = y
  · subst p
    have middle : (headChildren old x y f).Sublist layer := by
      rw [shape]
      exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
    have exactRow := retained_filter r t.tree y (done ++ layer) _ model headRow unique
      (middle.trans (List.sublist_append_right _ _))
    change ChildRow r t.tree y ((done ++ layer).filter (fun v => decide (VirtualTree.parent r t.tree v = some y)))
    rwa [←exactRow]
  · let row := keptRows old x y f p
    have physical : ChildRow r t.tree p row := seed.rows p head
    have retained : row.Sublist (afterRows old x y p) := List.filter_sublist
    have sub : row.Sublist (done ++ layer) := by
      by_cases oldLayer : storedLevel f.tree p < target
      · have beforeRow := firstRows p member oldLayer
        have eq : afterRows old x y p = done.filter (fun v => decide (VirtualTree.parent r f.tree v = some p)) :=
          child_row_unique r f.tree p _ _ (seed.cut.rows p) beforeRow
        have inDone : (afterRows old x y p).Sublist done := by rw [eq]; exact List.filter_sublist
        exact retained.trans (inDone.trans (List.sublist_append_left _ _))
      · obtain ⟨d,field,shortest⟩ := labels.shortest p member
        have same : d = target := by
          have low := bounded p member
          simp only [storedLevel,field,Option.getD_some] at low oldLayer
          omega
        have pDepth : AtDistance G r p target := same ▸ shortest
        have low := rank_in_drop done seed.cut.ready.written.unique p w.last ((lowerCut p).mpr pDepth)
        have high := List.idxOf_lt_length_of_mem member
        by_cases first : done.idxOf p < done.idxOf y
        · have inside := segment_contains_row r (afterRows old x y) done w.last
            (done.idxOf y-w.last) (done.idxOf p) low (by omega)
          rw [at_index done r p member,←seen_rows_segment r old x y done] at inside
          have inLayer : early.Sublist layer := by
            rw [shape]
            exact (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
          exact retained.trans (inside.trans (inLayer.trans (List.sublist_append_right _ _)))
        · have neq : done.idxOf p ≠ done.idxOf y := by
            intro eq
            have yMember := List.idxOf_lt_length_iff.mp headUpper
            have same := congrArg (Relabel.position done r) eq
            rw [at_index done r p member,at_index done r y yMember] at same
            exact head same
          have inside := segment_contains_row r (keptRows old x y f) done (done.idxOf y+1)
            (done.length-(done.idxOf y+1)) (done.idxOf p) (by omega) (by omega)
          rw [at_index done r p member] at inside
          have inLayer : late.Sublist layer := by rw [shape]; exact List.sublist_append_right _ _
          exact inside.trans (inLayer.trans (List.sublist_append_right _ _))
    have exactRow := retained_filter r t.tree p (done ++ layer) row model physical unique sub
    change ChildRow r t.tree p ((done ++ layer).filter (fun v => decide (VirtualTree.parent r t.tree v = some p)))
    rwa [←exactRow]

end DynamicLexBFS.OrdinaryBFSInsertionSecondRows
