module
public import OrdinaryBFSInsertionOwnerRows
public import OrdinaryBFSInsertionFirstOrder

@[expose] public section

set_option autoImplicit false

/-! BFS:22–24. At the first sweep exit, owners below the new depth
have exact linked child rows in the emitted numbering. The inserted
head ends its new parent's block. Every other retained row keeps the
relative order of its old children. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionFirstRows
open OrdinaryBFSState OrdinaryBFSInsertionWindow OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerParents
open OrdinaryBFSFirstLayerExit OrdinaryBFSRemainingLayer OrdinaryBFSPostTailRows OrdinaryBFSInitialParent
open OrdinaryBFSInsertionOwnerRows OrdinaryBFSSecondOrder OrdinaryBFSFastAlignment OrdinaryBFSInsertionLabels
open OrdinaryBFSCountedRowFrame OrdinaryBFSParentLoop
variable {α : Type} [DecidableEq α]

theorem sublist_of_ordered_subset (rank : α → Nat) (xs ys : List α)
    (left : xs.Pairwise (fun u v => rank u < rank v))
    (right : ys.Pairwise (fun u v => rank u < rank v)) (contained : xs ⊆ ys) : xs.Sublist ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => exact .slnil
    | cons a as =>
      have bad := contained (show a ∈ a::as by simp)
      cases bad
  | cons b bs ih =>
    cases xs with
    | nil => exact List.nil_sublist _
    | cons a as =>
      obtain ⟨earlier,leftTail⟩ := List.pairwise_cons.mp left
      obtain ⟨later,rightTail⟩ := List.pairwise_cons.mp right
      by_cases head : a = b
      · subst b
        refine .cons_cons a (ih as leftTail rightTail ?_)
        intro v mem
        refine (List.mem_cons.mp (contained (List.mem_cons_of_mem _ mem))).resolve_left ?_
        intro same
        subst v
        exact (Nat.lt_irrefl _) (earlier a mem)
      · have aInside : a ∈ bs := (List.mem_cons.mp (contained (by simp))).resolve_left head
        have omitted : b ∉ a::as := by
          intro mem
          have tail := (List.mem_cons.mp mem).resolve_left (Ne.symm head)
          exact (Nat.lt_asymm (earlier b tail) (later a aInside))
        refine .cons b (ih (a::as) (List.pairwise_cons.mpr ⟨earlier,leftTail⟩) rightTail ?_)
        intro v mem
        exact (List.mem_cons.mp (contained mem)).resolve_left (fun eq => omitted (eq ▸ mem))

theorem first_processed_rows (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done prior : List α) (s : OrdinaryBFSParentBody.State α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) (cut : AtCut r old x y target w w.last done s)
    (retained : prior = old.order.take prior.length)
    (shape : done = (prior ++ old.children x) ++ y::suffixRows r old x y
      (w.last-(old.order.idxOf x+1)) (old.order.idxOf x+1)) :
    ∀ p ∈ done, storedLevel s.tree p < target → PrefixRow r s.tree done p := by
  have semantics := layer_semantics E r old valid x y target w done s begins read cut
  have stable := (first_order E r old valid x y target w done prior begins read cut.ready.written.unique retained shape).1
  have finalOrder : done.Pairwise (fun u v => done.idxOf u < done.idxOf v) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj less
    simpa only [cut.ready.written.unique.idxOf_getElem i hi,
      cut.ready.written.unique.idxOf_getElem j hj] using less
  intro p member below
  let row := afterRows old x y p
  have real := cut.rows p
  have oldDepth : old.level p < target := by
    have field := (semantics.2 p member).1
    have away : p ≠ y := by
      intro head
      subst p
      simp [storedLevel,field,movedLevel] at below
    simpa only [storedLevel,field,movedLevel,ite_eq_right away,Option.getD_some] using below
  have ordered : row.Sublist done := by
    by_cases isTail : p = x
    · subst p
      let rest := suffixRows r old x y (w.last-(old.order.idxOf x+1)) (old.order.idxOf x+1)
      have there : (old.children x ++ [y]).Sublist (prior ++ ((old.children x ++ [y]) ++ rest)) :=
        (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
      change (afterRows old x y x).Sublist done
      rw [afterRows,ite_eq_left rfl,shape]
      simpa only [rest,List.append_assoc,List.singleton_append] using there
    · have children := later_row E r old valid x y p isTail
      have child (v : α) (mem : v ∈ row) : v ∈ old.children p ∧ v ≠ y := by
        change v ∈ afterRows old x y p at mem
        rw [children,List.mem_filter,decide_eq_true_eq] at mem
        exact mem
      have inside (v : α) (mem : v ∈ row) : v ∈ done := by
        obtain ⟨known,_,depth⟩ := child_depth E r old valid p v (child v mem).1
        have limit : old.level v ≤ target := by omega
        have distance := (first_distances E r old valid x y target begins v (old.level v) limit).mpr
          (Or.inr ⟨(child v mem).2,known,rfl⟩)
        exact (semantics.1 v).mpr ⟨_,limit,distance⟩
      have oldOrder : row.Pairwise (fun u v => old.order.idxOf u < old.order.idxOf v) := by
        change (afterRows old x y p).Pairwise _
        rw [children,valid.childLists]
        exact ((old_ranks_ordered E r old valid).sublist List.filter_sublist).sublist List.filter_sublist
      have ordered : row.Pairwise (fun u v => done.idxOf u < done.idxOf v) := by
        apply List.Pairwise.imp_of_mem _ oldOrder
        intro u v hu hv less
        exact stable u v (inside u hu) (inside v hv) (child u hu).2 (child v hv).2 less
      exact sublist_of_ordered_subset (fun v => done.idxOf v) row done ordered finalOrder inside
  have exactRow := retained_filter r s.tree p done row cut.ready.tree real cut.ready.written.unique ordered
  change ChildRow r s.tree p (done.filter (fun v => decide (VirtualTree.parent r s.tree v = some p)))
  rw [←exactRow]
  exact real

end DynamicLexBFS.OrdinaryBFSInsertionFirstRows
