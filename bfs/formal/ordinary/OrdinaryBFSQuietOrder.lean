module
public import OrdinaryBFSSecondComplete
public import OrdinaryBFSNextScanMetric

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. A retained predecessor cannot overtake a vertex that was
earlier at the same original distance. Compare the actual ordered child
rows, including the head's retained and promoted children. -/
namespace DynamicLexBFS.OrdinaryBFSQuietOrder
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSInsertionWindow OrdinaryBFSAfterHeadRows
open OrdinaryBFSSecondBeforeHead OrdinaryBFSSecondComplete OrdinaryBFSSecondOrder OrdinaryBFSPostTailRows
open OrdinaryBFSInitialParent OrdinaryBFSSecondFrontier OrdinaryBFSSecondWindow OrdinaryBFSAfterTailCut
open OrdinaryBFSFastAlignment OrdinaryBFSFirstLayerTree OrdinaryBFSNextScanMetric Completion
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem segment_pairwise (r : α) (row : α → List α) (owners : List α) (first n : Nat)
    (R : α → α → Prop)
    (within : ∀ i, first ≤ i → i < first+n → (row (Relabel.position owners r i)).Pairwise R)
    (across : ∀ i j, first ≤ i → i < j → j < first+n →
      ∀ a ∈ row (Relabel.position owners r i), ∀ b ∈ row (Relabel.position owners r j), R a b) :
    (segment r row owners first n).Pairwise R := by
  induction n with
  | zero => simp [segment]
  | succ n ih =>
    rw [segment,List.pairwise_append]
    refine ⟨ih (fun i lo hi => within i lo (by omega)) (fun i j lo order hi => across i j lo order (by omega)),
      within (first+n) (by omega) (by omega),?_⟩
    intro a occurrence b last
    obtain ⟨i,lo,hi,mem⟩ := (in_segment r row owners first n a).mp occurrence
    exact across i (first+n) lo hi (by omega) a mem b last

theorem seen_as_segment (r : α) (old : State α) (x y : α) (owners : List α) (first n : Nat) :
    seenRows r old x y owners first n = segment r (afterRows old x y) owners first n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [seenRows,segment,ih]

theorem old_owner_rank (E : α → α → Bool) (r : α) (old : State α) (x y : α) (target : Nat)
    (w : Window) (done : List α) (f t : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t) (a b : α)
    (aOld : a ∈ old.order) (bOld : b ∈ old.order)
    (aNow : a ∈ done) (bNow : b ∈ done) (aOther : a ≠ y) (bOther : b ≠ y)
    (before : done.idxOf a < done.idxOf b) :
    old.order.idxOf a < old.order.idxOf b := by
  apply Nat.lt_of_not_ge
  intro reversed
  rcases Nat.lt_or_eq_of_le reversed with earlier | same
  · have wrong := seed.order b a bNow aNow bOther aOther earlier
    omega
  · have equal : b = a := by
      simpa only [at_index old.order r a aOld,at_index old.order r b bOld]
        using congrArg (Relabel.position old.order r) same
    rw [equal] at before
    omega

theorem front_owner_before_head_child (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α) (f t : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t) (a q : α)
    (aNow : a ∈ done) (aOld : a ∈ old.order) (aBefore : done.idxOf a < done.idxOf y)
    (child : q ∈ headChildren old x y f) (qOld : q ∈ old.order)
    (qLevel : old.level q = target+1) :
    ∃ p, q ∈ old.children p ∧ old.order.idxOf a < old.order.idxOf p := by
  have atHead := (head_bounds E r old h x y target w done f t seed).2.2
  have aOther : a ≠ y := by intro eq; rw [eq] at aBefore; omega
  have qRoot : q ≠ r := by intro eq; rw [eq,h.view.root_level] at qLevel; omega
  obtain ⟨p,pOld,_,stored,levels⟩ := h.view.parents q qOld qRoot
  have pLevel : old.level p = target := by omega
  have oldChild : q ∈ old.children p := by
    rw [h.childLists]
    exact List.mem_filter.mpr ⟨qOld,decide_eq_true stored⟩
  refine ⟨p,oldChild,?_⟩
  by_cases own : p = y
  · subst p
    exact seed.ties.before a aNow aBefore pOld pLevel
  · have yTail := owner_not_tail E r old h x y y target seed.begins atHead
    have pendingChild : q ∈ pending f y := by
      apply (List.mem_append.mp child).resolve_left
      intro retained
      have belongs := (child_depth E r old h y q ((later_mem E r old h x y y q yTail).mp retained).1).2.1
      exact own (Option.some.inj (stored.symm.trans belongs))
    have qOther : q ≠ y := by
      intro eq
      have metric := seed.initial.rowDepth y atHead q child
      have equal := distance_determined _ r y (target+1) target (eq ▸ metric) atHead
      omega
    have pRoot : p ≠ r := by
      intro eq
      rw [eq,h.view.root_level] at pLevel
      have positive := (active_bounds old x y target seed.begins).2.1
      omega
    have oldParent : VirtualTree.parent r f.tree q = some p := by
      simpa [VirtualTree.fields,AuxFields.put,oldFields,qOther,stored] using
        congrArg (fun fields : AuxFields.State α => fields.parent q) seed.cut.fields
    have oldLevel : f.tree.level q = some (target+1) := by
      simpa [VirtualTree.fields,AuxFields.put,oldFields,guardState,qOther,qOld,qLevel] using
        congrArg (fun fields : AuxFields.State α => fields.level q) seed.cut.fields
    have before := ((seed.ties.offers q p qOther oldLevel
      ((VirtualTree.raw_nonroot r f.tree q p pRoot).mp oldParent) own).mp pendingChild).2
    have pNow := original_covered E r old h x y p target w done f t seed pOld (Nat.le_of_eq pLevel)
    exact old_owner_rank E r old x y target w done f t seed a p aOld pOld aNow pNow aOther own (by omega)

theorem quiet_order (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α) (f t : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t) :
    (secondLayer r old x y w done f).Pairwise (fun q p =>
      q ∉ headChildren old x y f → p ∈ old.order → old.level p = target+1 →
      old.order.idxOf q < old.order.idxOf p) := by
  let scans := headChildren old x y f
  let front := segment r (afterRows old x y) done w.last (done.idxOf y-w.last)
  let back := segment r (keptRows old x y f) done (done.idxOf y+1) (done.length-(done.idxOf y+1))
  let owner := Relabel.position done r
  obtain ⟨low,high,_⟩ := head_bounds E r old h x y target w done f t seed
  have ownRank (j : Nat) (inside : j < done.length) : done.idxOf (owner j) = j :=
    ActualDistances.position_index done r seed.cut.ready.written.unique j inside
  have quiet (j : Nat) (lo : w.last ≤ j) (hi : j < done.length) (away : j ≠ done.idxOf y) :
      owner j ∈ done ∧ owner j ∈ old.order ∧ owner j ≠ y ∧
      (afterRows old x y (owner j)).Sublist (old.children (owner j)) := by
    have other : owner j ≠ y := fun eq => away ((ownRank j hi).symm.trans (congrArg (done.idxOf) eq))
    have metric := at_rank E r old h x y target w done f t seed j lo hi
    have before := ((first_distances E r old h x y target seed.begins (owner j) target (Nat.le_refl _)).mp
      metric).resolve_left (fun head => other head.1)
    refine ⟨Relabel.position_mem done r j hi,before.2.1,other,?_⟩
    rw [later_row E r old h x y _ (owner_not_tail E r old h x y (owner j) target seed.begins metric)]
    exact List.filter_sublist
  have childOrder (p : α) : (old.children p).Pairwise (fun a b => old.order.idxOf a < old.order.idxOf b) := by
    rw [h.childLists]
    exact (old_ranks_ordered E r old h).sublist List.filter_sublist
  have between (i j : Nat) (lo : w.last ≤ i) (prior : i < j) (hi : j < done.length)
      (iOther : i ≠ done.idxOf y) (jOther : j ≠ done.idxOf y)
      (a b : α) (rowA : a ∈ old.children (owner i)) (rowB : b ∈ old.children (owner j)) :
      old.order.idxOf a < old.order.idxOf b := by
    obtain ⟨iNow,iOld,iAway,_⟩ := quiet i lo (by omega) iOther
    obtain ⟨jNow,jOld,jAway,_⟩ := quiet j (by omega) hi jOther
    have order : done.idxOf (owner i) < done.idxOf (owner j) := by rw [ownRank i (by omega),ownRank j hi]; exact prior
    exact child_rank_lt E r old h (owner i) (owner j) a b rowA rowB
      (old_owner_rank E r old x y target w done f t seed _ _ iOld jOld iNow jNow iAway jAway order)
  have frontOrder : front.Pairwise (fun a b => old.order.idxOf a < old.order.idxOf b) := by
    apply segment_pairwise
    · intro i lo hi
      obtain ⟨_,_,_,row⟩ := quiet i lo (by omega) (by omega)
      exact (childOrder (owner i)).sublist row
    · intro i j lo before hi a am b bm
      obtain ⟨_,_,_,rowA⟩ := quiet i lo (by omega) (by omega)
      obtain ⟨_,_,_,rowB⟩ := quiet j (by omega) (by omega) (by omega)
      exact between i j lo before (by omega) (by omega) (by omega) a b (rowA.subset am) (rowB.subset bm)
  have backRow (j : Nat) (lo : done.idxOf y+1 ≤ j) (hi : j < done.length) :
      (keptRows old x y f (owner j)).Sublist (old.children (owner j)) :=
    List.filter_sublist.trans (quiet j (by omega) hi (by omega)).2.2.2
  have backOrder : back.Pairwise (fun a b => old.order.idxOf a < old.order.idxOf b) := by
    apply segment_pairwise
    · intro i lo hi
      exact (childOrder (owner i)).sublist (backRow i lo (by omega))
    · intro i j lo before hi a am b bm
      exact between i j (by omega) before (by omega) (by omega) (by omega) a b
        ((backRow i lo (by omega)).subset am) ((backRow j (by omega) (by omega)).subset bm)
  change ((seenRows r old x y done w.last (done.idxOf y-w.last) ++ scans) ++ back).Pairwise _
  rw [seen_as_segment,List.append_assoc]
  change (front ++ (scans ++ back)).Pairwise _
  rw [List.pairwise_append,List.pairwise_append]
  refine ⟨frontOrder.imp (fun order _ _ _ => order),
    ⟨?_,backOrder.imp (fun order _ _ _ => order),?_⟩,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj prior away _ _
    exact False.elim (away (List.getElem_mem hi))
  · intro a am _ _ away
    exact False.elim (away am)
  · intro a am b bm _ known depth
    obtain ⟨i,li,hi,mem⟩ := (in_segment r _ done w.last (done.idxOf y-w.last) a).mp am
    obtain ⟨iNow,iOld,_,rowA⟩ := quiet i li (by omega) (by omega)
    rcases List.mem_append.mp bm with moved | kept
    · obtain ⟨p,owned,earlier⟩ := front_owner_before_head_child E r old h x y target w done f t seed
        (owner i) b iNow iOld (by rw [ownRank i (by omega)]; omega) moved known depth
      exact child_rank_lt E r old h (owner i) p a b (rowA.subset mem) owned earlier
    · obtain ⟨j,lj,hj,rowB⟩ := (in_segment r _ done (done.idxOf y+1) (done.length-(done.idxOf y+1)) b).mp kept
      exact between i j li (by omega) (by omega) (by omega) (by omega) a b (rowA.subset mem)
        ((backRow j lj (by omega)).subset rowB)

end DynamicLexBFS.OrdinaryBFSQuietOrder
