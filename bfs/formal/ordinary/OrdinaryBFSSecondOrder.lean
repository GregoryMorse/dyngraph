module
public import OrdinaryBFSSecondFrontier

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. The first sweep preserves the relative order of
every pair other than the inserted head. An old head at the same
depth moves only earlier. These facts justify the cursor test in
the second sweep before reaching the head. -/
namespace DynamicLexBFS.OrdinaryBFSSecondOrder
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSInsertionWindow OrdinaryBFSInitialParent
open OrdinaryBFSRemainingLayer OrdinaryBFSPostTailRows OrdinaryBFSAfterTailCut OrdinaryBFSFastAlignment
variable {α : Type} [DecidableEq α]

theorem child_rank_lt (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (p q u v : α) (hu : u ∈ old.children p) (hv : v ∈ old.children q)
    (parents : old.order.idxOf p < old.order.idxOf q) :
    old.order.idxOf u < old.order.idxOf v := by
  obtain ⟨uMem,up,_⟩ := child_depth E r old h p u hu
  obtain ⟨vMem,vq,_⟩ := child_depth E r old h q v hv
  have uRoot : u ≠ r := by intro eq; rw [eq,h.view.root_parent] at up; cases up
  have vRoot : v ≠ r := by intro eq; rw [eq,h.view.root_parent] at vq; cases vq
  apply Nat.lt_of_not_ge
  intro reversed
  by_cases tied : old.order.idxOf u = old.order.idxOf v
  · have value := congrArg (Relabel.position old.order r) tied
    rw [at_index old.order r u uMem,at_index old.order r v vMem] at value
    rw [value,vq] at up
    have equal := Option.some.inj up
    rw [equal] at parents
    omega
  · have reversedParents := parent_order E r old h v u q p vMem uMem vRoot uRoot vq up (by omega)
    omega

theorem suffix_contains (r : α) (old : State α) (x y v : α) (fuel i : Nat) :
    v ∈ suffixRows r old x y fuel i →
    ∃ j, i ≤ j ∧ j < i+fuel ∧ v ∈ afterRows old x y (Relabel.position old.order r j) := by
  induction fuel generalizing i with
  | zero => simp [suffixRows]
  | succ fuel ih =>
    intro member
    rw [suffixRows] at member
    rcases List.mem_append.mp member with first | rest
    · exact ⟨i,Nat.le_refl _,by omega,first⟩
    · obtain ⟨j,lower,upper,row⟩ := ih (i+1) rest
      exact ⟨j,by omega,by omega,row⟩

theorem suffix_ordered (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (fuel i : Nat) (past : old.order.idxOf x < i) (within : i+fuel ≤ old.order.length) :
    (suffixRows r old x y fuel i).Pairwise (fun a b => old.order.idxOf a < old.order.idxOf b) := by
  let rank := fun v => old.order.idxOf v
  have position (j : Nat) (bound : j < old.order.length) :
      rank (Relabel.position old.order r j) = j :=
    ActualDistances.position_index old.order r h.view.bfs.2.1 j bound
  induction fuel generalizing i with
  | zero => simp [suffixRows]
  | succ fuel ih =>
    let owner := Relabel.position old.order r i
    have ownerRank : rank owner = i := position i (by omega)
    have different : owner ≠ x := by intro eq; rw [eq] at ownerRank; exact (Nat.ne_of_lt past) ownerRank
    rw [suffixRows,List.pairwise_append]
    refine ⟨?_,ih (i+1) (by omega) (by omega),?_⟩
    · change (afterRows old x y owner).Pairwise _
      rw [later_row E r old h x y owner different,h.childLists]
      exact ((old_ranks_ordered E r old h).sublist List.filter_sublist).sublist List.filter_sublist
    · intro a fromOwner b later
      obtain ⟨j,lower,upper,member⟩ := suffix_contains r old x y b fuel (i+1) later
      let p := Relabel.position old.order r j
      have pRank : rank p = j := position j (by omega)
      have pNotTail : p ≠ x := by intro eq; rw [eq] at pRank; change old.order.idxOf x = j at pRank; omega
      have earlier : rank owner < rank p := by rw [ownerRank,pRank]; omega
      exact child_rank_lt E r old h owner p a b ((later_mem E r old h x y owner a different).mp fromOwner).1
        ((later_mem E r old h x y p b pNotTail).mp member).1 earlier

theorem first_order (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done prior : List α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) (unique : done.Nodup)
    (kept : prior = old.order.take prior.length)
    (shape : done = (prior ++ old.children x) ++ y::suffixRows r old x y
      (w.last-(old.order.idxOf x+1)) (old.order.idxOf x+1)) :
    (∀ p q, p ∈ done → q ∈ done → p ≠ y → q ≠ y →
      old.order.idxOf p < old.order.idxOf q → done.idxOf p < done.idxOf q) ∧
    (∀ p ∈ prior ++ old.children x, y ∈ old.order → old.level y = target →
      old.order.idxOf p < old.order.idxOf y) := by
  obtain ⟨z,found,targetEq,_,_,finish,within,_,_⟩ := active_window E r old h x y target begins
  have same := Option.some.inj (found.symm.trans read)
  subst z
  let start := old.order.idxOf x+1
  let n := w.last-start
  let rest := suffixRows r old x y n start
  have inBounds : start+n ≤ old.order.length := by dsimp [start,n]; omega
  have priorRank (v : α) (member : v ∈ prior) : old.order.idxOf v < prior.length :=
    rank_of_take E r old h prior.length v (kept ▸ member)
  have outsidePrior (v : α) (seen : v ∈ old.order) (outside : v ∉ prior) : prior.length ≤ old.order.idxOf v := by
    have inside := List.idxOf_lt_length_of_mem seen
    exact Nat.le_of_not_gt (fun lt => outside (kept.symm ▸
      List.mem_take_iff_getElem.mpr ⟨_,by omega,List.getElem_idxOf _⟩))
  have split : done = prior ++ (old.children x ++ y::rest) := by simp [shape,rest,n,start,List.append_assoc]
  have disjoint : ∀ a ∈ prior, ∀ b ∈ old.children x ++ y::rest, a ≠ b :=
    (List.nodup_append.mp (split ▸ unique)).2.2
  have memberRest (b : α) (member : b ∈ rest) : ∃ p,
      old.order.idxOf x < old.order.idxOf p ∧ b ∈ old.children p := by
    obtain ⟨j,lower,upper,row⟩ := suffix_contains r old x y b n start member
    let owner := Relabel.position old.order r j
    have rank := ActualDistances.position_index old.order r h.view.bfs.2.1 j (by omega)
    have after : old.order.idxOf x < old.order.idxOf owner := by
      change old.order.idxOf owner = j at rank
      rw [rank]
      dsimp [start] at lower
      omega
    have notTail : owner ≠ x := fun eq => by rw [eq] at after; omega
    exact ⟨owner,after,((later_mem E r old h x y owner b notTail).mp row).1⟩
  have ordered : done.Pairwise (fun a b => a ≠ y → b ≠ y → old.order.idxOf a < old.order.idxOf b) := by
    rw [split,List.pairwise_append,List.pairwise_append,List.pairwise_cons]
    refine ⟨?_,⟨?_,⟨by intro b mem impossible; exact False.elim (impossible rfl),?_⟩,?_⟩,?_⟩
    · apply List.Pairwise.imp (fun lt _ _ => lt)
      rw [kept]
      exact (old_ranks_ordered E r old h).take
    · apply List.Pairwise.imp (fun lt _ _ => lt)
      rw [h.childLists]
      exact (old_ranks_ordered E r old h).sublist List.filter_sublist
    · exact (suffix_ordered E r old h x y n start (by dsimp [start]; omega) inBounds).imp (fun lt _ _ => lt)
    · intro a fromX b latter _ away
      have inRest := (List.mem_cons.mp latter).resolve_left away
      obtain ⟨p,after,fromP⟩ := memberRest b inRest
      exact child_rank_lt E r old h x p a b fromX fromP after
    · intro a earlier b latter _ away
      have seen : b ∈ old.order := by
        rcases List.mem_append.mp latter with fromX | afterX
        · exact (child_depth E r old h x b fromX).1
        · obtain ⟨p,_,child⟩ := memberRest b ((List.mem_cons.mp afterX).resolve_left away)
          exact (child_depth E r old h p b child).1
      have outside : b ∉ prior := fun equal => disjoint b equal b latter rfl
      exact Nat.lt_of_lt_of_le (priorRank a earlier) (outsidePrior b seen outside)
  constructor
  · intro p q pMem qMem pOther qOther oldOrder
    apply Nat.lt_of_not_ge
    intro reversed
    by_cases tied : done.idxOf p = done.idxOf q
    · have value := congrArg (Relabel.position done r) tied
      rw [at_index done r p pMem,at_index done r q qMem] at value
      rw [value] at oldOrder
      omega
    · have before := List.pairwise_iff_getElem.mp ordered (done.idxOf q) (done.idxOf p)
        (List.idxOf_lt_length_of_mem qMem) (List.idxOf_lt_length_of_mem pMem) (by omega)
      simp only [List.getElem_idxOf] at before
      have contradiction := before qOther pOther
      omega
  · intro p before yMem depth
    rcases List.mem_append.mp before with inPrior | fromTail
    · have outside : y ∉ prior := fun mem => disjoint y mem y (by simp) rfl
      exact Nat.lt_of_lt_of_le (priorRank p inPrior) (outsidePrior y yMem outside)
    · have away : y ≠ r := by intro eq; rw [eq,h.view.root_level] at depth; omega
      obtain ⟨q,_,_,previous,parentDepth⟩ := h.view.parents y yMem away
      obtain ⟨child,later⟩ := old_owner E r old h x y q target begins previous
      have rank : old.order.idxOf x < old.order.idxOf q := by
        rcases later with deeper | ⟨_,earlier⟩
        · omega
        · exact earlier
      exact child_rank_lt E r old h x q p y fromTail child rank

end DynamicLexBFS.OrdinaryBFSSecondOrder
