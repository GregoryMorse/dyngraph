module
public import OrdinaryBFSFirstDispatch

@[expose] public section

set_option autoImplicit false

/-! BFS:21–24. Before the first changed parent, the produced prefix is
exactly the old levels through the parent layer and the old children of
earlier parents in that layer. Each untouched dispatch advances this cut
through the next old child block. -/
namespace DynamicLexBFS.OrdinaryBFSPreTail
open OrdinaryBFSState OrdinaryBFSNumberingSweep OrdinaryBFSInsertionWindow OrdinaryBFSParentBody
open OrdinaryBFSParentLoop OrdinaryBFSInitialParent OrdinaryBFSFastAlignment OrdinaryBFSLiveParent
open OrdinaryBFSLiveChildChain OrdinaryBFSInsertionQueues
variable {α : Type} [DecidableEq α]

def CoveredAt (old : OrdinaryBFSState.State α) (lvl cut : Nat) (done : List α) : Prop :=
  ∀ v, v ∈ done ↔ v ∈ old.order ∧
    (old.level v ≤ lvl ∨ ∃ p, old.parent v = some p ∧ old.level v = lvl+1 ∧ old.order.idxOf p < cut)

theorem first_cut (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) : CoveredAt old (old.level x) (w.first-1) (old.order.take w.last) := by
  obtain ⟨u,other,level,_,_,_,_,_,span⟩ := active_window E r old h x y target begins
  have same : u = w := Option.some.inj (other.symm.trans read)
  subst u
  have boundary : old.ends (old.level x) = some w.last := by simpa [level] using last_read old r x target w read
  intro v
  constructor
  · intro mem
    exact ⟨(List.take_sublist w.last old.order).subset mem,
      Or.inl (prefix_depth E r old h _ w.last boundary v mem)⟩
  · rintro ⟨mem,low | ⟨p,parent,depth,earlier⟩⟩
    · have inside := List.idxOf_lt_length_of_mem mem
      have bound := (level_end E r old h _ w.last boundary).2.2.2 _ inside
      rw [at_index old.order r v mem] at bound
      exact List.mem_take_iff_getElem.mpr ⟨_,by have b := bound.mp low; omega,List.getElem_idxOf _⟩
    · have vRoot : v ≠ r := by intro eq; rw [eq,h.view.root_level] at depth; omega
      obtain ⟨q,qMem,_,qParent,levels⟩ := h.view.parents v mem vRoot
      have eq : q = p := Option.some.inj (qParent.symm.trans parent)
      subst q
      have dp : old.level p = old.level x := by omega
      have atP := (span _ (List.idxOf_lt_length_of_mem qMem))
      rw [at_index old.order r p qMem] at atP
      have started := (atP.mpr dp).1
      omega

theorem cut_step (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α) (h : Valid E r old)
    (lvl : Nat) (owner : α) (done : List α) (ownerMem : owner ∈ old.order) (ownerDepth : old.level owner = lvl)
    (cut : CoveredAt old lvl (old.order.idxOf owner) done) :
    (∀ v ∈ old.children owner, v ∉ done) ∧
      CoveredAt old lvl (old.order.idxOf owner+1) (done ++ old.children owner) := by
  have outside (v : α) (child : v ∈ old.children owner) : v ∉ done := by
    intro early
    obtain ⟨_,parent,depth⟩ := child_depth E r old h owner v child
    rcases ((cut v).mp early).2 with low | ⟨p,chosen,_,earlier⟩
    · omega
    · have same : p = owner := Option.some.inj (chosen.symm.trans parent)
      rw [same] at earlier
      omega
  refine ⟨outside,?_⟩
  intro v
  rw [List.mem_append]
  constructor
  · rintro (known | child)
    · obtain ⟨mem,lo | ⟨p,chosen,depth,earlier⟩⟩ := (cut v).mp known
      · exact ⟨mem,Or.inl lo⟩
      · exact ⟨mem,Or.inr ⟨p,chosen,depth,by omega⟩⟩
    · obtain ⟨mem,chosen,depth⟩ := child_depth E r old h owner v child
      exact ⟨mem,Or.inr ⟨owner,chosen,by omega,by omega⟩⟩
  · rintro ⟨mem,lo | ⟨p,chosen,depth,earlier⟩⟩
    · exact Or.inl ((cut v).mpr ⟨mem,Or.inl lo⟩)
    · by_cases before : old.order.idxOf p < old.order.idxOf owner
      · exact Or.inl ((cut v).mpr ⟨mem,Or.inr ⟨p,chosen,depth,before⟩⟩)
      · have vRoot : v ≠ r := by intro eq; rw [eq,h.view.root_level] at depth; omega
        have pMem := (earlier_parent E r old h v p mem vRoot chosen).1
        have eq : old.order.idxOf p = old.order.idxOf owner := by omega
        have same : p = owner := by
          simpa only [at_index old.order r p pMem,at_index old.order r owner ownerMem] using
            congrArg (Relabel.position old.order r) eq
        subst p
        right
        rw [h.childLists owner]
        exact List.mem_filter.mpr ⟨mem,decide_eq_true chosen⟩

theorem skip_unchanged_parent (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : OrdinaryBFSState.State α) (valid : Valid E r old) (baseNext : Nat)
    (s : OrdinaryBFSParentBody.State α) (owner : α) (lvl count : Nat) (done : List α)
    (h : Ready r (fromState old baseNext) done s)
    (ownerMem : owner ∈ old.order) (ownerDepth : old.level owner = lvl)
    (cut : CoveredAt old lvl (old.order.idxOf owner) done)
    (numbers : s.numbering.index = old.index) (empty : s.queues.here owner = none)
    (real : ChildRow r s.tree owner (old.children owner)) (size : count = (old.children owner).length) :
    let after := {s with numbering := advance s.numbering count}
    runLiveParent succ r owner (lvl+1) s count = some ⟨⟨after,0,0,0⟩,guardReads s owner count⟩ ∧
      Ready r (fromState old baseNext) (done ++ old.children owner) after ∧
      CoveredAt old lvl (old.order.idxOf owner+1) (done ++ old.children owner) := by
  have step := cut_step E r old valid lvl owner done ownerMem ownerDepth cut
  have proof (row : List α) (rowEq : old.children owner = row) : fast s owner row ∧ Aligned s.numbering row := by
    cases row with
    | nil => exact ⟨⟨empty,True.intro⟩,by intro j v found; simp at found⟩
    | cons first rest =>
      have firstMem := (child_depth E r old valid owner first (by simp [rowEq])).1
      let k := old.order.idxOf first
      have within : k ≤ old.order.length := Nat.le_of_lt (List.idxOf_lt_length_of_mem firstMem)
      have cutIff (v : α) (mem : v ∈ old.order) : v ∈ done ↔ old.order.idxOf v < k := by
        rw [cut v]
        simpa only [mem,true_and,k,ownerDepth] using (before_first_child E r old valid owner first v rest rowEq mem).symm
      have includes : old.order.take k ⊆ done := fun v mem =>
        (cutIff v ((List.take_sublist k old.order).subset mem)).mpr (rank_of_take E r old valid k v mem)
      have back : done ⊆ old.order.take k := by
        intro v member
        have mem := ((cut v).mp member).1
        have pos := (cutIff v mem).mp member
        have inOld := List.idxOf_lt_length_of_mem mem
        exact List.mem_take_iff_getElem.mpr ⟨_,by omega,List.getElem_idxOf _⟩
      have len : (old.order.take k).length = k := by simp [List.length_take,Nat.min_eq_left within]
      have emitted : done.length = k := by
        have lower := h.written.unique.length_le_of_subset back
        have oldUnique : (old.order.take k).Nodup := valid.view.bfs.2.1.take
        have upper := oldUnique.length_le_of_subset includes
        omega
      have positioned : s.numbering.index first = some s.numbering.next := by
        rw [numbers,h.written.next,emitted]
        simp [valid.index first,firstMem,k]
      have rowRetained : retained old owner done = first::rest := by
        rw [retained,List.filter_eq_self.mpr (fun v mem => decide_eq_true (step.1 v mem)),rowEq]
      exact ⟨⟨empty,positioned⟩,retained_aligned E r old valid baseNext s.numbering done owner first rest
        h.written rowRetained positioned includes⟩
  obtain ⟨quick,alignment⟩ := proof (old.children owner) rfl
  have realQuick := (live_fast_iff r s owner _ count real size).mpr quick
  have combined : (done ++ old.children owner).Nodup := by
    refine List.nodup_append.mpr ⟨h.written.unique,?_,?_⟩
    · rw [valid.childLists]
      exact valid.view.bfs.2.1.filter _
    · intro v earlier w child eq
      subst w
      exact step.1 v child earlier
  have visited := emit_prefix (fromState old baseNext) s.numbering done (old.children owner) h.written combined
  rw [emit_aligned s.numbering _ alignment,←size] at visited
  refine ⟨by simp [runLiveParent,realQuick],⟨h.tree,visited,List.mem_append_left _ h.rootWritten,h.ranks,?_,h.monitored,h.marked⟩,step.2⟩
  intro v member
  rcases List.mem_append.mp member with old | child
  · exact h.donePresent v old
  · exact child_row_present r s.tree h.tree owner _ real v child

end DynamicLexBFS.OrdinaryBFSPreTail
