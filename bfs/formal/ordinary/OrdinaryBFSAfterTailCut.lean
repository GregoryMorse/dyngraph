module
public import OrdinaryBFSPostTailRows

@[expose] public section

set_option autoImplicit false

/-! BFS:22–24. After the tail the old coverage cut includes the head
even before its old owner is visited. Each later row omits the head.
The indexed fast guard is sound for the resulting retained block. -/
namespace DynamicLexBFS.OrdinaryBFSAfterTailCut
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerCut OrdinaryBFSInitialParent
open OrdinaryBFSPreTail OrdinaryBFSFastAlignment OrdinaryBFSNumberingSweep OrdinaryBFSPostTailRows
open OrdinaryBFSParentBody OrdinaryBFSParentLoop
variable {α : Type} [DecidableEq α]

def OldCut (old : OrdinaryBFSState.State α) (lvl cut : Nat) (v : α) : Prop :=
  v ∈ old.order ∧ (old.level v ≤ lvl ∨
    ∃ p, old.parent v = some p ∧ old.level v = lvl+1 ∧ old.order.idxOf p < cut)

def CoveredPlus (old : OrdinaryBFSState.State α) (x y : α) (cut : Nat) (done : List α) : Prop :=
  ∀ v, v ∈ done ↔ v = y ∨ OldCut old (old.level x) cut v

theorem start_cut (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α) (h : Valid E r old)
    (x y : α) (target : Nat) (done : List α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (before : CoveredAt old (old.level x) (old.order.idxOf x) done) :
    CoveredPlus old x y (old.order.idxOf x+1) (done ++ (old.children x ++ [y])) := by
  intro v
  have level := (active_bounds old x y target begins).2.1
  simpa only [OldCut,level,Nat.lt_succ_iff] using through_tail_membership E r old h x y v target begins done before

theorem later_mem (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α) (h : Valid E r old)
    (x y owner v : α) (different : owner ≠ x) :
    v ∈ afterRows old x y owner ↔ v ∈ old.children owner ∧ v ≠ y := by
  rw [later_row E r old h x y owner different]
  simp

theorem plus_step (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α) (h : Valid E r old)
    (x y owner : α) (done : List α) (different : owner ≠ x)
    (seen : owner ∈ old.order) (layer : old.level owner = old.level x)
    (before : CoveredPlus old x y (old.order.idxOf owner) done) :
    (∀ v ∈ afterRows old x y owner, v ∉ done) ∧
      CoveredPlus old x y (old.order.idxOf owner+1) (done ++ afterRows old x y owner) := by
  have row := fun v => later_mem E r old h x y owner v different
  refine ⟨?_,?_⟩
  · intro v child early
    obtain ⟨oldChild, away⟩ := (row v).mp child
    obtain ⟨_,parent,depth⟩ := child_depth E r old h owner v oldChild
    rcases (((before v).mp early).resolve_left away).2 with low | ⟨p,chosen,_,earlier⟩
    · omega
    · have same : p = owner := Option.some.inj (chosen.symm.trans parent)
      rw [same] at earlier
      omega
  · intro v
    rw [List.mem_append]
    constructor
    · rintro (placed | child)
      · rcases (before v).mp placed with head | ⟨mem,lo | ⟨p,chosen,depth,earlier⟩⟩
        · exact Or.inl head
        · exact Or.inr ⟨mem,Or.inl lo⟩
        · exact Or.inr ⟨mem,Or.inr ⟨p,chosen,depth,by omega⟩⟩
      · obtain ⟨mem,chosen,depth⟩ := child_depth E r old h owner v ((row v).mp child).1
        exact Or.inr ⟨mem,Or.inr ⟨owner,chosen,by omega,by omega⟩⟩
    · rintro (head | ⟨mem,lo | ⟨p,chosen,depth,earlier⟩⟩)
      · exact Or.inl ((before v).mpr (Or.inl head))
      · exact Or.inl ((before v).mpr (Or.inr ⟨mem,Or.inl lo⟩))
      · by_cases head : v = y
        · exact Or.inl ((before v).mpr (Or.inl head))
        by_cases prior : old.order.idxOf p < old.order.idxOf owner
        · exact Or.inl ((before v).mpr (Or.inr ⟨mem,Or.inr ⟨p,chosen,depth,prior⟩⟩))
        · have vRoot : v ≠ r := by intro eq; rw [eq,h.view.root_level] at depth; omega
          have pMem := (earlier_parent E r old h v p mem vRoot chosen).1
          have eq : old.order.idxOf p = old.order.idxOf owner := by omega
          have same : p = owner := by
            simpa only [at_index old.order r p pMem,at_index old.order r owner seen] using
              congrArg (Relabel.position old.order r) eq
          subst p
          apply Or.inr ((row v).mpr ⟨?_,head⟩)
          rw [h.childLists owner]
          exact List.mem_filter.mpr ⟨mem,decide_eq_true chosen⟩

theorem before_retained (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α) (h : Valid E r old)
    (x y owner first : α) (rest done : List α) (different : owner ≠ x)
    (layer : old.level owner = old.level x) (row : afterRows old x y owner = first::rest)
    (cover : CoveredPlus old x y (old.order.idxOf owner) done) :
    old.order.take (old.order.idxOf first) ⊆ done := by
  have firstRetained : first ∈ afterRows old x y owner := by simp [row]
  have firstChild := ((later_mem E r old h x y owner first different).mp firstRetained).1
  have firstMem := (child_depth E r old h owner first firstChild).1
  intro v taken
  by_cases head : v = y
  · exact (cover v).mpr (Or.inl head)
  have vMem := (List.take_sublist _ old.order).subset taken
  have bound := rank_of_take E r old h _ v taken
  cases full : old.children owner with
  | nil => simp [full] at firstChild
  | cons initial others =>
    by_cases before : old.order.idxOf v < old.order.idxOf initial
    · have classed := (before_first_child E r old h owner initial v others full vMem).mp before
      exact (cover v).mpr (Or.inr ⟨vMem, by simpa only [layer] using classed⟩)
    · have initialChild : initial ∈ old.children owner := by simp [full]
      have initialMem := (child_depth E r old h owner initial initialChild).1
      have member := OrdinaryBFSChildBlock.child_interval E r old h owner
        (old.order.idxOf initial) (old.order.idxOf v) (old.order.idxOf first)
        (by omega) (by omega) (List.idxOf_lt_length_of_mem firstMem)
        (by rwa [at_index old.order r initial initialMem]) (by rwa [at_index old.order r first firstMem])
      rw [at_index old.order r v vMem] at member
      have kept := (later_mem E r old h x y owner v different).mpr ⟨member,head⟩
      have ordered : (first::rest).Pairwise (fun u z => old.order.idxOf u < old.order.idxOf z) := by
        rw [←row,later_row E r old h x y owner different,h.childLists owner]
        exact ((old_ranks_ordered E r old h).sublist List.filter_sublist).sublist List.filter_sublist
      rw [row] at kept
      rcases List.mem_cons.mp kept with same | tail
      · simp [same] at bound
      · have after := (List.pairwise_cons.mp ordered).1 v tail
        omega

theorem later_aligned (E : α → α → Bool) (r : α) (old : OrdinaryBFSState.State α) (h : Valid E r old)
    (x y owner : α) (baseNext : Nat) (done : List α) (s : OrdinaryBFSParentBody.State α)
    (different : owner ≠ x) (seen : owner ∈ old.order) (layer : old.level owner = old.level x)
    (cover : CoveredPlus old x y (old.order.idxOf owner) done)
    (written : Prefix (fromState old baseNext) s.numbering done)
    (quick : fast s owner (afterRows old x y owner)) : Aligned s.numbering (afterRows old x y owner) := by
  cases row : afterRows old x y owner with
  | nil => intro j v found; simp at found
  | cons first rest =>
    have absent := (plus_step E r old h x y owner done different seen layer cover).1
    have head := (cover y).mpr (Or.inl rfl)
    have same : retained old owner done = afterRows old x y owner := by
      rw [retained,later_row E r old h x y owner different]
      apply List.filter_congr
      intro v child
      have noHead : v ∉ done ↔ v ≠ y := by
        constructor
        · intro missing eq; exact missing (eq.symm ▸ head)
        · intro away; exact absent v ((later_mem E r old h x y owner v different).mpr ⟨child,away⟩)
      simp [noHead]
    rw [row] at quick
    exact retained_aligned E r old h baseNext s.numbering done owner first rest written (same.trans row) quick.2
      (before_retained E r old h x y owner first rest done different layer row cover)

end DynamicLexBFS.OrdinaryBFSAfterTailCut
