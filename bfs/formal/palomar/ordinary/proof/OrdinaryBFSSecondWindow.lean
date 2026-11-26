module
public import OrdinaryBFSHeadQueueExit

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. The second sweep uses the old lower endpoint and the new
endpoint written by the first sweep. Its indexed reads select exactly
the vertices at the first affected distance in the edited graph. -/
namespace DynamicLexBFS.OrdinaryBFSSecondWindow
open OrdinaryBFSState OrdinaryBFSInitialParent OrdinaryBFSInsertionWindow
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSRemainingLayer
open OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerExit
variable {α : Type} [DecidableEq α]

theorem lower_prefix (old : State α) (r x y : α) (target : Nat) (w : Window)
    (done : List α) (s : OrdinaryBFSParentBody.State α)
    (cut : AtCut r old x y target w w.last done s) :
    done.take w.last = old.order.take w.last := by
  have bound := cut.cursor
  rw [cut.ready.written.next] at bound
  apply List.ext_getElem?
  intro j
  by_cases early : j < w.last
  · have read := cut.ready.written.readDone j (by omega)
    have kept := cut.inverse (j+1) (by omega)
    rw [kept] at read
    simpa [fromState,List.getElem?_take,early] using read.symm
  · simp [List.getElem?_take,early]

theorem below_second_window (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) (v : α) :
    v ∈ old.order.take w.last ↔ ∃ d < target, AtDistance (Dynamic.update true E x y) r v d := by
  obtain ⟨_,targetEq,headDepth⟩ := active_bounds old x y target begins
  have endpoint := last_read old r x target w read
  constructor
  · intro early
    have seen := (List.take_sublist w.last old.order).subset early
    have depth := prefix_depth E r old h (target-1) w.last endpoint v early
    have away : v ≠ y := by
      intro eq
      subst v
      have below := headDepth seen
      omega
    exact ⟨old.level v,by omega,
      (first_distances E r old h x y target begins v (old.level v) (by omega)).mpr
        (Or.inr ⟨away,seen,rfl⟩)⟩
  · rintro ⟨d,early,distance⟩
    obtain ⟨_,seen,depth⟩ := ((first_distances E r old h x y target begins v d (by omega)).mp
      distance).resolve_left (by omega)
    have bound := List.idxOf_lt_length_of_mem seen
    have rank := (level_end E r old h (target-1) w.last endpoint).2.2.2 _ bound
    rw [at_index old.order r v seen] at rank
    have before := rank.mp (by omega)
    exact List.mem_take_iff_getElem.mpr ⟨_,by omega,List.getElem_idxOf _⟩

omit [DecidableEq α] in
theorem distance_determined (E : α → α → Bool) (r v : α) (i j : Nat)
    (hi : AtDistance E r v i) (hj : AtDistance E r v j) : i = j :=
  Nat.le_antisymm (hi.2 _ hj.1) (hj.2 _ hi.1)

theorem second_window (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α) (s : OrdinaryBFSParentBody.State α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) (cut : AtCut r old x y target w w.last done s) :
    w.last < done.length ∧
    (∀ v, v ∈ done.drop w.last ↔ AtDistance (Dynamic.update true E x y) r v target) ∧
    (∀ j, w.last ≤ j → j < done.length →
      ∃ v, s.numbering.read (j+1) = some v ∧ s.numbering.index v = some (j+1) ∧
        AtDistance (Dynamic.update true E x y) r v target) := by
  let G := Dynamic.update true E x y
  have shape := List.take_append_drop w.last done
  have lower := lower_prefix old r x y target w done s cut
  have before (v : α) : v ∈ done.take w.last ↔ ∃ d < target, AtDistance G r v d := by
    rw [lower]
    exact below_second_window E r old h x y target w begins read v
  have both : (done.take w.last ++ done.drop w.last).Nodup := shape.symm ▸ cut.ready.written.unique
  have exactDepth (v : α) : v ∈ done.drop w.last ↔ AtDistance G r v target := by
    constructor
    · intro member
      have all : v ∈ done := shape ▸ List.mem_append_right _ member
      obtain ⟨d,le,distance⟩ := ((layer_semantics E r old h x y target w done s begins read cut).1 v).mp all
      have notEarly : ¬ d < target := by
        intro early
        exact (List.nodup_append.mp both).2.2 v ((before v).mpr ⟨d,early,distance⟩) v member rfl
      have eq : d = target := by omega
      exact eq ▸ distance
    · intro distance
      have all := ((layer_semantics E r old h x y target w done s begins read cut).1 v).mpr
        ⟨target,Nat.le_refl _,distance⟩
      rw [←shape] at all
      refine (List.mem_append.mp all).resolve_left ?_
      intro member
      obtain ⟨d,earlier,other⟩ := (before v).mp member
      have eq := distance_determined G r v d target other distance
      omega
  have head := (exactDepth y).mpr ((first_distances E r old h x y target begins y target (Nat.le_refl _)).mpr
    (Or.inl ⟨rfl,rfl⟩))
  have live : w.last < done.length := by
    have nonempty : 0 < (done.drop w.last).length := List.length_pos_of_mem head
    rw [List.length_drop] at nonempty
    omega
  refine ⟨live,exactDepth,?_⟩
  intro j low high
  have point := List.getElem?_eq_getElem high (l := done)
  have offset : j - w.last < (done.drop w.last).length := by simp [List.length_drop]; omega
  have placed : (done.drop w.last)[j-w.last] = done[j] := by
    rw [List.getElem_drop]
    congr 1
    omega
  exact ⟨done[j],(cut.ready.written.readDone j high).trans point,
    cut.ready.written.indexDone _ _ point,
    (exactDepth _).mp (placed ▸ List.getElem_mem offset)⟩

def rotateState (s : OrdinaryBFSParentBody.State α) : OrdinaryBFSParentBody.State α :=
  { s with queues := rotate s.queues }

omit [DecidableEq α] in
theorem rotate_ready (r : α) (base : Numbering α) (done : List α)
    (s : OrdinaryBFSParentBody.State α) (ready : OrdinaryBFSParentBody.Ready r base done s) :
    OrdinaryBFSParentBody.Ready r base done (rotateState s) :=
  ⟨ready.tree,ready.written,ready.rootWritten,ready.ranks,ready.donePresent,ready.monitored,
    rotate_marked s.queues ready.marked⟩

end DynamicLexBFS.OrdinaryBFSSecondWindow
