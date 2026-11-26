module
public import OrdinaryBFSDeletionTerminalFlags
public import OrdinaryBFSDeletionReverseLog

@[expose] public section

set_option autoImplicit false

/-! BFS:29. Cleanup removes a dead vertex's forward index and pops
one trailing slot of the inverse array. The popped value can be stale;
the surviving prefix stays fixed in both numbering directions. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionCleanupNumbers
open OrdinaryBFSState OrdinaryBFSNumberingSweep OrdinaryBFSFirstLayerTree
open OrdinaryBFSDeletionLoop OrdinaryBFSDeletionControl OrdinaryBFSDeletionScan
open OrdinaryBFSDeletionFirstLayer OrdinaryBFSDeletionTerminalFlags OrdinaryBFSDeletionReverseLog
open ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

def popNumber (s : Numbering α) (v : α) : Numbering α :=
  ⟨PositionStore.put s.index v none,fun i => if i = s.readSize then none else s.read i,
    s.next,s.indexSize-1,s.readSize-1⟩

structure TailNumbering (old : State α) (done dead : List α) (s : Numbering α) : Prop where
  next : s.next = done.length+1
  indexSize : s.indexSize = done.length+dead.length
  readSize : s.readSize = done.length+dead.length
  live : ∀ v ∈ done, s.index v = some (done.idxOf v+1)
  outside : ∀ v, v ∉ done → s.index v = if v ∈ dead then old.index v else none
  reads : ∀ j, j < done.length → s.read (j+1) = done[j]?
  dense : ∀ i, 0 < i → (s.read i ≠ none ↔ i ≤ s.readSize)

theorem pop_number (old : State α) (done dead : List α) (s : Numbering α) (v : α)
    (h : TailNumbering old done (v::dead) s) (absent : v ∉ done) (unique : (v::dead).Nodup) :
    TailNumbering old done dead (popNumber s v) := by
  have indexSize := h.indexSize
  have readSize := h.readSize
  simp only [List.length_cons] at indexSize readSize
  refine ⟨h.next,by change s.indexSize-1 = _; omega,by change s.readSize-1 = _; omega,?_,?_,?_,?_⟩
  · intro u seen
    have diff : u ≠ v := fun same => absent (same ▸ seen)
    simpa only [popNumber,PositionStore.put,ite_eq_right diff] using h.live u seen
  · intro u unseen
    by_cases same : u = v
    · subst u
      have missing := (List.nodup_cons.mp unique).1
      simp [popNumber,PositionStore.put,missing]
    · rw [show (popNumber s v).index u = s.index u by simp [popNumber,PositionStore.put,same],h.outside u unseen]
      simp [List.mem_cons,same]
  · intro j bound
    have retained : j+1 ≠ s.readSize := by omega
    simpa only [popNumber,ite_eq_right retained] using h.reads j bound
  · intro i positive
    change (if i = s.readSize then none else s.read i) ≠ none ↔ i ≤ s.readSize-1
    by_cases here : i = s.readSize
    · rw [ite_eq_left here]
      refine ⟨fun bad => (bad rfl).elim,?_⟩
      intro impossible
      omega
    · rw [ite_eq_right here,(h.dense i positive)]
      omega

theorem terminal_tail_numbering (E G : α → α → Bool) (r y : α) (old : State α) (valid : Valid E r old)
    (tree : VirtualTree.State α) (scan : Scan α) (initialNext : Nat) (final : Final α)
    (done dead : List α) (depth : Nat)
    (h : StoppedInvariant G r y old tree scan (fromState old initialNext) final done depth)
    (subset : ∀ v ∈ done, v ∈ old.order)
    (lost : ∀ v, v ∈ dead ↔ v ∈ old.order ∧ v ∉ done) (unique : dead.Nodup) :
    TailNumbering old done dead final.body.numbering := by
  let s := final.body.numbering
  have exactCount : done.length+dead.length = old.order.length := by
    have within (v : α) (mem : v ∈ done ++ dead) : v ∈ old.order := by
      rcases List.mem_append.mp mem with seen | gone
      · exact subset v seen
      · exact ((lost v).1 gone).1
    have covered (v : α) (mem : v ∈ old.order) : v ∈ done ++ dead := by
      by_cases live : v ∈ done
      · exact List.mem_append_left _ live
      · exact List.mem_append_right _ ((lost v).2 ⟨mem,live⟩)
    have disjoint : (done ++ dead).Nodup := List.nodup_append.mpr
      ⟨h.numbered.unique,unique,fun p live q gone eq => ((lost q).1 gone).2 (eq ▸ live)⟩
    have one := disjoint.length_le_of_subset within
    have two := valid.view.bfs.2.1.length_le_of_subset covered
    simp only [List.length_append] at one two
    omega
  have noNew : done.filter (fun v => decide ((fromState old initialNext).index v = none)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v mem absent
    have present := valid.index v
    rw [ite_eq_left (subset v mem)] at present
    have empty := of_decide_eq_true absent
    change old.index v = none at empty
    rw [present] at empty
    cases empty
  have readSize : s.readSize = old.order.length := by
    change final.body.numbering.readSize = _
    rw [h.numbered.readSize]
    change max old.order.length done.length = _
    exact Nat.max_eq_left (by omega)
  refine ⟨h.numbered.next,?_,readSize.trans exactCount.symm,?_,?_,h.numbered.readDone,?_⟩
  · rw [h.numbered.indexSize,noNew]
    exact exactCount.symm
  · intro v live
    apply h.numbered.indexDone
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem live),List.getElem_idxOf]
  · intro v unseen
    rw [h.numbered.indexRest v unseen]
    change old.index v = _
    by_cases remaining : v ∈ dead
    · simp [remaining]
    · have missing : v ∉ old.order := fun mem => remaining ((lost v).2 ⟨mem,unseen⟩)
      rw [ite_eq_right remaining,valid.index v,ite_eq_right missing]
  · intro i positive
    change s.read i ≠ none ↔ i ≤ s.readSize
    by_cases prior : i < s.next
    · have length : s.next = done.length+1 := h.numbered.next
      have below : i-1 < done.length := by omega
      have actual := h.numbered.readDone (i-1) below
      rw [show i-1+1=i by omega,List.getElem?_eq_getElem below] at actual
      rw [actual,readSize]
      exact ⟨fun _ => by omega,fun _ => by simp⟩
    · have after : final.body.numbering.next ≤ i := by
        change s.next ≤ i
        omega
      rw [h.numbered.readRest i after, (h.numbered.baseDense i positive),readSize]
      rfl

end DynamicLexBFS.OrdinaryBFSDeletionCleanupNumbers
