module
public import OrdinaryBFSRepairLinkStorage
public import OrdinaryBFSDeletionLoop

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Derive the repair-window conditions
from the actual linked prescan and certified sweep state. Boundary
updates retain the tree, so the result carries through the entire loop. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionSweepLinkStorage
open OrdinaryBFSRepairLinkStorage OrdinaryBFSVirtualTreeStorage
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSNumberingSweep
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionScan OrdinaryBFSDeletionDispatch
open OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionFlagPartition OrdinaryBFSDeletionLayerCoverage
open OrdinaryBFSDeletionWindowSemantics OrdinaryBFSDeletionFirstWindow OrdinaryBFSDeletionRepairWindow OrdinaryBFSDeletionFirstLayer
open OrdinaryBFSDeletionControl OrdinaryBFSDeletionLoop ArxivBFSBridge
variable {α : Type} [DecidableEq α]

def actionTree : Action α → VirtualTree.State α
  | .done final => final.body.tree
  | .again next => next.body.tree

omit [DecidableEq α] in
theorem finish_tree (s : Sweep α) (out : Result α) (action : Action α)
    (ran : finish s out = some action) : actionTree action = out.body.tree := by
  cases recorded : recordEnd s.ends (s.depth-1) s.window.last with
  | none => simp [finish,recorded] at ran
  | some ends =>
    by_cases stop : out.body.numbering.readSize < out.body.numbering.next ∨
        out.body.numbering.next = s.window.last+1
    · simp [finish,recorded,stop] at ran
      rw [←ran]
      rfl
    · simp [finish,recorded,stop] at ran
      rw [←ran]
      rfl

theorem step_supported (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (cut : old.parent y = some x) (scan : Scan α) (scanned : linkedScan old r tree sizes x y pred = some scan)
    (base : Numbering α) (s : Sweep α) (done : List α) (depth : Nat)
    (h : SweepInvariant (Dynamic.update false E x y) r y old tree scan base s done depth)
    (before : TreeSupport r s.body.tree) (action : Action α) (ran : step r scan s = some action) :
    TreeSupport r (actionTree action) := by
  let i := s.window.first
  let fuel := s.window.last+1-i
  have room : i+fuel ≤ s.body.numbering.next := by
    have cursor := h.cursor
    have ordered := h.nonempty
    dsimp [i,fuel]
    omega
  have scope := (linked_scan_partition E r x y old valid tree linked sizes counts cut pred edges scan scanned).1
  obtain ⟨actual,computed,listed,_,_,_⟩ := linked_scan_correct E r x y old valid tree linked sizes counts cut pred edges
  have same := Option.some.inj (scanned.symm.trans computed)
  subst actual
  have targets (p v : α) (mem : v ∈ scan.candidates p) : Below old.parent y v := ((listed p v).1 mem).1
  have offered (p v : α) (mem : v ∈ scan.candidates p) : v ≠ r ∧ p ≠ v ∧ s.body.tree.present v = true := by
    obtain ⟨inside,_,separate,_⟩ := (listed p v).1 mem
    have notY : y ≠ r := by
      intro eq
      rw [eq,valid.view.root_parent] at cut
      cases cut
    refine ⟨fun root => root_outside E r y old valid notY (root ▸ inside),separate,?_⟩
    rw [h.domain]
    exact (linked_presence r old tree linked v).2 (subtree_present E r x y v old valid cut inside)
  have owners (j : Nat) (lo : i ≤ j) (hi : j < i+fuel) :
      ∃ p, s.body.numbering.read j = some p ∧ s.body.tree.present p = true := by
    have positive : 0 < i := h.positive
    have cursor := h.numbered.next
    have bound : j-1 < done.length := by omega
    have record := h.numbered.readDone (j-1) bound
    rw [show j-1+1 = j by omega,List.getElem?_eq_getElem bound] at record
    obtain ⟨k,_,metric⟩ := (h.metric.covered done[j-1]).1 (List.getElem_mem bound)
    refine ⟨done[j-1],record,?_⟩
    rw [h.domain]
    exact (linked_presence r old tree linked _).2 (old_member_from_walk E r x y _ old valid k metric.1)
  cases executed : runWindow r s.depth scan fuel i s.body with
  | none => simp [step,i,fuel,executed] at ran
  | some out =>
    have completed : finish s out = some action := by simpa [step,i,fuel,executed] using ran
    rw [finish_tree s out action completed]
    exact window_supported r s.depth scan (Below old.parent y) scope targets fuel i s.body
      h.ready h.pending offered owners room before out executed

theorem run_repair_supported (E : α → α → Bool) (r x y : α) (old : State α) (valid : Valid E r old)
    (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (cut : old.parent y = some x) (scan : Scan α) (scanned : linkedScan old r tree sizes x y pred = some scan)
    (base : Numbering α) (baseSize : base.readSize = old.order.length) (fuel : Nat)
    (s : Sweep α) (done : List α) (depth : Nat)
    (h : SweepInvariant (Dynamic.update false E x y) r y old tree scan base s done depth)
    (before : TreeSupport r s.body.tree) (final : Final α) (executed : runRepair r scan fuel s = some final) :
    TreeSupport r final.body.tree := by
  induction fuel generalizing s done depth with
  | zero => simp [runRepair] at executed
  | succ fuel ih =>
    rcases sweep_step E r x y old valid tree linked sizes counts pred edges cut scan scanned base baseSize s done depth h with
      ⟨out,_,stop,_⟩ | ⟨next,more,continues,_,checked⟩
    · have same : out = final := by simpa [runRepair,stop] using executed
      rw [←same]
      exact step_supported E r x y old valid tree linked sizes counts pred edges cut scan scanned
        base s done depth h before (.done out) stop
    · have after : TreeSupport r next.body.tree :=
        step_supported E r x y old valid tree linked sizes counts pred edges cut scan scanned
          base s done depth h before (.again next) continues
      exact ih next more (depth+1) checked after (by simpa [runRepair,continues] using executed)

end DynamicLexBFS.OrdinaryBFSDeletionSweepLinkStorage
