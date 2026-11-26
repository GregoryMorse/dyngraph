module
public import OrdinaryBFSDeletionLoopEntry

@[expose] public section

set_option autoImplicit false

/-! BFS:29. The pending reverse-log entries of the executed sweep are
exactly the old reached vertices absent from the new reachable prefix. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionTerminalFlags
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionPrescan OrdinaryBFSDeletionFlagPartition OrdinaryBFSDeletionScan
open OrdinaryBFSDeletionLoop OrdinaryBFSDeletionFirstWindow OrdinaryBFSDeletionControl
open OrdinaryBFSDeletionDispatch OrdinaryBFSNumberingSweep ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

theorem terminal_pending_exact (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (cut : old.parent y = some x) (scan : Scan α) (scanned : linkedScan old r tree sizes x y pred = some scan)
    (base : Numbering α) (final : Final α) (done : List α) (depth : Nat)
    (stopped : StoppedInvariant (Dynamic.update false E x y) r y old tree scan base final done depth) :
    (∀ v, final.body.unreachable v = true ↔ v ∈ old.order ∧ v ∉ done) ∧
    (∀ v, v ∈ scan.reverseLog.filter final.body.unreachable ↔ v ∈ old.order ∧ v ∉ done) := by
  have partition := (linked_scan_partition E r x y old valid tree linked sizes counts cut pred edges scan scanned).1
  obtain ⟨actual,computed,_,_,log,reachable⟩ := linked_scan_correct E r x y old valid tree linked sizes counts cut pred edges
  have same := Option.some.inj (scanned.symm.trans computed)
  subst actual
  have pending (v : α) : final.body.unreachable v = true ↔ v ∈ old.order ∧ v ∉ done := by
    rw [stopped.pending v,Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨flag,notExcluded⟩
      have inside := (partition v).2 (.inr flag)
      refine ⟨subtree_present E r x y v old valid cut inside,?_⟩
      intro mem
      have excluded := (stopped.excluded v).2 ⟨mem,inside⟩
      rw [notExcluded] at excluded
      cases excluded
    · rintro ⟨oldMem,absent⟩
      have inside : Below old.parent y v := by
        apply Classical.byContradiction
        intro outside
        exact absent ((stopped.reached v).2 (Metric.walk_reachable _ r (outside_shortest E r x y v old valid oldMem outside).1))
      refine ⟨?_,?_⟩
      · cases initial : scan.unreachable v with
        | true => rfl
        | false => exact (absent ((stopped.reached v).2 (reachable v inside initial))).elim
      · cases excluded : final.body.excluded v with
        | false => rfl
        | true => exact (absent ((stopped.excluded v).1 excluded).1).elim
  refine ⟨pending,?_⟩
  intro v
  rw [List.mem_filter,←log v,←pending v]
  refine ⟨And.right,?_⟩
  intro remaining
  have initially : scan.unreachable v = true := by
    rw [stopped.pending v,Bool.and_eq_true] at remaining
    exact remaining.1
  exact ⟨initially,remaining⟩

end DynamicLexBFS.OrdinaryBFSDeletionTerminalFlags
