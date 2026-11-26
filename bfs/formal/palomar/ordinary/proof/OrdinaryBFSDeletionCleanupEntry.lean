module
public import OrdinaryBFSDeletionCleanupRun

@[expose] public section

set_option autoImplicit false

/-! BFS:29. The actual terminal repair supplies the entire cleanup
invariant, including the dead leaf ordering and exact initial tail size. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionCleanupEntry
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionScan OrdinaryBFSDeletionLoop OrdinaryBFSDeletionControl
open OrdinaryBFSDeletionCleanupNumbers OrdinaryBFSDeletionCleanupRun OrdinaryBFSDeletionTerminalFlags
open OrdinaryBFSDeletionReverseLog OrdinaryBFSNumberingSweep OrdinaryBFSInitialParent OrdinaryBFSDeletionTraversal
open OrdinaryBFSParentLoop ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

theorem terminal_cleanup_conditions (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (cut : old.parent y = some x) (scan : Scan α) (scanned : linkedScan old r tree sizes x y pred = some scan)
    (next : Nat) (final : Final α) (done : List α) (depth : Nat)
    (stopped : StoppedInvariant (Dynamic.update false E x y) r y old tree scan (fromState old next) final done depth) :
    Residue r old done (scan.reverseLog.filter final.body.unreachable) final.body ∧
      r ∈ done ∧ (∀ v ∈ done, final.body.unreachable v = false) ∧
      scan.reverseLog.Nodup ∧ scan.reverseLog.Pairwise (fun u v => old.level v ≤ old.level u) := by
  let G := Dynamic.update false E x y
  let dead := scan.reverseLog.filter final.body.unreachable
  obtain ⟨marked,removed⟩ := terminal_pending_exact E r x y old valid tree linked sizes counts pred edges
    cut scan scanned (fromState old next) final done depth stopped
  obtain ⟨unique,ordered⟩ := linked_reverse_log E r x y old valid tree linked sizes counts pred cut scan scanned
  have subset (v : α) (mem : v ∈ done) : v ∈ old.order :=
    (valid.view.bfs.2.2.1 v).1 (ArxivBFSMonotonic.deletion_reach E r x y v ((stopped.reached v).1 mem))
  have numbered := terminal_tail_numbering E G r y old valid tree scan next final done dead depth
    stopped subset removed (unique.filter _)
  have root : r ∈ done := (stopped.reached r).2 (.root)
  have seed : Residue r old done dead final.body := by
    refine ⟨stopped.ready,?_,?_,?_,numbered⟩
    · intro v
      rw [stopped.domain,linked_presence r old tree linked v,removed v]
      constructor
      · intro mem
        by_cases survives : v ∈ done
        · exact .inl survives
        · exact .inr ⟨mem,survives⟩
      · rintro (live | gone)
        · exact subset v live
        · exact gone.1
    · intro v p seen raw
      by_cases atRoot : p = r
      · exact atRoot.symm ▸ root
      · have chosen := (VirtualTree.raw_nonroot r final.body.tree v p atRoot).2 raw
        have parent := stopped.parents v seen
        by_cases childRoot : v = r
        · rw [ite_eq_left childRoot,chosen] at parent
          cases parent
        · rw [ite_eq_right childRoot] at parent
          obtain ⟨q,stored,first⟩ := parent
          exact Option.some.inj (stored.symm.trans chosen) ▸ first.1
    · intro v p absent away raw
      have actual := (VirtualTree.raw_nonroot r final.body.tree v p away).2 raw
      rw [stopped.unwritten v absent] at actual
      by_cases top : v = y
      · simp [top] at actual
      · rw [ite_eq_right top] at actual
        have child := (children_exact E r old valid p v).2 actual
        have tight := (child_depth E r old valid p v child).2.2
        omega
  have keep (v : α) (mem : v ∈ done) : final.body.unreachable v = false :=
    Bool.eq_false_iff.mpr (fun markedTrue => ((marked v).1 markedTrue).2 mem)
  exact ⟨seed,root,keep,unique,ordered⟩

theorem terminal_cleanup (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (cut : old.parent y = some x) (scan : Scan α) (scanned : linkedScan old r tree sizes x y pred = some scan)
    (next : Nat) (final : Final α) (done : List α) (depth : Nat)
    (stopped : StoppedInvariant (Dynamic.update false E x y) r y old tree scan (fromState old next) final done depth) :
    let after := cleanup r scan.reverseLog final.body
    Residue r old done [] after ∧
      (∀ v ∈ done, VirtualTree.parent r after.tree v = VirtualTree.parent r final.body.tree v ∧
        after.tree.level v = final.body.tree.level v) ∧
      ∀ p row, ChildRow r final.body.tree p row → (∀ v ∈ row, v ∈ done) → ChildRow r after.tree p row := by
  obtain ⟨seed,root,keep,unique,ordered⟩ :=
    terminal_cleanup_conditions E r x y old valid tree linked sizes counts pred edges cut scan scanned
      next final done depth stopped
  exact cleanup_checked r old done scan.reverseLog final.body seed root keep ordered unique

end DynamicLexBFS.OrdinaryBFSDeletionCleanupEntry
