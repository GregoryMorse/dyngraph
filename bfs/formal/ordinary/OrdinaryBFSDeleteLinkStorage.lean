module
public import OrdinaryBFSDeletionEntryLinkStorage
public import OrdinaryBFSDeletionSweepLinkStorage
public import OrdinaryBFSDeletionLinkStorage
public import OrdinaryBFSDeletionCost

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. The metered deletion refines the
same prescan, detachment, repair and reverse cleanup whose sparse linked
tree invariant is proved here. A skipped deletion retains the old tree. -/
namespace DynamicLexBFS.OrdinaryBFSDeleteLinkStorage
open OrdinaryBFSVirtualTreeStorage OrdinaryBFSDeletionEntryLinkStorage OrdinaryBFSDeletionSweepLinkStorage
open OrdinaryBFSDeletionLinkStorage OrdinaryBFSState OrdinaryBFSFirstLayerTree
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionFirstInputs OrdinaryBFSDeletionScan
open OrdinaryBFSDeletionFirstControl OrdinaryBFSDeletionLoopEntry OrdinaryBFSDeletionLoop OrdinaryBFSDeletionControl
open OrdinaryBFSDeletionTerminalFlags OrdinaryBFSDeletionReverseLog OrdinaryBFSInitialParent OrdinaryBFSDeletionTraversal
open OrdinaryBFSDeletionCleanupNumbers OrdinaryBFSDeletionCleanupRun OrdinaryBFSNumberingSweep
open OrdinaryBFSDeletionUpdate OrdinaryBFSDeletionBoundary OrdinaryBFSDeletionCost
open ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

theorem terminal_supported (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (cut : old.parent y = some x) (scan : Scan α) (scanned : linkedScan old r tree sizes x y pred = some scan)
    (next : Nat) (final : Final α) (done : List α) (depth : Nat)
    (stopped : StoppedInvariant (Dynamic.update false E x y) r y old tree scan (fromState old next) final done depth)
    (before : TreeSupport r final.body.tree) : TreeSupport r (cleanup r scan.reverseLog final.body).tree := by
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
  exact cleanup_supported r old done scan.reverseLog final.body seed root keep ordered unique before

def ReturnedTree (prior : VirtualTree.State α) (out : Returned α) : VirtualTree.State α :=
  match out with
  | .unchanged => prior
  | .repaired body _ => body.tree

theorem delete_reference_supported (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (ends : Array Nat) (endsSpec : ∀ k, ends[k]? = old.ends k)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (before : TreeSupport r tree) (out : Returned α)
    (reference : delete old r tree sizes ends x y pred = some out) :
    TreeSupport r (ReturnedTree tree out) := by
  by_cases edge : old.parent y = some x
  · obtain ⟨start,final,done,depth,entered,scanned,returned,_,stopped⟩ :=
      tree_deletion_repair_total E r x y old valid tree linked sizes counts pred edges edge ends endsSpec
    obtain ⟨canonical,expected,_,facts⟩ := first_guard_facts E r x y old valid tree linked sizes counts pred edges edge
    have same := Entry.repair.inj (Option.some.inj (entered.symm.trans expected))
    subst canonical
    have parent : VirtualTree.parent r tree y = old.parent y :=
      congrArg (fun fields : AuxFields.State α => fields.parent y) (linked_fields E r old tree valid linked)
    have initially := prepare_supported r x y old tree sizes pred linked.model before start entered ends
      (parent.trans edge)
    have witness := prepared_sweep_invariant E r x y old valid tree linked sizes pred edge start entered facts ends endsSpec
    have size : start.numbering.readSize = old.order.length := by simp [facts.numbering,fromState]
    have repaired := run_repair_supported E r x y old valid tree linked sizes counts pred edges edge start.scan scanned
      start.numbering size _ _ _ _ witness initially final returned
    have stopped' : StoppedInvariant (Dynamic.update false E x y) r y old tree start.scan
        (fromState old start.window.write) final done depth := by rw [←facts.numbering]; exact stopped
    have cleaned := terminal_supported E r x y old valid tree linked sizes counts pred edges edge start.scan scanned
      start.window.write final done depth stopped' repaired
    have exactRun : delete old r tree sizes ends x y pred =
        some (.repaired (cleanup r start.scan.reverseLog final.body) (sealEnds final)) := by
      simp [delete,entered,returned]
    rw [Option.some.inj (reference.symm.trans exactRun)]
    exact cleaned
  · have guard := (absent_guard E r x y old valid tree linked sizes pred edge).1
    have unchanged : delete old r tree sizes ends x y pred = some .unchanged := by simp [delete,guard]
    rw [Option.some.inj (reference.symm.trans unchanged)]
    exact before

theorem delete_metered_supported (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (ends : Array Nat) (endsSpec : ∀ k, ends[k]? = old.ends k)
    (cached : Numbering α) (stored : cached = fromState old cached.next)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (before : TreeSupport r tree) :
    ∃ out, deleteMetered old r tree sizes ends cached x y pred = some out ∧
      delete old r tree sizes ends x y pred = some out.value ∧ out.units ≤ 128*out.work.volume ∧
      TreeSupport r (ReturnedTree tree out.value) := by
  obtain ⟨out,ran,reference,cost,_⟩ :=
    delete_full_work E r x y old valid tree linked sizes counts ends endsSpec cached stored pred edges
  exact ⟨out,ran,reference,cost,delete_reference_supported E r x y old valid tree linked sizes counts
    ends endsSpec pred edges before out.value reference⟩

end DynamicLexBFS.OrdinaryBFSDeleteLinkStorage
