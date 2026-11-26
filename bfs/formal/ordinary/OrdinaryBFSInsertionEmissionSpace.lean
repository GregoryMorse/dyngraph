module
public import OrdinaryBFSInsertionScanSpace
public import OrdinaryBFSEmissionStorage
public import OrdinaryBFSIndexedTreeAccess

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and BFS:37. A numbered emission edits the stored tree, writes
the two numberings, and scans the selected row. Bound the live components
in their execution order, including the intermediate reparent states. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionEmissionSpace
open OrdinaryBFSInsertionScanSpace OrdinaryBFSInsertionQueueSpace
open OrdinaryBFSEmissionStorage
open OrdinaryBFSIndexedEmission OrdinaryBFSIndexedInsertionScan OrdinaryBFSInsertionScan
open OrdinaryBFSIndexedTreeAccess OrdinaryBFSTreeAddressFrame OrdinaryBFSReparentSpace
open OrdinaryBFSVirtualTreeStorage OrdinaryBFSNumberingSweep OrdinaryBFSNumberingCapacity
open OrdinaryBFSParentBody OrdinaryBFSInsertionQueues
variable {α : Type} [DecidableEq α]

structure BodyFits (n : Nat) (s : IndexedBody α) : Prop where
  links : Fits s.tree.children s.tree.roots (4*n)
  forward : s.numbering.indexSize ≤ n
  reverse : s.numbering.readSize ≤ n
  queue : QueueFits s.queues n

theorem body_fits (E : α → α → Bool) (r : α) (start : OrdinaryBFSState.State α)
    (valid : OrdinaryBFSState.Valid E r start) (write : Nat) (done vertices : List α)
    (all : ∀ v, v ∈ vertices) (s : IndexedBody α) (t : State α) (model : BodyMatch s t)
    (ready : Ready r (fromState start write) done t) (supported : TreeSupport r s.tree) :
    BodyFits vertices.length s := by
  obtain ⟨forward,reverse,_⟩ := indexed_prefix_capacity E r start valid write s t model done vertices ready.written all
  exact ⟨tree_address_bound r s.tree vertices all supported,forward,reverse,
    queue_fits _ _ model.queues vertices all⟩

structure EmissionFits (succ : α → List α) (r owner v : α) (lvl n : Nat)
    (before : IndexedBody α) (out : IndexedEmission α) : Prop where
  entry : BodyFits n before
  returned : BodyFits n out.body
  move : before.queues.monitor v = false → before.queues.here.table.seen (owner,v) = true →
    (before.tree.parent v ≠ some owner ∨ before.tree.parent v = some r) →
    ReparentFits r owner v before.tree n
  writes : InitializeOutside before.tree out.body.tree v
    (emissionWrites r owner v before.tree (before.queues.here.table.seen (owner,v)) (before.queues.monitor v))
  scan : (before.queues.here.table.seen (owner,v) || before.queues.monitor v) = true →
    ScanStates out.body.numbering out.body.tree.level out.body.tree.parent owner v lvl n before.queues (succ v) ∧
      (succ v).length ≤ n

theorem emission_scan_fit (succ : α → List α) (r owner v : α) (lvl : Nat) (s : IndexedBody α)
    (old : State α) (related : BodyMatch s old) (marked : Marked old.queues)
    (out : IndexedEmission α) (plain : Result α) (plainRan : emitChild succ r owner v lvl old = some plain)
    (after : BodyMatch out.body plain.state)
    (vertices : List α) (all : ∀ v, v ∈ vertices) (distinct : (succ v).Nodup)
    (scans : (s.queues.here.table.seen (owner,v) || s.queues.monitor v) = true) :
    ScanStates out.body.numbering out.body.tree.level out.body.tree.parent owner v lvl vertices.length
      s.queues (succ v) ∧ (succ v).length ≤ vertices.length := by
  let p := decide (v ∈ bucket old.queues.here owner)
  let w := old.queues.monitor v
  let t := (OrdinaryBFSChildEdit.edit r old.tree owner v lvl p w).1
  let n := place old.numbering v
  have bit := OrdinaryBFSInsertionRowIndex.membership_lookup s.queues.here old.queues.here owner v related.queues.here
  have promoted : s.queues.here.table.seen (owner,v) = p := by
    apply Bool.eq_iff_iff.mpr
    simpa only [p,decide_eq_true_eq] using bit
  have active : (p || w) = true := by simpa only [promoted,related.queues.monitor] using scans
  change (if (p || w) = true then (scanRow n t.level t.parent owner v lvl old.queues (succ v)).map
      (fun item => (⟨⟨t,n,item.queues⟩,1,item.inspected,
        (OrdinaryBFSChildEdit.edit r old.tree owner v lvl p w).2⟩ : Result α)) else _) = some plain at plainRan
  rw [ite_eq_left active] at plainRan
  cases scanned : scanRow n t.level t.parent owner v lvl old.queues (succ v) with
  | none => simp [scanned] at plainRan
  | some item =>
    simp only [scanned,Option.map_some,Option.some.injEq] at plainRan
    have tree : out.body.tree = t := after.tree.trans (congrArg (fun a : Result α => a.state.tree) plainRan).symm
    have indices : out.body.numbering = n := after.numbering.trans
      (congrArg (fun a : Result α => a.state.numbering) plainRan).symm
    rw [tree,indices]
    exact ⟨row_states n t.level t.parent owner v lvl s.queues old.queues related.queues marked
        vertices all (succ v) item scanned,distinct.length_le_of_subset (fun u _ => all u)⟩

theorem checked_emission (succ : α → List α) (r owner v : α) (lvl : Nat)
    (E : α → α → Bool) (start : OrdinaryBFSState.State α) (valid : OrdinaryBFSState.Valid E r start)
    (write : Nat) (done vertices : List α) (all : ∀ v, v ∈ vertices) (distinct : (succ v).Nodup)
    (s : IndexedBody α) (old : State α) (model : BodyMatch s old)
    (ready : Ready r (fromState start write) done old) (sparse : TreeSupport r s.tree)
    (active : owner ∈ done) (fresh : v ∉ done) (eligible : old.tree.present v = true ∨ v ∈ bucket old.queues.here owner) :
    ∃ out plain, emitIndexed succ r owner v lvl s = some out ∧ emitChild succ r owner v lvl old = some plain ∧
      BodyMatch out.body plain.state ∧ Emission r (fromState start write) done old owner v (succ v) plain ∧
      TreeSupport r out.body.tree ∧ EmissionFits succ r owner v lvl vertices.length s out := by
  obtain ⟨plain,ran,checked⟩ := emit_child succ r (fromState start write) done old owner v lvl ready active fresh eligible
  obtain ⟨out,actual,after,_,_⟩ := emit_refines_cost succ r owner v lvl s old model ready.marked plain ran
  have tree : VirtualTree.Model r s.tree := model.tree.symm ▸ ready.tree
  have away : v ≠ r := fun same => fresh (same.symm ▸ ready.rootWritten)
  have packed := emit_indexed_supported succ r owner v lvl s out actual tree away sparse
  exact ⟨out,plain,actual,ran,after,checked,packed,
    ⟨body_fits E r start valid write done vertices all s old model ready sparse,
      body_fits E r start valid write (done ++ [v]) vertices all _ _ after checked.ready packed,
      fun _ _ _ => reparent_stages r owner v s.tree tree away sparse vertices all,
      (indexed_emit_frame succ r owner v lvl s out actual).1,
      emission_scan_fit succ r owner v lvl s old model ready.marked out plain ran after vertices all distinct⟩⟩

end DynamicLexBFS.OrdinaryBFSInsertionEmissionSpace
