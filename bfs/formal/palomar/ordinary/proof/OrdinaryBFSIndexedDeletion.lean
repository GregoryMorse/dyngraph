module
public import OrdinaryBFSIndexedPrescan
public import OrdinaryBFSIndexedRepair
public import OrdinaryBFSDeletionUpdate
public import OrdinaryBFSDeletionCleanupCharge

@[expose] public section

set_option autoImplicit false

/-! BFS:26–30, BFS:37 and BFS:revised:accounting. The linked prescan
supplies the table consumed by each repair window. The exact original
cut and stop tests select the certificate that the reverse log cleans. -/
namespace DynamicLexBFS.OrdinaryBFSIndexedDeletion
open OrdinaryBFSState OrdinaryBFSInsertionWindow OrdinaryBFSNumberingSweep OrdinaryBFSFirstLayerTree
open OrdinaryBFSIndexedCandidateRows OrdinaryBFSIndexedIncoming OrdinaryBFSIndexedPrescan
open OrdinaryBFSIndexedDispatch OrdinaryBFSIndexedRepair
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionFirstWindow OrdinaryBFSDeletionFirstControl
open OrdinaryBFSDeletionScan OrdinaryBFSDeletionControl OrdinaryBFSDeletionBoundary
open OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionCleanupRun OrdinaryBFSDeletionCleanupCharge
open OrdinaryBFSDeletionLoop OrdinaryBFSDeletionLoopEntry
open OrdinaryBFSDeletionUpdate OrdinaryBFSDeletionCertificate OrdinaryBFSRowCounts
open OrdinaryBFSDeletionLinkedScan OrdinaryBFSDeletionPrescan ArxivBFSBridge
open OrdinaryBFSDeletionReverseLog
open OrdinaryBFSBoundaryEdits
variable {α : Type} [DecidableEq α]

inductive IndexedEntry (α : Type) where
  | unchanged
  | repair (scan : Buffer α × Counts) (start : Sweep α)

def prepareIndexed (old : State α) (r : α) (tree : VirtualTree.State α) (sizes : α → Nat)
    (ends : Array Nat) (bound : Nat) (x y : α) (pred : α → List α) : Option (IndexedEntry α) :=
  match tree.level x, tree.level y with
  | some depth, some _ =>
    if VirtualTree.parent r tree y = some x then do
      let scanned ← linkedIndexed old r tree sizes bound x y pred
      let w ← window old r x (depth+1)
      let cut := (VirtualEdges.removeEdge r tree x y).1
      let body : Body α := ⟨cut,moveCounts sizes (some x) none,fromState old w.write,fun _ => false,
        scanned.1.unreachable⟩
      return .repair scanned ⟨body,w,depth+1,ends⟩
    else some .unchanged
  | _, _ => some .unchanged

theorem prepare_active (old : State α) (r : α) (tree : VirtualTree.State α) (sizes : α → Nat)
    (ends : Array Nat) (bound : Nat) (x y : α) (pred : α → List α) (start : Active α)
    (scanned : Buffer α × Counts)
    (originalScan : linkedScan old r tree sizes x y pred = some start.scan)
    (indexedScan : linkedIndexed old r tree sizes bound x y pred = some scanned)
    (flags : scanned.1.unreachable = start.scan.unreachable)
    (plain : prepare old r tree sizes x y pred = some (.repair start)) :
    prepareIndexed old r tree sizes ends bound x y pred = some (.repair scanned (initialSweep start ends)) := by
  cases xDepth : tree.level x with
  | none => simp [prepare,xDepth] at plain
  | some depth =>
    cases yDepth : tree.level y with
    | none => simp [prepare,xDepth,yDepth] at plain
    | some dy =>
      by_cases edge : VirtualTree.parent r tree y = some x
      · cases w : window old r x (depth+1) with
        | none => simp [prepare,xDepth,yDepth,edge,originalScan,w] at plain
        | some interval =>
          let seeded : Active α := ⟨start.scan,(VirtualEdges.removeEdge r tree x y).1,
            moveCounts sizes (some x) none,interval,fromState old interval.write,depth+1⟩
          have shape : seeded = start := by
            simpa [prepare,xDepth,yDepth,edge,originalScan,w,seeded] using plain
          have unreachable : scanned.1.unreachable = seeded.scan.unreachable := flags
          rw [←shape]
          simp [prepareIndexed,xDepth,yDepth,edge,indexedScan,w,initialSweep,initialBody,seeded,unreachable]
      · simp [prepare,xDepth,yDepth,edge] at plain

structure IndexedReturn (α : Type) where
  value : Returned α
  prescan : Counts
  repair : RepairWork
  sealEdits : Nat
  cleanupUnits : Nat

def unchanged : IndexedReturn α := ⟨.unchanged,⟨0,0,0⟩,⟨⟨0,0,0,0⟩,0,0⟩,0,0⟩

def deleteIndexed (old : State α) (r : α) (tree : VirtualTree.State α) (sizes : α → Nat)
    (ends : Array Nat) (bound : Nat) (x y : α) (pred : α → List α) : Option (IndexedReturn α) := do
  match ← prepareIndexed old r tree sizes ends bound x y pred with
  | .unchanged => return unchanged
  | .repair scan start =>
    let last ← repairIndexed r scan.1.monitor scan.1.table (remaining start+1) start
    let cleaned := cleanupCounted r scan.1.reverseLog last.1.body
    let sealed := sealIndexed last.1
    return ⟨.repaired cleaned.1 sealed.1,scan.2,last.2,sealed.2,cleaned.2⟩

theorem delete_indexed_tree (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (ends : Array Nat) (endsSpec : ∀ k, ends[k]? = old.ends k) (bound : Nat) (exactBound : bound = old.order.length)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (cut : old.parent y = some x) :
    ∃ (out : IndexedReturn α) (visits : List (α × α)) (log : List α),
      deleteIndexed old r tree sizes ends bound x y pred = some out ∧
      delete old r tree sizes ends x y pred = some out.value ∧
      (∀ v, (∃ p, (p,v) ∈ visits) ↔ Below old.parent y v) ∧
      out.prescan.examined = (visits.map (fun p => (pred p.2).length)).sum ∧
      out.prescan.units ≤ 8*visits.length+18*out.prescan.examined+3*out.prescan.ancestorReads ∧
      out.repair.rows.balanced ∧ 0 < out.repair.layers ∧
      out.repair.layers ≤ out.repair.boundaryEdits ∧ out.sealEdits ≤ 1 ∧
      log.length ≤ visits.length ∧ out.cleanupUnits ≤ 47*log.length := by
  subst bound
  obtain ⟨start,final,done,depth,plain,oldScan,oldRepair,_,stopped⟩ :=
    tree_deletion_repair_total E r x y old valid tree linked sizes counts pred edges cut ends endsSpec
  obtain ⟨visits,scan,original,walked,touched,indexedScan,other,represented,projected,examined,scanning⟩ :=
    tree_prescan_touches E r x y old valid tree linked sizes counts cut pred
  have same : original = start.scan := Option.some.inj (other.symm.trans oldScan)
  subst original
  have monitor : scan.1.monitor = start.scan.monitor := congrArg Scan.monitor projected
  have log : scan.1.reverseLog = start.scan.reverseLog := congrArg Scan.reverseLog projected
  have flags : scan.1.unreachable = start.scan.unreachable := congrArg Scan.unreachable projected
  have actualScan : run old y pred OrdinaryBFSDeletionScan.empty visits = start.scan := by
    simpa [linked_scan_trace,walked] using oldScan
  have logLength : scan.1.reverseLog.length ≤ visits.length := by
    rw [log,←actualScan]
    simpa [OrdinaryBFSDeletionScan.empty] using
      (reverse_log_sublist old y pred OrdinaryBFSDeletionScan.empty visits).length_le
  let sweep := initialSweep start ends
  have started : prepareIndexed old r tree sizes ends old.order.length x y pred = some (.repair scan sweep) :=
    prepare_active old r tree sizes ends old.order.length x y pred start scan oldScan indexedScan flags plain
  have projection := repair_refines r start.scan scan.1.table represented (remaining sweep+1) sweep
  rw [←monitor] at projection
  cases actual : repairIndexed r scan.1.monitor scan.1.table (remaining sweep+1) sweep with
  | none => simp [actual,sweep,oldRepair] at projection
  | some ret =>
    have sameFinal : ret.1 = final := by simpa [actual,sweep,oldRepair] using projection
    have charged := repair_work r start.scan scan.1.table represented _ sweep ret (by simpa [←monitor] using actual)
    let clean := cleanupCounted r scan.1.reverseLog ret.1.body
    let sealed := sealIndexed ret.1
    let out : IndexedReturn α := ⟨.repaired clean.1 sealed.1,scan.2,ret.2,sealed.2,clean.2⟩
    have ran : deleteIndexed old r tree sizes ends old.order.length x y pred = some out := by
      simp [deleteIndexed,started,actual,out,clean,sealed]
    have cleanMatches : clean.1 = cleanup r start.scan.reverseLog final.body := by
      simp [clean,cleanup_projection,log,sameFinal]
    have value : delete old r tree sizes ends x y pred = some out.value := by
      simp [delete,plain,oldRepair,out,sealed,seal_value,sameFinal,cleanMatches]
    exact ⟨out,visits,scan.1.reverseLog,ran,value,touched,examined,scanning,charged.1,charged.2.1,
      charged.2.2.2,seal_edits ret.1,logLength,cleanup_charge r scan.1.reverseLog ret.1.body⟩

theorem delete_indexed_unchanged (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (ends : Array Nat) (bound : Nat) (pred : α → List α) (notTree : old.parent y ≠ some x) :
    deleteIndexed old r tree sizes ends bound x y pred = some unchanged ∧
      delete old r tree sizes ends x y pred = some .unchanged ∧
      Valid (Dynamic.update false E x y) r old ∧ Linked r old tree := by
  have parent : VirtualTree.parent r tree y = old.parent y :=
    congrArg (fun fields : AuxFields.State α => fields.parent y) (linked_fields E r old tree valid linked)
  obtain ⟨plain,correct,physical⟩ := absent_guard E r x y old valid tree linked sizes pred notTree
  refine ⟨?_,by simp [delete,plain],correct,physical⟩
  cases lx : tree.level x <;> cases ly : tree.level y <;> simp [deleteIndexed,prepareIndexed,lx,ly,parent,notTree]

theorem delete_indexed_correct (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (ends : Array Nat) (endsSpec : ∀ k, ends[k]? = old.ends k) (bound : Nat) (exactBound : bound = old.order.length)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true) :
    ∃ out, deleteIndexed old r tree sizes ends bound x y pred = some out ∧
      delete old r tree sizes ends x y pred = some out.value ∧
      match out.value with
      | .unchanged => Valid (Dynamic.update false E x y) r old ∧ Linked r old tree
      | .repaired body boundaries => ∃ done,
        let view := representedState r body boundaries done
        Valid (Dynamic.update false E x y) r view ∧ Linked r view body.tree ∧
        (∀ p, body.sizes p = (view.children p).length) ∧
        (∀ i, 0 < i → body.numbering.read i = done[i-1]?) := by
  by_cases cut : old.parent y = some x
  · obtain ⟨out,_,_,ran,same,_⟩ := delete_indexed_tree E r x y old valid tree linked sizes counts
      ends endsSpec bound exactBound pred edges cut
    refine ⟨out,ran,same,?_⟩
    rcases delete_correct E r x y old valid tree linked sizes counts ends endsSpec pred edges with
      ⟨unchanged,certified⟩ | ⟨body,boundaries,done,repaired,certified⟩
    · rw [Option.some.inj (same.symm.trans unchanged)]
      exact certified
    · rw [Option.some.inj (same.symm.trans repaired)]
      exact ⟨done,certified⟩
  · obtain ⟨ran,same,validGraph,linkedTree⟩ :=
      delete_indexed_unchanged E r x y old valid tree linked sizes ends bound pred cut
    exact ⟨unchanged,ran,same,validGraph,linkedTree⟩

end DynamicLexBFS.OrdinaryBFSIndexedDeletion
