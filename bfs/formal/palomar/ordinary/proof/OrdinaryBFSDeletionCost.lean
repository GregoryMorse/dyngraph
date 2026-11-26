module
public import OrdinaryBFSMeteredPrescan
public import OrdinaryBFSMeteredRepair
public import OrdinaryBFSIndexedDeletion

@[expose] public section

set_option autoImplicit false

/-! BFS:revised:accounting. The ordinary deletion appendix, with
post-edit predecessor rows, runs on a linked certificate and cached
numbering. Charge unit dictionary and word operations along that call.
The measure records repair owners, arm and prescan visits, reverse-log
visits, examined adjacency entries, layers, boundary edits and ancestor
reads. Prescan owner overhead is covered by its visits. Word-register
charges are conservative allowances for the displayed scalar steps. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionCost
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSInsertionWindow OrdinaryBFSNumberingSweep
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionFirstControl OrdinaryBFSDeletionFirstWindow
open OrdinaryBFSDeletionUpdate OrdinaryBFSDeletionCertificate OrdinaryBFSDeletionScan
open OrdinaryBFSDeletionControl OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionLoopEntry
open OrdinaryBFSIndexedPrescan OrdinaryBFSIndexedRepair OrdinaryBFSIndexedDispatch
open OrdinaryBFSIndexedIncoming OrdinaryBFSIndexedCandidateRows
open OrdinaryBFSDeletionLinkedScan OrdinaryBFSDeletionPrescan
open OrdinaryBFSDeletionCleanupRun
open OrdinaryBFSMeteredPrescan OrdinaryBFSMeteredRepair OrdinaryBFSBoundaryEdits
open OrdinaryBFSDeletionCleanupCharge OrdinaryBFSTreeUnits OrdinaryBFSRowCounts ArxivBFSBridge
variable {α : Type} [DecidableEq α]

structure CleanupResult (α : Type) where
  body : Body α
  visits : Nat
  units : Nat

def cleanupMetered (r : α) : List α → Body α → CleanupResult α
  | [], s => ⟨s,0,0⟩
  | v::tail, s =>
    if s.unreachable v then
      let step := eraseCounted r s v
      let rest := cleanupMetered r tail step.1
      ⟨rest.body,rest.visits+1,step.2+rest.units+2⟩
    else
      let rest := cleanupMetered r tail s
      ⟨rest.body,rest.visits+1,rest.units+2⟩

theorem cleanup_meter_refines (r : α) (log : List α) (s : Body α) :
    let out := cleanupMetered r log s
    out.body = (cleanupCounted r log s).1 ∧ out.units = (cleanupCounted r log s).2 ∧ out.visits = log.length := by
  induction log generalizing s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons v tail ih =>
    cases flag : s.unreachable v with
    | false =>
      obtain ⟨value,cost,visits⟩ := ih s
      simp [cleanupMetered,cleanupCounted,flag,value,cost,visits]
    | true =>
      obtain ⟨value,cost,visits⟩ := ih (eraseCounted r s v).1
      simp [cleanupMetered,cleanupCounted,flag,value,cost,visits]

inductive MeteredEntry (α : Type) where
  | unchanged
  | repair (scan : MeteredScan α) (start : Sweep α) (entryUnits : Nat)

def storedWindow (ends : Array Nat) (r x : α) (target : Nat) : Option Window := do
  let last ← ends[target-1]?
  let first ← if x = r then some 1 else ends[target-2]?.map (·+1)
  return ⟨first,last,last+1⟩

theorem stored_window (old : State α) (ends : Array Nat) (endsSpec : ∀ k, ends[k]? = old.ends k)
    (r x : α) (target : Nat) : storedWindow ends r x target = window old r x target := by
  simp only [storedWindow,window,endsSpec]

def prepareMetered (old : State α) (r : α) (tree : VirtualTree.State α) (sizes : α → Nat)
    (ends : Array Nat) (cached : Numbering α) (x y : α) (pred : α → List α) : Option (MeteredEntry α) :=
  match tree.level x, tree.level y with
  | some depth, some _ =>
    if VirtualTree.parent r tree y = some x then do
      let scanned ← linkedMetered old r tree sizes cached.readSize x y pred
      let interval ← storedWindow ends r x (depth+1)
      let cut := VirtualEdges.removeEdge r tree x y
      let body : Body α := ⟨cut.1,moveCounts sizes (some x) none,{cached with next := interval.write},
        fun _ => false,scanned.data.1.unreachable⟩
      return .repair scanned ⟨body,interval,depth+1,ends⟩ (cut.2+sizeChangeUnits (some x) none+44)
    else some .unchanged
  | _, _ => some .unchanged

theorem prepare_meter_active (old : State α) (r : α) (tree : VirtualTree.State α) (sizes : α → Nat)
    (ends : Array Nat) (endsSpec : ∀ k, ends[k]? = old.ends k)
    (cached : Numbering α) (stored : cached = fromState old cached.next)
    (x y : α) (pred : α → List α) (start : Active α) (scan : MeteredScan α)
    (originalScan : linkedScan old r tree sizes x y pred = some start.scan)
    (meteredScan : linkedMetered old r tree sizes cached.readSize x y pred = some scan)
    (flags : scan.data.1.unreachable = start.scan.unreachable)
    (plain : prepare old r tree sizes x y pred = some (.repair start)) :
    prepareMetered old r tree sizes ends cached x y pred =
      some (.repair scan (initialSweep start ends) ((VirtualEdges.removeEdge r tree x y).2+sizeChangeUnits (some x) none+44)) := by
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
          have initial : {cached with next := interval.write} = fromState old interval.write :=
            congrArg (fun base : Numbering α => {base with next := interval.write}) stored
          have marked : scan.data.1.unreachable = seeded.scan.unreachable := flags
          rw [←shape]
          simp [prepareMetered,xDepth,yDepth,edge,meteredScan,stored_window old ends endsSpec,
            w,initialSweep,initialBody,seeded,marked,initial]
      · simp [prepare,xDepth,yDepth,edge] at plain

structure Work where
  parents : Nat
  children : Nat
  cleanup : Nat
  adjacency : Nat
  layers : Nat
  boundaries : Nat
  ancestorReads : Nat

def Work.volume (w : Work) : Nat :=
  1+w.parents+w.children+w.cleanup+w.adjacency+w.layers+w.boundaries+w.ancestorReads

structure MeteredReturn (α : Type) where
  value : Returned α
  work : Work
  units : Nat

def inactive : MeteredReturn α := ⟨.unchanged,⟨0,0,0,0,0,0,0⟩,12⟩

def scanControl (scan : MeteredScan α) : Nat :=
  8*(scan.data.2.examined+scan.data.2.ancestorReads)+4*scan.visits

def deleteMetered (old : State α) (r : α) (tree : VirtualTree.State α) (sizes : α → Nat)
    (ends : Array Nat) (cached : Numbering α) (x y : α) (pred : α → List α) : Option (MeteredReturn α) := do
  match ← prepareMetered old r tree sizes ends cached x y pred with
  | .unchanged => return inactive
  | .repair scan start entry =>
    let last ← repairMetered r scan.data.1.monitor scan.data.1.table (remaining start+1) start
    let cleaned := cleanupMetered r scan.data.1.reverseLog last.1.1.body
    let sealed := sealIndexed last.1.1
    let repair := last.1.2
    let work : Work := ⟨repair.rows.owners,scan.visits+repair.rows.childVisits+repair.rows.candidateVisits,
      cleaned.visits,scan.data.2.examined,scan.layers+repair.layers,
      repair.boundaryEdits+sealed.2,scan.data.2.ancestorReads⟩
    return ⟨.repaired cleaned.body sealed.1,work,
      entry+scan.linksAndLayers+scan.data.2.units+scanControl scan+last.2+cleaned.units+4*cleaned.visits+8*sealed.2⟩

theorem delete_cost_tree (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (ends : Array Nat) (endsSpec : ∀ k, ends[k]? = old.ends k)
    (cached : Numbering α) (stored : cached = fromState old cached.next)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (cut : old.parent y = some x) :
    ∃ (out : MeteredReturn α) (visited : List (α × α)),
      deleteMetered old r tree sizes ends cached x y pred = some out ∧
      delete old r tree sizes ends x y pred = some out.value ∧
      out.units ≤ 128*out.work.volume ∧
      linkedWalk r tree sizes x y old.order.length = some visited ∧
      (∀ v, (∃ p, (p,v) ∈ visited) ↔ Below old.parent y v) ∧
      out.work.adjacency = (visited.map (fun p => (pred p.2).length)).sum := by
  have size : cached.readSize = old.order.length := congrArg Numbering.readSize stored
  obtain ⟨start,final,done,depth,plain,oldScan,oldRepair,_,_⟩ :=
    tree_deletion_repair_total E r x y old valid tree linked sizes counts pred edges cut ends endsSpec
  obtain ⟨visits,indexed,original,walked,touched,hadIndex,other,represented,projected,examined,scanning⟩ :=
    tree_prescan_touches E r x y old valid tree linked sizes counts cut pred
  obtain ⟨prescan,scanRan,sameIndex,visitCount,scanCost⟩ :=
    linked_meter_of_walk old r tree linked sizes counts x y pred visits walked
  have sameScan : original = start.scan := Option.some.inj (other.symm.trans oldScan)
  subst original
  have data : prescan.data = indexed := Option.some.inj (sameIndex.symm.trans hadIndex)
  rw [←data] at represented projected examined scanning
  have monitor : prescan.data.1.monitor = start.scan.monitor := congrArg Scan.monitor projected
  have marked : prescan.data.1.unreachable = start.scan.unreachable := congrArg Scan.unreachable projected
  have log : prescan.data.1.reverseLog = start.scan.reverseLog := congrArg Scan.reverseLog projected
  let sweep := initialSweep start ends
  let entry := (VirtualEdges.removeEdge r tree x y).2+sizeChangeUnits (some x) none+44
  have prepared : prepareMetered old r tree sizes ends cached x y pred = some (.repair prescan sweep entry) :=
    prepare_meter_active old r tree sizes ends endsSpec cached stored x y pred start prescan oldScan
      (by simpa only [size] using scanRan) marked plain
  have entryCost : entry ≤ 66 := by
    have detach := detach_units r x y tree
    have count := size_charge (some x) none
    change (VirtualEdges.removeEdge r tree x y).2+sizeChangeUnits (some x) none+44 ≤ 66
    omega
  have reference := repair_refines r start.scan prescan.data.1.table represented (remaining sweep+1) sweep
  obtain ⟨repairValue,repairCost⟩ :=
    repair_meter_refines r start.scan prescan.data.1.table represented (remaining sweep+1) sweep
  rw [←monitor] at reference repairValue repairCost
  cases ranRepair : repairMetered r prescan.data.1.monitor prescan.data.1.table (remaining sweep+1) sweep with
  | none =>
    have failed : repairIndexed r prescan.data.1.monitor prescan.data.1.table (remaining sweep+1) sweep = none :=
      by simpa [ranRepair] using repairValue.symm
    simp [failed,sweep,oldRepair] at reference
  | some ret =>
    have matched : repairIndexed r prescan.data.1.monitor prescan.data.1.table (remaining sweep+1) sweep =
        some ret.1 := by simpa [ranRepair] using repairValue.symm
    have finalEq : ret.1.1 = final := by simpa [matched,sweep,oldRepair] using reference
    let cleaned := cleanupMetered r prescan.data.1.reverseLog ret.1.1.body
    let sealed := sealIndexed ret.1.1
    let repair := ret.1.2
    let work : Work := ⟨repair.rows.owners,prescan.visits+repair.rows.childVisits+repair.rows.candidateVisits,
      cleaned.visits,prescan.data.2.examined,prescan.layers+repair.layers,
      repair.boundaryEdits+sealed.2,prescan.data.2.ancestorReads⟩
    let out : MeteredReturn α := ⟨.repaired cleaned.body sealed.1,work,
      entry+prescan.linksAndLayers+prescan.data.2.units+scanControl prescan+ret.2+cleaned.units+
        4*cleaned.visits+8*sealed.2⟩
    have returned : deleteMetered old r tree sizes ends cached x y pred = some out := by
      simp [deleteMetered,prepared,ranRepair,out,work,repair,cleaned,sealed]
    obtain ⟨body,units,visitsEq⟩ := cleanup_meter_refines r prescan.data.1.reverseLog ret.1.1.body
    have clean : cleaned.body = cleanup r start.scan.reverseLog final.body := by
      change cleaned.body = _ at body
      rw [body,cleanup_projection,log,finalEq]
    have cleanCost : cleaned.units ≤ 47*cleaned.visits := by
      change cleaned.units = _ at units
      change cleaned.visits = _ at visitsEq
      rw [units,visitsEq]
      exact cleanup_charge r prescan.data.1.reverseLog ret.1.1.body
    have sameValue : delete old r tree sizes ends x y pred = some out.value := by
      simp [delete,plain,oldRepair,out,sealed,seal_value,finalEq,clean]
    have repairBound := repairCost ret ranRepair
    unfold repairAllowance at repairBound
    refine ⟨out,visits,returned,sameValue,?_,walked,touched,examined⟩
    change entry+prescan.linksAndLayers+prescan.data.2.units+scanControl prescan+ret.2+cleaned.units+
      4*cleaned.visits+8*sealed.2 ≤
      128*(1+ret.1.2.rows.owners+(prescan.visits+ret.1.2.rows.childVisits+ret.1.2.rows.candidateVisits)+
        cleaned.visits+prescan.data.2.examined+(prescan.layers+ret.1.2.layers)+
        (ret.1.2.boundaryEdits+sealed.2)+prescan.data.2.ancestorReads)
    unfold scanControl
    omega

theorem delete_cost_inactive (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (ends : Array Nat) (cached : Numbering α) (pred : α → List α)
    (notTree : old.parent y ≠ some x) :
    deleteMetered old r tree sizes ends cached x y pred = some inactive ∧
      delete old r tree sizes ends x y pred = some .unchanged := by
  have parent : VirtualTree.parent r tree y = old.parent y :=
    congrArg (fun fields : AuxFields.State α => fields.parent y) (linked_fields E r old tree valid linked)
  obtain ⟨plain,_,_⟩ := absent_guard E r x y old valid tree linked sizes pred notTree
  refine ⟨?_,by simp [delete,plain]⟩
  cases lx : tree.level x <;> cases ly : tree.level y <;> simp [deleteMetered,prepareMetered,lx,ly,parent,notTree]

theorem delete_full_work (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (ends : Array Nat) (endsSpec : ∀ k, ends[k]? = old.ends k)
    (cached : Numbering α) (stored : cached = fromState old cached.next)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true) :
    ∃ out, deleteMetered old r tree sizes ends cached x y pred = some out ∧
      delete old r tree sizes ends x y pred = some out.value ∧ out.units ≤ 128*out.work.volume ∧
      match out.value with
      | .unchanged => Valid (Dynamic.update false E x y) r old ∧ Linked r old tree
      | .repaired body ends => ∃ done,
        let view := representedState r body ends done
        Valid (Dynamic.update false E x y) r view ∧ Linked r view body.tree ∧
        (∀ p, body.sizes p = (view.children p).length) ∧
        (∀ i, 0 < i → body.numbering.read i = done[i-1]?) := by
  have existsOut : ∃ out, deleteMetered old r tree sizes ends cached x y pred = some out ∧
      delete old r tree sizes ends x y pred = some out.value ∧ out.units ≤ 128*out.work.volume := by
    by_cases changes : old.parent y = some x
    · obtain ⟨out,_,ran,same,bound,_⟩ :=
        delete_cost_tree E r x y old valid tree linked sizes counts ends endsSpec cached stored pred edges changes
      exact ⟨out,ran,same,bound⟩
    · obtain ⟨ran,same⟩ := delete_cost_inactive E r x y old valid tree linked sizes ends cached pred changes
      exact ⟨inactive,ran,same,by change 12 ≤ 128; decide⟩
  obtain ⟨out,ran,same,bound⟩ := existsOut
  refine ⟨out,ran,same,bound,?_⟩
  rcases delete_correct E r x y old valid tree linked sizes counts ends endsSpec pred edges with
    ⟨idle,certified⟩ | ⟨body,boundaries,done,repaired,certified⟩
  · rw [Option.some.inj (same.symm.trans idle)]
    exact certified
  · rw [Option.some.inj (same.symm.trans repaired)]
    exact ⟨done,certified⟩

end DynamicLexBFS.OrdinaryBFSDeletionCost
