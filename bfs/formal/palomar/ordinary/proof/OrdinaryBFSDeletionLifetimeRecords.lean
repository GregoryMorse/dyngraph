module
public import OrdinaryBFSDeletionPrescanRecords
public import OrdinaryBFSDeletionRepairRecords
public import OrdinaryBFSInsertionLifetime

@[expose] public section

set_option autoImplicit false

/-! BFS:14. The actual tree-edge deletion uses a common resident graph
through prescan, initial detachment, repair and reverse cleanup. The
returned body and endpoints are the ones used for publication. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionLifetimeRecords
open OrdinaryBFSDeletionJointRecords OrdinaryBFSDeletionPrescanRecords OrdinaryBFSInsertionLifetime
open OrdinaryBFSDeletionRepairRecords
open OrdinaryBFSGraphEdit OrdinaryBFSGraphStep OrdinaryBFSGraphHistory OrdinaryBFSAdjacencyStorage
open OrdinaryBFSNumberingSweep OrdinaryBFSMixedStep OrdinaryBFSDeletionCost OrdinaryBFSDeletionPublication
open OrdinaryBFSRepairWindowCapacity
open OrdinaryBFSDeletionRepairSpace OrdinaryBFSIndexedRepair OrdinaryBFSMeteredRepair OrdinaryBFSDeletionLoop
open OrdinaryBFSDeletionControl OrdinaryBFSBoundaryEdits
open OrdinaryBFSDeletionCleanupCharge OrdinaryBFSVirtualTreeStorage OrdinaryBFSCertificateCounts
variable {α : Type} [DecidableEq α]

def TreeDeletionPhases (r x y : α) (start : Snapshot α) (vertices : List α) (out : MeteredReturn α) : Prop :=
    let n := vertices.length
    let c := start.cert
    let edited := (edit false start.graph x y).1
    let rows := rowsOf edited.predecessor
    let m := (outgoing vertices (rowsOf edited.successor)).length
    let cached := fromState c.view 1
    ∃ prescan sweep charge scan endpointsScan result,
      prepareMetered c.view r c.tree c.sizes c.ends cached x y rows = some (.repair prescan sweep charge) ∧
      PrescanRecords c.view r c.tree c.sizes y rows n m edited cached c.ends c.view.order.length
        ⟨OrdinaryBFSIndexedCandidateRows.empty,fun _ => false,fun _ => false,[]⟩ [(x,y)] ∧
      DeletionRecords edited prescan.data.1.table n m (OwnedChildLists.append c.tree.children r y).1 c.tree.roots
        cached c.ends prescan.data.1.reverseLog.length 0 ∧
      repairMetered r prescan.data.1.monitor prescan.data.1.table (remaining sweep+1) sweep = some result ∧
      RepairRecords r scan edited prescan n m (remaining sweep+1) sweep result.1.1 ∧
      prescan.data.1.monitor = endpointsScan.monitor ∧
      RepairWindows r endpointsScan prescan.data.1.table n (remaining sweep+1) sweep ∧
      Resident edited prescan n m ∧ (sealIndexed result.1.1).1.size ≤ n ∧
      CleanupRecords r edited prescan.data.1.table (sealIndexed result.1.1).1 n m prescan.data.1.reverseLog result.1.1.body
        (cleanupMetered r prescan.data.1.reverseLog result.1.1.body).body ∧
      out.value = .repaired (cleanupMetered r prescan.data.1.reverseLog result.1.1.body).body (sealIndexed result.1.1).1

theorem tree_deletion_records (E : α → α → Bool) (r x y : α)
    (start : Snapshot α) (initial : Maintains E r start) (cut : start.cert.view.parent y = some x)
    (vertices : List α) (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup) :
    let n := vertices.length
    let c := start.cert
    let edited := (edit false start.graph x y).1
    let rows := rowsOf edited.predecessor
    let oldArcs := (outgoing vertices (rowsOf start.graph.successor)).length
    ∃ after out,
      CutFits vertices start ∧ EditFits false start.graph x y n oldArcs ∧
      after.graph = edited ∧ deleteMetered c.view r c.tree c.sizes c.ends (fromState c.view 1) x y rows = some out ∧
      TreeDeletionPhases r x y start vertices out ∧
      Published r c after.cert out.value ∧ Evaluates r (n+1) (operation false edited x y) c after.cert ∧
      Maintains (Dynamic.update false E x y) r after ∧ CutFits vertices after := by
  let n := vertices.length
  let c := start.cert
  let cached := fromState c.view 1
  let edited := (edit false start.graph x y).1
  let rows := rowsOf edited.predecessor
  let m := (outgoing vertices (rowsOf edited.successor)).length
  let oldArcs := (outgoing vertices (rowsOf start.graph.successor)).length
  obtain ⟨after,out,prescan,sweep,charge,scan,endpointsScan,result,before,_,_,same,ran,prepared,phases,
    detaches,repair,owners,monitor,windows,resident,sealed,cleanup,shape,published,evaluated,maintains,afterFit⟩ :=
    indexed_tree_deletion_lifetime E r x y start initial cut vertices all unique
  have originalNumbered : c.view.order.length ≤ n := initial.valid.view.view.bfs.2.1.length_le_of_subset (fun v _ => all v)
  have ends : c.ends.size ≤ n := Nat.le_trans (boundaries_le_order E r c initial.valid) originalNumbered
  have fixed : PrescanResident edited c.tree cached c.ends n m :=
    ⟨resident.successor,resident.predecessor,tree_address_bound r c.tree vertices all initial.sparse,originalNumbered,
      originalNumbered,ends⟩
  have atPrescan := prescan_records c.view r c.tree c.sizes y rows n m edited cached c.ends fixed _ _ _ phases
  have duringDetach := joint_records edited prescan.data.1.table n m resident.successor resident.predecessor resident.candidates
    _ _ detaches cached originalNumbered originalNumbered c.ends ends _ 0 resident.log (Nat.zero_le _)
  have afterRepair := cleanup_records r edited prescan.data.1.table (sealIndexed result.1.1).1 n m
    resident.successor resident.predecessor resident.candidates sealed _ _ _ cleanup
  have repaired := repair_records r scan edited prescan n m _ sweep result.1.1 resident owners
  have graph : EditFits false start.graph x y n oldArcs :=
    edit_peak false E start.graph _ _ initial.graph vertices all unique x y
  exact ⟨after,out,before,graph,same,ran,
    ⟨prescan,sweep,charge,scan,endpointsScan,result,prepared,atPrescan,duringDetach,repair,repaired,
      monitor,windows,resident,sealed,afterRepair,shape⟩,published,evaluated,maintains,afterFit⟩

end DynamicLexBFS.OrdinaryBFSDeletionLifetimeRecords
