module
public import OrdinaryBFSRepairOwnerSpace

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. The outgoing, incoming and candidate
indexes and the reverse log stay live across repair. The peak counts
their supports jointly with the actual owner buffers, numbering and
boundary array in the word-RAM model. A link address stores two pointers. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionRepairSpace
open OrdinaryBFSState OrdinaryBFSMixedStep OrdinaryBFSFirstLayerTree OrdinaryBFSNumberingSweep
open OrdinaryBFSGraphEdit OrdinaryBFSGraphStep OrdinaryBFSAdjacencyEdit OrdinaryBFSAdjacencyStorage
open OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionControl OrdinaryBFSDeletionScan
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionLoop
open OrdinaryBFSIndexedCandidateRows OrdinaryBFSIndexedDispatch OrdinaryBFSIndexedRepair
open OrdinaryBFSRepairOwnerSpace OrdinaryBFSRepairOwnerCapacity OrdinaryBFSDeletionCost
open OrdinaryBFSMeteredRepair OrdinaryBFSMeteredPrescan OrdinaryBFSPrescanStorage
open OrdinaryBFSVirtualTreeStorage OrdinaryBFSChildFamilyStorage
variable {α : Type} [DecidableEq α]

structure Keys (α : Type) where
  links : List (OwnedChildLists.Address α)
  pairs : List (α × α)

def Covers (s : Index α) (keys : Keys α) : Prop :=
  DefaultOutside s.links keys.links ∧ (∀ p v, (p,v) ∉ keys.pairs → s.seen (p,v) = false)

def Keys.size (keys : Keys α) : Nat :=
  keys.links.length+keys.pairs.length

structure Resident (graph : GraphIndex α) (prescan : MeteredScan α) (n m : Nat) : Prop where
  successor : TableFits graph.successor n m
  predecessor : TableFits graph.predecessor n m
  candidates : TableFits prescan.data.1.table n m
  log : prescan.data.1.reverseLog.length ≤ n

omit [DecidableEq α] in
theorem resident_slots (graph : GraphIndex α) (prescan : MeteredScan α) (n m : Nat)
    (resident : Resident graph prescan n m) :
    ∃ forward backward candidates : Keys α,
      Covers graph.successor forward ∧ Covers graph.predecessor backward ∧
      Covers prescan.data.1.table candidates ∧
      forward.size+backward.size+candidates.size+prescan.data.1.reverseLog.length ≤ 4*n+6*m := by
  obtain ⟨f,fp,fc,fs,fl,fn⟩ := resident.successor
  obtain ⟨b,bp,bc,bs,bl,bn⟩ := resident.predecessor
  obtain ⟨c,cp,cc,cs,cl,cn⟩ := resident.candidates
  have log := resident.log
  exact ⟨⟨f,fp⟩,⟨b,bp⟩,⟨c,cp⟩,⟨fc,fs⟩,⟨bc,bs⟩,⟨cc,cs⟩,by simp only [Keys.size]; omega⟩

/-- Reserve one record per vertex for the size table of each of the
three indexes, each of the four tree metadata tables, the tree child
counts, and the four repair flag tables (including the prescan flags
if they coexist with the current flags). -/
def vertexTableSlots (n : Nat) : Nat := 3*n+4*n+n+4*n

theorem simultaneous_owner_peak (graph : GraphIndex α) (prescan : MeteredScan α) (n m : Nat)
    (resident : Resident graph prescan n m)
    (r owner : α) (level : Nat) (scan : Scan α) (saved : Nat) (s : Body α) (ends : Array Nat)
    (array : ends.size ≤ n) (block : (Result α × RowWork) × Nat)
    (peak : OwnerPeak r owner level scan prescan.data.1.table n saved s block) :
    ∃ (forward backward candidates : Keys α)
      (childLinks rootLinks : List (OwnedChildLists.Address α)) (oldRow queuedRow : List α),
      Covers graph.successor forward ∧ Covers graph.predecessor backward ∧
      Covers prescan.data.1.table candidates ∧
      DefaultOutside s.tree.children childLinks ∧ DefaultOutside s.tree.roots rootLinks ∧
      OrdinaryBFSIndexedCandidateRows.readLinks (OrdinaryBFSDeletionLinkedScan.childHeap r s.tree owner)
        owner (s.sizes owner) (OwnedChildLists.sentinel owner) = some (oldRow,oldRow.length+1) ∧
      read prescan.data.1.table owner = some (queuedRow,queuedRow.length+2) ∧
      let kept := OrdinaryBFSDeletionArmCharge.runArmCounted
        (OrdinaryBFSDeletionArmCharge.childCounted r owner level scan.monitor) s oldRow
      let offered := OrdinaryBFSDeletionArmCharge.runArmCounted
        (OrdinaryBFSDeletionArmCharge.offerCounted r owner level) kept.1.body queuedRow
      block.1.1.written = (OrdinaryBFSListCharge.mapOnto id kept.1.written offered.1.written).1 ∧
      forward.size+backward.size+candidates.size+prescan.data.1.reverseLog.length+
        childLinks.length+rootLinks.length+s.numbering.indexSize+s.numbering.readSize+ends.size+
        saved+bufferSize oldRow queuedRow kept.1.written offered.1.written+vertexTableSlots n ≤ 29*n+6*m := by
  obtain ⟨forward,backward,candidates,forwardCover,backwardCover,candidateCover,support⟩ :=
    resident_slots graph prescan n m resident
  obtain ⟨childLinks,rootLinks,oldRow,queuedRow,childCover,rootCover,firstRead,secondRead,joined,budget,_⟩ := peak
  refine ⟨forward,backward,candidates,childLinks,rootLinks,oldRow,queuedRow,forwardCover,backwardCover,
    candidateCover,childCover,rootCover,firstRead,secondRead,joined,?_⟩
  simp only [vertexTableSlots]
  omega

theorem metered_deletion_repair_space (E : α → α → Bool) (r x y : α)
    (graph : GraphIndex α) (succ pred : α → List α) (stored : Stores graph E succ pred)
    (c : Certificate α) (valid : ValidCertificate E r c) (sparse : TreeSupport r c.tree)
    (cut : c.view.parent y = some x)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) (distinct : vertices.Nodup) :
    let edited := (edit false graph x y).1
    let reverse := rowsOf edited.predecessor
    let m := (outgoing vertices (rowsOf edited.successor)).length
    ∃ out prescan sweep charge scan result,
      deleteMetered c.view r c.tree c.sizes c.ends (fromState c.view 1) x y reverse = some out ∧
      prepareMetered c.view r c.tree c.sizes c.ends (fromState c.view 1) x y reverse =
        some (.repair prescan sweep charge) ∧
      prescan.data.1.monitor = scan.monitor ∧
      repairMetered r prescan.data.1.monitor prescan.data.1.table (remaining sweep+1) sweep = some result ∧
      RepairOwners r scan prescan.data.1.table vertices.length (remaining sweep+1) sweep result.1.1 ∧
      Resident edited prescan vertices.length m ∧
      Fits (OwnedChildLists.append c.tree.children r y).1 c.tree.roots (4*vertices.length+1) ∧
      TreeSupport r result.1.1.body.tree ∧
      prescan.data.1.reverseLog = scan.reverseLog ∧
      linkedScan c.view r c.tree c.sizes x y reverse = some scan ∧
      ∃ write done depth, StoppedInvariant (Dynamic.update false E x y) r y c.view c.tree scan
        (fromState c.view write) result.1.1 done depth := by
  let G := Dynamic.update false E x y
  let edited := (edit false graph x y).1
  let S := rowsOf edited.successor
  let P := rowsOf edited.predecessor
  let m := (outgoing vertices S).length
  have revised := (edit_correct false E graph succ pred stored x y).1
  have h : Stores edited G S P := by
    obtain ⟨forward,reverse⟩ := rows_exact G edited _ _ revised
    change Stores edited G (rowsOf edited.successor) (rowsOf edited.predecessor)
    rw [forward,reverse]
    exact revised
  have edges (b a : α) : a ∈ P b ↔ G a b = true := h.predecessor a b
  let cached := fromState c.view 1
  obtain ⟨out,_,ran,_⟩ := delete_cost_tree E r x y c.view valid.view c.tree valid.linked c.sizes valid.cached
    c.ends valid.endpoints cached rfl P edges cut
  obtain ⟨prescan,sweep,charge,scan,result,metered,prepared,monitor,represented,repaired,owners,links,
      sameLog,scanned,terminal⟩ :=
    prepared_owner_space E r x y c valid sparse cut P edges vertices allVertices out ran
  obtain ⟨scan',rows,keys,recorded,_,supportedPairs,seen,boundedKeys,sparseKeys,_,log⟩ :=
    metered_table_bound E r x y c.view valid.view c.tree valid.linked c.sizes valid.cached cut S P h.successor edges
      vertices allVertices distinct
  have same := Option.some.inj (recorded.symm.trans metered)
  subst scan'
  have forwardUnique := OwnedChildMove.row_nodup _ S h.forward.rows_linked
  have backwardUnique := OwnedChildMove.row_nodup _ P h.reverse.rows_linked
  have matchCounts := (adjacency_entries G vertices S P allVertices distinct h.successor h.predecessor
    forwardUnique backwardUnique).2.2.2
  have backwardCount : (outgoing vertices P).length ≤ m := by
    rw [mirrored_size]
    dsimp [m]
    omega
  have resident : Resident edited prescan vertices.length m :=
    ⟨fit_table _ S h.forward h.forwardSupport vertices allVertices distinct _ (Nat.le_refl _),
      fit_table _ P h.reverse h.reverseSupport vertices allVertices distinct _ backwardCount,
      ⟨keys,outgoing vertices rows,supportedPairs,seen,sparseKeys,boundedKeys⟩,log⟩
  exact ⟨out,prescan,sweep,charge,scan,result,ran,prepared,monitor,repaired,owners,resident,
    detach_peak r c.tree y valid.linked.model sparse vertices allVertices,links,sameLog,scanned,terminal⟩

end DynamicLexBFS.OrdinaryBFSDeletionRepairSpace
