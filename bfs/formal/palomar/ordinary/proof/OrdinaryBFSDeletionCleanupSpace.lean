module
public import OrdinaryBFSPrescanPhaseSpace

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. The reverse log is traversed by a
cursor. At each cleanup state the two numbering occupancies are
monotone, and the link heaps retain their sparse supports. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionCleanupSpace
open OrdinaryBFSState OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionCleanupRun
open OrdinaryBFSDeletionCleanupCharge OrdinaryBFSDeletionLinkStorage OrdinaryBFSDeletionCost
open OrdinaryBFSNumberingCapacity OrdinaryBFSNumberingSweep OrdinaryBFSVirtualTreeStorage
open OrdinaryBFSDeletionCleanupNumbers
open OrdinaryBFSDeletionCleanupEntry OrdinaryBFSDeletionLoop OrdinaryBFSDeletionStoppedView
open OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionControl OrdinaryBFSDeletionScan
open OrdinaryBFSDeletionEntry OrdinaryBFSInsertionLabels OrdinaryBFSBoundaryEdits
open OrdinaryBFSIndexedRepair OrdinaryBFSMeteredRepair
open OrdinaryBFSDeletionRepairSpace OrdinaryBFSRepairOwnerSpace
open OrdinaryBFSPrescanPhaseSpace
open OrdinaryBFSMixedStep OrdinaryBFSGraphStep OrdinaryBFSGraphEdit OrdinaryBFSAdjacencyStorage
variable {α : Type} [DecidableEq α]

def CleanupFits (n : Nat) (log : List α) (s : Body α) : Prop :=
  Fits s.tree.children s.tree.roots (4*n) ∧
    s.numbering.indexSize ≤ n ∧ s.numbering.readSize ≤ n ∧ log.length ≤ n

inductive CleanupStates (r : α) (n : Nat) : List α → Body α → Body α → Prop where
  | stop {s} : CleanupFits n [] s → CleanupStates r n [] s s
  | keep {v rest s final}
      (before : CleanupFits n (v::rest) s)
      (flag : s.unreachable v = false)
      (tail : CleanupStates r n rest s final) :
      CleanupStates r n (v::rest) s final
  | drop {v rest s final}
      (before : CleanupFits n (v::rest) s)
      (flag : s.unreachable v = true)
      (detaching : Fits (OwnedChildLists.append s.tree.children r v).1 s.tree.roots (4*n+1))
      (tail : CleanupStates r n rest (eraseCounted r s v).1 final) :
      CleanupStates r n (v::rest) s final

theorem cleanup_states (r : α) (old : State α) (done log : List α) (s : Body α)
    (state : Residue r old done (log.filter s.unreachable) s) (root : r ∈ done)
    (keep : ∀ v ∈ done, s.unreachable v = false)
    (order : log.Pairwise (fun u v => old.level v ≤ old.level u)) (unique : log.Nodup)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (tree : TreeSupport r s.tree) (forward : s.numbering.indexSize ≤ vertices.length)
    (reverse : s.numbering.readSize ≤ vertices.length) (fits : log.length ≤ vertices.length) :
    CleanupStates r vertices.length log s (cleanupMetered r log s).body := by
  induction log generalizing s with
  | nil =>
    exact .stop ⟨tree_address_bound r s.tree vertices allVertices tree,forward,reverse,fits⟩
  | cons v rest ih =>
    have before : CleanupFits vertices.length (v::rest) s :=
      ⟨tree_address_bound r s.tree vertices allVertices tree,forward,reverse,fits⟩
    have levels := List.pairwise_cons.mp order
    have tail := List.nodup_cons.mp unique
    have restFits : rest.length ≤ vertices.length := by simp at fits; omega
    cases flag : s.unreachable v with
    | false =>
      have residual : Residue r old done (rest.filter s.unreachable) s := by simpa [flag] using state
      have after := ih s residual keep levels.2 tail.2 tree forward reverse restFits
      simpa only [cleanupMetered,flag,Bool.false_eq_true,ite_false] using CleanupStates.keep before flag after
    | true =>
      have residual : Residue r old done (v :: rest.filter s.unreachable) s := by simpa [flag] using state
      have gone : v ∉ done := by
        intro inside
        have contradiction := keep v inside
        rw [flag] at contradiction
        cases contradiction
      have deadUnique : (v :: rest.filter s.unreachable).Nodup :=
        List.nodup_cons.mpr ⟨fun inside => tail.1 (List.mem_filter.mp inside).1,tail.2.filter _⟩
      have current := (erase_preserves r v old done (rest.filter s.unreachable) s residual root gone
        (fun w inside => levels.1 w (List.mem_filter.mp inside).1) deadUnique).1
      have supported := erase_supported r s v residual.ready.model (fun eq => gone (eq ▸ root)) tree
      have caps := pop_capacity s.numbering v
      have nextForward : (erase r s v).numbering.indexSize ≤ vertices.length := Nat.le_trans caps.1 forward
      have nextReverse : (erase r s v).numbering.readSize ≤ vertices.length := Nat.le_trans caps.2 reverse
      have detaching := detach_peak r s.tree v residual.ready.model tree vertices allVertices
      have after := ih (erase r s v) current keep levels.2 tail.2 supported nextForward nextReverse restFits
      change CleanupStates r vertices.length rest (eraseCounted r s v).1
        (cleanupMetered r rest (eraseCounted r s v).1).body at after
      simpa only [cleanupMetered,flag,ite_true] using CleanupStates.drop before flag detaching after

omit [DecidableEq α] in
theorem seal_fits (final : Final α) (done : List α)
    (endpoints : ∀ k, (sealIndexed final).1[k]? = LevelEnds.endpoint (done.map (storedLevel final.body.tree)) k) :
    (sealIndexed final).1.size ≤ done.length := by
  let ends := (sealIndexed final).1
  let labels := done.map (storedLevel final.body.tree)
  have kept : List.range ends.size ⊆ labels := by
    intro k present
    have inside : k < ends.size := List.mem_range.mp present
    by_cases found : k ∈ labels
    · exact found
    · have none := (LevelEnds.at_none labels k).mpr found
      have occupied : ends[k]? = some ends[k] := Array.getElem?_eq_getElem inside
      rw [show ends[k]? = LevelEnds.endpoint labels k from endpoints k,none] at occupied
      cases occupied
  simpa only [ends,labels,List.length_range,List.length_map] using List.nodup_range.length_le_of_subset kept

theorem stopped_cleanup_space (E : α → α → Bool) (r x y : α) (c : Certificate α)
    (valid : ValidCertificate E r c) (cut : c.view.parent y = some x)
    (pred : α → List α) (edges : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (scan : Scan α) (scanned : linkedScan c.view r c.tree c.sizes x y pred = some scan)
    (write : Nat) (final : Final α) (done : List α) (depth : Nat)
    (stopped : StoppedInvariant (Dynamic.update false E x y) r y c.view c.tree scan
      (fromState c.view write) final done depth)
    (sparse : TreeSupport r final.body.tree) (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (log : scan.reverseLog.length ≤ vertices.length) :
    (sealIndexed final).1.size ≤ vertices.length ∧
      CleanupStates r vertices.length scan.reverseLog final.body (cleanupMetered r scan.reverseLog final.body).body := by
  have published := (stopped_view _ r y c.view c.tree scan (fromState c.view write) final done depth stopped).2.2
  have sealed := seal_fits final done (fun k => by rw [seal_value]; exact published k)
  have doneFits := stopped.numbered.unique.length_le_of_subset (fun v _ => allVertices v)
  obtain ⟨seed,root,keep,unique,order⟩ := terminal_cleanup_conditions E r x y c.view valid.view c.tree valid.linked
    c.sizes valid.cached pred edges cut scan scanned write final done depth stopped
  obtain ⟨forward,reverse,_⟩ := prefix_capacity E r c.view valid.view write final.body.numbering done vertices
    stopped.numbered allVertices
  exact ⟨Nat.le_trans sealed doneFits,
    cleanup_states r c.view done scan.reverseLog final.body seed root keep order unique vertices allVertices
      sparse forward reverse log⟩

theorem indexed_deletion_through_cleanup (E : α → α → Bool) (r x y : α)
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
      PrescanPhases c.view r c.tree c.sizes y reverse vertices.length m c.view.order.length
        ⟨OrdinaryBFSIndexedCandidateRows.empty,fun _ => false,fun _ => false,[]⟩ [(x,y)] ∧
      Fits (OwnedChildLists.append c.tree.children r y).1 c.tree.roots (4*vertices.length+1) ∧
      repairMetered r prescan.data.1.monitor prescan.data.1.table (remaining sweep+1) sweep = some result ∧
      RepairOwners r scan prescan.data.1.table vertices.length (remaining sweep+1) sweep result.1.1 ∧
      Resident edited prescan vertices.length m ∧
      (sealIndexed result.1.1).1.size ≤ vertices.length ∧
      CleanupStates r vertices.length prescan.data.1.reverseLog result.1.1.body
        (cleanupMetered r prescan.data.1.reverseLog result.1.1.body).body ∧
      out.value = .repaired (cleanupMetered r prescan.data.1.reverseLog result.1.1.body).body
        (sealIndexed result.1.1).1 := by
  let edited := (edit false graph x y).1
  let reverse := rowsOf edited.predecessor
  have actual := (edit_correct false E graph succ pred stored x y).1
  have row := (rows_exact (Dynamic.update false E x y) edited _ _ actual).2
  have edges (b a : α) : a ∈ reverse b ↔ Dynamic.update false E x y a b = true := by
    unfold reverse
    rw [row]
    exact actual.predecessor a b
  obtain ⟨out,prescan,sweep,charge,scan,result,ran,prepared,_,repaired,owners,resident,detachment,support,sameLog,scanned,
    write,done,depth,stopped⟩ := metered_deletion_repair_space E r x y graph succ pred stored c valid sparse cut
      vertices allVertices distinct
  have log : scan.reverseLog.length ≤ vertices.length := by rw [←sameLog]; exact resident.log
  obtain ⟨sealed,cleanup⟩ := stopped_cleanup_space E r x y c valid cut reverse edges scan scanned write result.1.1
    done depth stopped support vertices allVertices log
  have same : out.value = .repaired (cleanupMetered r prescan.data.1.reverseLog result.1.1.body).body
      (sealIndexed result.1.1).1 := by
    simp [deleteMetered,prepared,repaired] at ran
    rw [←ran]
  rw [←sameLog] at cleanup
  obtain ⟨seed,empty,phases⟩ := graph_prescan_phases E r x y c valid cut graph succ pred stored
    vertices allVertices distinct
  refine ⟨out,prescan,sweep,charge,scan,result,ran,prepared,?_,detachment,repaired,owners,resident,sealed,cleanup,same⟩
  simpa only [empty] using phases

end DynamicLexBFS.OrdinaryBFSDeletionCleanupSpace
