module
public import OrdinaryBFSDeletionCleanupSpace
public import OrdinaryBFSGraphHistory

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. At the return boundary of the indexed
deletion, the graph and certificate retain the edited adjacency, the tree,
the numbering, and the sealed boundaries. The candidate index, reverse
log, and repair flags belong to the deletion call. The linear list `order`
is the correctness witness for the stored inverse numbering. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionPublication
open OrdinaryBFSMixedStep OrdinaryBFSGraphEdit OrdinaryBFSGraphStep OrdinaryBFSGraphHistory
open OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionCertificate OrdinaryBFSDeletionCost
open OrdinaryBFSNumberingSweep OrdinaryBFSVirtualTreeStorage
open OrdinaryBFSIndexedRepair OrdinaryBFSMeteredRepair OrdinaryBFSRepairWindowCapacity
open OrdinaryBFSDeletionControl OrdinaryBFSDeletionEntry OrdinaryBFSBoundaryEdits
open OrdinaryBFSRepairOwnerSpace OrdinaryBFSDeletionRepairSpace OrdinaryBFSDeletionCleanupSpace
open OrdinaryBFSPrescanPhaseSpace OrdinaryBFSAdjacencyStorage
variable {α : Type} [DecidableEq α]

def publish (r : α) (body : Body α) (ends : Array Nat) (order : List α) : Certificate α :=
  ⟨OrdinaryBFSDeletionCertificate.representedState r body ends order,body.tree,body.sizes,ends⟩

theorem publish_flags (r : α) (body : Body α) (ends : Array Nat) (order : List α)
    (excluded unreachable : α → Bool) :
    publish r {body with excluded := excluded, unreachable := unreachable} ends order =
      publish r body ends order := rfl

def Published (r : α) (before after : Certificate α) : OrdinaryBFSDeletionUpdate.Returned α → Prop
  | .unchanged => after = before
  | .repaired body ends => ∃ order,
      after = publish r {body with excluded := fun _ => false, unreachable := fun _ => false} ends order ∧
      ∀ i, 0 < i → body.numbering.read i = order[i-1]?

theorem indexed_deletion_publishes (E : α → α → Bool) (r x y : α)
    (start : Snapshot α) (initial : Maintains E r start)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) (distinct : vertices.Nodup) :
    let edited := (edit false start.graph x y).1
    let c := start.cert
    ∃ after out,
      after.graph = edited ∧
      deleteMetered c.view r c.tree c.sizes c.ends (fromState c.view 1) x y (rowsOf edited.predecessor) = some out ∧
      Evaluates r (vertices.length+1) (operation false edited x y) c after.cert ∧
      Published r c after.cert out.value ∧
      Maintains (Dynamic.update false E x y) r after ∧ CutFits vertices after := by
  let edited := (edit false start.graph x y).1
  let c := start.cert
  let pred := rowsOf edited.predecessor
  let G := Dynamic.update false E x y
  have graph := (edit_correct false E start.graph _ _ initial.graph x y).1
  have replaced := (rows_exact G edited _ _ graph).2
  have exactPred (b a : α) : a ∈ pred b ↔ G a b = true := by
    change a ∈ rowsOf edited.predecessor b ↔ _
    rw [replaced]
    exact graph.predecessor a b
  obtain ⟨out,metered,plain,_,_⟩ := delete_full_work E r x y c.view initial.valid.view c.tree initial.valid.linked
    c.sizes initial.valid.cached c.ends initial.valid.endpoints (fromState c.view 1) rfl pred exactPred
  rcases OrdinaryBFSDeletionUpdate.delete_correct E r x y c.view initial.valid.view c.tree initial.valid.linked
    c.sizes initial.valid.cached c.ends initial.valid.endpoints pred exactPred with
    ⟨idle,view,linked⟩ | ⟨body,ends,order,repaired,view,linked,cached,read⟩
  · let after : Snapshot α := ⟨edited,c⟩
    have valid : Maintains G r after :=
      ⟨exact_of_stores _ _ _ _ graph,⟨view,linked,initial.valid.cached,initial.valid.endpoints⟩,initial.sparse⟩
    have ran : Evaluates r (vertices.length+1) (operation false edited x y) c after.cert :=
      Or.inl ⟨idle,rfl⟩
    refine ⟨after,out,rfl,metered,ran,?_,valid,persistent_fit _ r vertices allVertices distinct after valid⟩
    rw [Option.some.inj (plain.symm.trans idle)]
    exact rfl
  · let after : Snapshot α := ⟨edited,publish r body ends order⟩
    have ran : Evaluates r (vertices.length+1) (operation false edited x y) c after.cert :=
      Or.inr ⟨body,ends,order,repaired,rfl⟩
    have sparse := OrdinaryBFSMixedLinkStorage.evaluates_supported E r vertices (vertices.length+1)
      (operation false edited x y) c after.cert initial.valid exactPred ran initial.sparse
    have valid : Maintains G r after :=
      ⟨exact_of_stores _ _ _ _ graph,⟨view,linked,cached,fun _ => rfl⟩,sparse⟩
    refine ⟨after,out,rfl,metered,ran,?_,valid,persistent_fit _ r vertices allVertices distinct after valid⟩
    rw [Option.some.inj (plain.symm.trans repaired)]
    exact ⟨order,(publish_flags r body ends order _ _).symm,read⟩

theorem indexed_tree_deletion_lifetime (E : α → α → Bool) (r x y : α)
    (start : Snapshot α) (initial : Maintains E r start) (cut : start.cert.view.parent y = some x)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) (distinct : vertices.Nodup) :
    let n := vertices.length
    let c := start.cert
    let mid := (writeForward false start.graph x y).1
    let edited := (edit false start.graph x y).1
    let rows := rowsOf edited.predecessor
    let beforeArcs := (outgoing vertices (rowsOf start.graph.successor)).length
    let afterArcs := (outgoing vertices (rowsOf edited.successor)).length
    ∃ after out prescan sweep charge scan endpointsScan result,
      CutFits vertices start ∧
      TableFits mid.successor n (beforeArcs+1) ∧ TableFits mid.predecessor n beforeArcs ∧
      after.graph = edited ∧
      deleteMetered c.view r c.tree c.sizes c.ends (fromState c.view 1) x y rows = some out ∧
      prepareMetered c.view r c.tree c.sizes c.ends (fromState c.view 1) x y rows =
        some (.repair prescan sweep charge) ∧
      PrescanPhases c.view r c.tree c.sizes y rows n afterArcs c.view.order.length
        ⟨OrdinaryBFSIndexedCandidateRows.empty,fun _ => false,fun _ => false,[]⟩ [(x,y)] ∧
      Fits (OwnedChildLists.append c.tree.children r y).1 c.tree.roots (4*n+1) ∧
      repairMetered r prescan.data.1.monitor prescan.data.1.table (remaining sweep+1) sweep = some result ∧
      RepairOwners r scan prescan.data.1.table n (remaining sweep+1) sweep result.1.1 ∧
      prescan.data.1.monitor = endpointsScan.monitor ∧
      RepairWindows r endpointsScan prescan.data.1.table n (remaining sweep+1) sweep ∧
      Resident edited prescan n afterArcs ∧ (sealIndexed result.1.1).1.size ≤ n ∧
      CleanupStates r n prescan.data.1.reverseLog result.1.1.body
        (cleanupMetered r prescan.data.1.reverseLog result.1.1.body).body ∧
      out.value = .repaired (cleanupMetered r prescan.data.1.reverseLog result.1.1.body).body
        (sealIndexed result.1.1).1 ∧
      Published r c after.cert out.value ∧
      Evaluates r (n+1) (operation false edited x y) c after.cert ∧
      Maintains (Dynamic.update false E x y) r after ∧ CutFits vertices after := by
  let succ := rowsOf start.graph.successor
  let pred := rowsOf start.graph.predecessor
  obtain ⟨_,_,forward,backward,_⟩ := edit_peak false E start.graph succ pred initial.graph
    vertices allVertices distinct x y
  obtain ⟨out,prescan,sweep,charge,scan,result,ran,prepared,phases,detach,runs,owners,resident,sealed,cleanup,returned⟩ :=
    indexed_deletion_through_cleanup E r x y start.graph succ pred initial.graph start.cert initial.valid
      initial.sparse cut vertices allVertices distinct
  obtain ⟨out',prescan',sweep',charge',endpointsScan,ran',prepared',monitor,_,windows⟩ :=
    indexed_graph_delete_windows E r x y start.graph succ pred initial.graph start.cert initial.valid
      cut vertices allVertices
  have sameEntry := Option.some.inj (prepared'.symm.trans prepared)
  cases sameEntry
  obtain ⟨after,actual,stored,actualRan,evaluated,published,maintains,finalFits⟩ :=
    indexed_deletion_publishes E r x y start initial vertices allVertices distinct
  have sameReturn := Option.some.inj (actualRan.symm.trans ran)
  subst actual
  exact ⟨after,out,prescan,sweep,charge,scan,endpointsScan,result,
    persistent_fit E r vertices allVertices distinct start initial,forward,backward,
    stored,ran,prepared,phases,detach,runs,owners,monitor,windows,resident,sealed,cleanup,returned,
    published,evaluated,maintains,finalFits⟩

end DynamicLexBFS.OrdinaryBFSDeletionPublication
