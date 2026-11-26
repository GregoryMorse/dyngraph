module
public import OrdinaryBFSInsertionGraphRecords
public import OrdinaryBFSUpdateAccounting

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and BFS:revised:accounting. Select the same metered return
in the numerical storage trace and the certificate publication theorem.
The earlier graph edit has its original, half-edited, and fully edited
adjacency occupancy witnesses. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionLifetime
open OrdinaryBFSInsertionGraphRecords OrdinaryBFSInsertionQueueSpace OrdinaryBFSInsertionCost
open OrdinaryBFSGraphEdit OrdinaryBFSGraphStep OrdinaryBFSGraphHistory OrdinaryBFSAdjacencyStorage
open OrdinaryBFSIndexedActiveInsertion OrdinaryBFSIndexedInsertionSuffix OrdinaryBFSIndexedInsertionQueues
open OrdinaryBFSNumberingSweep OrdinaryBFSMixedStep OrdinaryBFSDeletionCost OrdinaryBFSUpdateAccounting
variable {α : Type} [DecidableEq α]

def EditFits (insert : Bool) (graph : GraphIndex α) (x y : α) (n m : Nat) : Prop :=
  let mid := (writeForward insert graph x y).1
  let next := (edit insert graph x y).1
  TableFits graph.successor n m ∧ TableFits graph.predecessor n m ∧
    TableFits mid.successor n (m+1) ∧ TableFits mid.predecessor n m ∧
    TableFits next.successor n (m+1) ∧ TableFits next.predecessor n (m+1)

def InsertionLifetime (r x y : α) (start : Snapshot α) (vertices : List α) (result : InsertWork α) : Prop :=
  let edited := (edit true start.graph x y).1
  let rows := rowsOf edited.successor
  let n := vertices.length
  let m := (outgoing vertices rows).length
  let fuel := n+1
  let c := start.cert
  let cached := fromState c.view 1
  match result with
  | .unchanged units => units = 16
  | .repaired out => ∃ target active work,
      activeIndexed rows r c.tree cached c.sizes c.ends x y target fuel = some active ∧
      ActiveRecords rows r x y c target fuel n m edited active ∧
      insertIndexed rows r c.tree cached c.sizes c.ends x y fuel = some (.repaired work) ∧
      work.run.body = active.run.body ∧ work.exit = active.exit ∧ out = releaseScratch work ∧ ReleaseFits n work ∧
      Closed out.run.body.queues

theorem insertion_lifetime (E : α → α → Bool) (r x y : α) (start : Snapshot α)
    (initial : Maintains E r start) (vertices : List α) (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup) :
    let graph := edit true start.graph x y
    let op := operation true graph.1 x y
    let n := vertices.length
    let m := (outgoing vertices (rowsOf start.graph.successor)).length
    ∃ after counts units result,
      CutFits vertices start ∧ EditFits true start.graph x y n m ∧
      after.graph = graph.1 ∧ Evaluates r (n+1) op start.cert after.cert ∧
      Metered r (n+1) op start.cert after.cert counts units ∧ Maintains (Dynamic.update true E x y) r after ∧
      CutFits vertices after ∧ graph.2+units ≤ 4116*counts.volume ∧
      insertMetered (rowsOf graph.1.successor) r start.cert.tree (fromState start.cert.view 1)
        start.cert.sizes start.cert.ends x y (n+1) = some result ∧ InsertionLifetime r x y start vertices result := by
  let graph := edit true start.graph x y
  let rows := rowsOf graph.1.successor
  let n := vertices.length
  let m := (outgoing vertices (rowsOf start.graph.successor)).length
  let fuel := n+1
  let c := start.cert
  let cached := fromState c.view 1
  obtain ⟨after,counts,units,same,evaluates,metered,maintains,budget⟩ :=
    indexed_update_accounting E r vertices all start initial true x y
  have gen := metered
  change Metered r fuel (.add x y rows) c after.cert counts units at gen
  obtain ⟨result,_,computed,_⟩ := gen
  have observed := indexed_insert_records E r x y start.graph _ _ initial.graph c initial.valid initial.sparse vertices all unique
  have graphs : EditFits true start.graph x y n m := edit_peak true E start.graph _ _ initial.graph vertices all unique x y
  refine ⟨after,counts,units,result,persistent_fit E r vertices all unique start initial,graphs,same,evaluates,metered,maintains,
    persistent_fit _ r vertices all unique after maintains,budget,computed,?_⟩
  rcases observed with unchanged | ⟨target,active,work,ran,trace,raw,body,exit,released,fit,closed⟩
  · have exactRun : insertMetered rows r c.tree cached c.sizes c.ends x y fuel = some (.unchanged 16) := unchanged
    rw [← Option.some.inj (exactRun.symm.trans computed)]
    exact rfl
  · have exactRun : insertMetered rows r c.tree cached c.sizes c.ends x y fuel = some (.repaired (releaseScratch work)) := released
    rw [← Option.some.inj (exactRun.symm.trans computed)]
    exact ⟨target,active,work,ran,trace,raw,body,exit,rfl,fit,closed⟩

end DynamicLexBFS.OrdinaryBFSInsertionLifetime
