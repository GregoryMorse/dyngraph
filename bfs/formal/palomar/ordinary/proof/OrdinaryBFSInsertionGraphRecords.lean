module
public import OrdinaryBFSInsertionLayerRecords
public import OrdinaryBFSInsertionQueueSpace

@[expose] public section

set_option autoImplicit false

/-! BFS:14. Use the edited graph's actual successor rows and resident
adjacency indexes. Join the active insertion's numerical trace to the
metered insertion entry and its scratch release. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionGraphRecords
open OrdinaryBFSInsertionLayerRecords OrdinaryBFSInsertionOwnerRecords OrdinaryBFSInsertionActiveSpace
open OrdinaryBFSInsertionQueueSpace OrdinaryBFSInsertionBoundaryCapacity OrdinaryBFSIndexedActiveInsertion
open OrdinaryBFSIndexedInsertionSuffix OrdinaryBFSIndexedLevelExit OrdinaryBFSIndexedInsertionQueues
open OrdinaryBFSNumberingSweep OrdinaryBFSState OrdinaryBFSMixedStep OrdinaryBFSIndexedFirstLayer
open OrdinaryBFSIndexedSecondLayer OrdinaryBFSIndexedEmission OrdinaryBFSInsertionWindow OrdinaryBFSInsertionCost
open OrdinaryBFSGraphEdit OrdinaryBFSGraphStep OrdinaryBFSAdjacencyStorage
open OrdinaryBFSVirtualTreeStorage OrdinaryBFSCertificateCounts
open OrdinaryBFSDeletionCost (storedWindow)
variable {α : Type} [DecidableEq α]

def ActiveRecords (succ : α → List α) (r x y : α) (c : Certificate α) (target fuel n m : Nat)
    (graph : GraphIndex α) (out : Suffix α) : Prop :=
  let cached := fromState c.view 1
  let newNode := (c.tree.level y).isNone
  ∃ w first a,
    storedWindow c.ends r x target = some w ∧
    firstIndexed succ r c.tree cached c.sizes c.ends x y target = some first ∧
    FirstRecords succ r x y c target n m graph w first ∧
    BoundaryRecords graph c.ends newNode (target-1) n m ⟨first.run,a⟩ ∧
    ((a.exit.action ≠ .keepGoing ∧ out.run.body = first.run.body) ∨
      (a.exit.action = .keepGoing ∧ RotationRecords graph a.exit.ends n m first.run.body ∧ ∃ second,
        secondIndexed succ r y target (a.exit.first-1) first.last (rotateBody first.run.body) first.run.sizes = some second.run ∧
        SecondRecords succ r y target n m (a.exit.first-1) first.last graph a.exit.ends
          (rotateBody first.run.body) first.run.sizes second.run ∧
        BoundaryRecords graph a.exit.ends newNode target n m second ∧
        ((second.boundary.exit.action ≠ .keepGoing ∧ out.run.body = second.run.body) ∨
          (second.boundary.exit.action = .keepGoing ∧ RotationRecords graph second.boundary.exit.ends n m second.run.body ∧
            SuffixRecords succ r graph newNode n m fuel second.boundary.exit.first second.boundary.exit.last
              second.boundary.exit.depth second.boundary.exit.ends (rotateBody second.run.body) second.run.sizes out.run.body))))

theorem active_records (succ : α → List α) (r x y : α) (c : Certificate α) (target fuel n m : Nat)
    (graph : GraphIndex α) (resident : Resident graph c.ends n m) (out : Suffix α)
    (trace : ActiveStorage succ r x y c target fuel n out) : ActiveRecords succ r x y c target fuel n m graph out := by
  let newNode := (c.tree.level y).isNone
  obtain ⟨w,first,a,stored,ran,firstTrace,firstEnds,continued⟩ := trace
  obtain ⟨firstPeak,firstBody⟩ := first_records succ r x y c target n m graph resident w first firstTrace
  have endsA := boundary_records graph c.ends newNode (target-1) n m resident _ ⟨first.run,a⟩ firstBody firstEnds.1
  refine ⟨w,first,a,stored,ran,firstPeak,endsA,?_⟩
  rcases continued with stop | ⟨go,rotation,second,ranSecond,secondTrace,secondEnds,more⟩
  · exact .inl stop
  · have afterA : Resident graph a.exit.ends n m := ⟨resident.forward,resident.backward,firstEnds.1.2.2.1⟩
    obtain ⟨secondPeak,secondBody⟩ := second_records succ r y target n m (a.exit.first-1) first.last graph a.exit.ends
      afterA (rotateBody first.run.body) first.run.sizes second.run secondTrace
    have endsB := boundary_records graph a.exit.ends newNode target n m afterA _ second secondBody secondEnds.1
    refine .inr ⟨go,rotation_records graph a.exit.ends n m afterA _ firstBody rotation,second,ranSecond,secondPeak,endsB,?_⟩
    rcases more with stop | ⟨continues,rolled,tail⟩
    · exact .inl stop
    · have afterB : Resident graph second.boundary.exit.ends n m :=
        ⟨resident.forward,resident.backward,secondEnds.1.2.2.1⟩
      exact .inr ⟨continues,rotation_records graph _ n m afterB _ secondBody rolled,
        suffix_records succ r graph newNode n m resident.forward resident.backward _ _ _ _ _ _ _ _ tail⟩

theorem indexed_insert_records (E : α → α → Bool) (r x y : α)
    (graph : GraphIndex α) (succ pred : α → List α) (stored : Stores graph E succ pred)
    (c : Certificate α) (valid : ValidCertificate E r c) (sparse : TreeSupport r c.tree)
    (vertices : List α) (all : ∀ v, v ∈ vertices) (unique : vertices.Nodup) :
    let edited := (edit true graph x y).1
    let rows := rowsOf edited.successor
    let m := (outgoing vertices rows).length
    let fuel := vertices.length+1
    let cached := fromState c.view 1
    insertMetered rows r c.tree cached c.sizes c.ends x y fuel = some (.unchanged 16) ∨
      ∃ target active work,
        activeIndexed rows r c.tree cached c.sizes c.ends x y target fuel = some active ∧
        ActiveRecords rows r x y c target fuel vertices.length m edited active ∧
        insertIndexed rows r c.tree cached c.sizes c.ends x y fuel = some (.repaired work) ∧
        work.run.body = active.run.body ∧ work.exit = active.exit ∧
        insertMetered rows r c.tree cached c.sizes c.ends x y fuel = some (.repaired (releaseScratch work)) ∧
        ReleaseFits vertices.length work ∧ Closed (releaseScratch work).run.body.queues := by
  let edited := (edit true graph x y).1
  let rows := rowsOf edited.successor
  let m := (outgoing vertices rows).length
  let fuel := vertices.length+1
  let cached := fromState c.view 1
  obtain ⟨forward,backward,release⟩ := indexed_insert_release_space E r x y graph succ pred stored c valid sparse vertices all unique
  rcases release with idle | ⟨work,ran,released,fit,closed⟩
  · exact .inl idle
  · have guard := guard_refines E r c.view valid.view c.tree valid.linked cached rfl
    have computed : insertIndexed rows r c.tree cached c.sizes c.ends x y fuel = some (.repaired work) := ran
    cases begins : ArxivBFSInsertionGuard.start (guardState c.view) x y with
    | unchanged => simp [insertIndexed,guard,begins] at computed
    | missing => simp [insertIndexed,guard,begins] at computed
    | sweep target =>
      cases ranActive : activeIndexed rows r c.tree cached c.sizes c.ends x y target fuel with
      | none => simp [insertIndexed,guard,begins,ranActive] at computed
      | some active =>
        have shape : {active with run := {active.run with units := active.run.units+16}} = work := by
          simpa [insertIndexed,guard,begins,ranActive] using computed
        have exactStore := (edit_correct true E graph succ pred stored x y).1
        have sameRows := (rows_exact (Dynamic.update true E x y) edited _ _ exactStore).1
        have edges : ∀ p v, v ∈ rows p ↔ Dynamic.update true E x y p v = true := by
          change ∀ p v, v ∈ rowsOf edited.successor p ↔ _
          rw [sameRows]
          exact exactStore.successor
        have distinct : ∀ p, (rows p).Nodup := by
          change ∀ p, (rowsOf edited.successor p).Nodup
          rw [sameRows]
          exact OwnedChildMove.row_nodup _ _ exactStore.forward.rows_linked
        have endCap := boundaries_le_order E r c valid
        have vertexCap := valid.view.view.bfs.2.1.length_le_of_subset (fun v _ => all v)
        have resident : Resident edited c.ends vertices.length m := ⟨forward,backward,by omega⟩
        obtain ⟨trace,_⟩ := active_storage E r x y c valid sparse target fuel begins rows edges vertices all distinct active ranActive
        have counted := active_records rows r x y c target fuel vertices.length m edited resident active trace
        exact .inr ⟨target,active,work,ranActive,counted,ran,by rw [←shape],by rw [←shape],released,fit,closed⟩

end DynamicLexBFS.OrdinaryBFSInsertionGraphRecords
