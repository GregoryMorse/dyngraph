module
public import OrdinaryBFSFiniteHistory

@[expose] public section

set_option autoImplicit false

/-! BFS:35. Replay the graphs in the ordinary BFS figures. `Fin 10`
stores the displayed vertex labels minus one. Both edits call the same
initializer and updates as the finite-history development. The returned
index and parent maps are read back for comparison with the labels and
solid arcs in the figures. -/
namespace DynamicLexBFS.OrdinaryBFSFigureWitness
open OrdinaryBFSInitializedHistory OrdinaryBFSMixedStep OrdinaryBFSFiniteHistory
open OrdinaryBFSInsertionResultState OrdinaryBFSDeletionCertificate OrdinaryBFSNumberingSweep

abbrev Vertex := Fin 10

def vertices : List Vertex := List.finRange 10

def originalRows (u : Vertex) : List Vertex :=
  match u.val with
  | 0 => [1,2,4]
  | 1 => [6]
  | 2 => [3]
  | 3 => [8,6,2]
  | 4 => [5,9]
  | 5 => [6,8]
  | 6 => [7,4,5]
  | 8 => [2]
  | _ => []

def initialGraph (u v : Vertex) : Bool := decide (v ∈ originalRows u)
def addedGraph := Dynamic.update true initialGraph 0 6
def removedGraph := Dynamic.update false addedGraph 0 2

def addedRows (u : Vertex) : List Vertex :=
  if u = 0 then originalRows u ++ [6] else originalRows u

def removedIncoming (v : Vertex) : List Vertex := vertices.filter (fun u => removedGraph u v)

theorem additions_have_exact_rows (u v : Vertex) : v ∈ addedRows u ↔ addedGraph u v = true := by
  by_cases atRoot : u = 0 <;> by_cases atHead : v = 6 <;>
    simp [addedRows,addedGraph,Dynamic.update,Dynamic.changed,initialGraph,atRoot,atHead]

theorem deletions_have_exact_rows (v u : Vertex) : u ∈ removedIncoming v ↔ removedGraph u v = true := by
  simp [removedIncoming,vertices]

theorem valid_figure_inputs :
    GoodInputs vertices initialGraph [.add 0 6 addedRows,.remove 0 2 removedIncoming] := by
  change ((0 : Vertex) ∈ vertices ∧ (6 : Vertex) ∈ vertices) ∧
    (∀ u v, v ∈ addedRows u ↔ addedGraph u v = true) ∧
    ((0 : Vertex) ∈ vertices ∧ (2 : Vertex) ∈ vertices) ∧
    (∀ v u, u ∈ removedIncoming v ↔ removedGraph u v = true) ∧ True
  exact ⟨⟨by simp [vertices],by simp [vertices]⟩,additions_have_exact_rows,
    ⟨by simp [vertices],by simp [vertices]⟩,deletions_have_exact_rows,trivial⟩

def readOrder (numbering : Numbering Vertex) (length : Nat) : Option (List Vertex) :=
  (List.range length).mapM fun i => numbering.read (i+1)

def replay : Option (Certificate Vertex × Certificate Vertex × Certificate Vertex) := do
  let before ← initializeCertificate originalRows 0 vertices
  let .repaired add ← OrdinaryBFSInsertionEntry.insert addedRows 0 before.view before.tree
    before.sizes before.ends 0 6 (vertices.length+1) | none
  let insertedOrder ← readOrder add.body.numbering add.exit.last
  let inserted : Certificate Vertex := ⟨returnedState 0 add insertedOrder,add.body.tree,add.sizes,add.exit.ends⟩
  let .repaired del ends ← OrdinaryBFSDeletionUpdate.delete inserted.view 0 inserted.tree
    inserted.sizes inserted.ends 0 2 removedIncoming | none
  let finalOrder ← readOrder del.numbering del.numbering.readSize
  let final : Certificate Vertex := ⟨representedState 0 del ends finalOrder,del.tree,del.sizes,ends⟩
  return (before,inserted,final)

structure Picture where
  order : List Nat
  parents : List (Option Nat)
  levels : List Nat
  indices : List (Option Nat)
  deriving DecidableEq

def vertexLabel (v : Vertex) : Nat := v.val+1

def picture (state : Certificate Vertex) : Picture :=
  let order := state.view.order
  ⟨order.map vertexLabel,order.map (fun v => (state.view.parent v).map vertexLabel),
    order.map state.view.level,order.map state.view.index⟩

def shownNumbers : List (Option Nat) := [1,2,3,4,5,6,7,8,9,10].map some

def shownInitial : Picture :=
  ⟨[1,2,3,5,7,4,6,10,8,9],[none,some 1,some 1,some 1,some 2,some 3,some 5,some 5,some 7,some 4],
    [0,1,1,1,2,2,2,2,3,3],shownNumbers⟩

def shownAfterAdd : Picture :=
  ⟨[1,2,3,5,7,4,6,10,8,9],[none,some 1,some 1,some 1,some 1,some 3,some 5,some 5,some 7,some 4],
    [0,1,1,1,1,2,2,2,2,3],shownNumbers⟩

def shownAfterDelete : Picture :=
  ⟨[1,2,5,7,6,10,8,9,3,4],[none,some 1,some 1,some 1,some 5,some 5,some 7,some 6,some 9,some 3],
    [0,1,1,1,2,2,2,3,4,5],shownNumbers⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem figures_replay :
    replay.map (fun (before,added,removed) => (picture before,picture added,picture removed)) =
      some (shownInitial,shownAfterAdd,shownAfterDelete) := by
  decide +kernel

end DynamicLexBFS.OrdinaryBFSFigureWitness
