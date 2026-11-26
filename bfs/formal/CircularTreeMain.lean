import CircularDiscoveryRow
import Lean

/-! Comparison adapter for actual indexed tree procedures. Inputs contain
vertices and operations, never replacement states, pointer handles or
reference-tree results. Serialization is test scaffolding. -/
open Lean DynamicLexBFS

structure CircularTreeAction where
  kind : Nat
  parent : Nat
  vertex : Nat
  level : Nat
  neighbors : List Nat
  deriving FromJson

structure CircularTreeRequest where
  root : Nat
  limit : Nat
  steps : List CircularTreeAction
  deriving FromJson

def treeFamilySnapshot (state : CircularIndex.State Nat Nat) (limit : Nat) : Json :=
  Json.mkObj [
    ("heads",toJson ((List.range (limit+2)).map state.nodes.heads)),
    ("links",toJson ((List.range (state.nextId+2)).map fun h =>
      toJson (#[toJson (state.nodes.heap.next h),toJson (state.nodes.heap.prev h)] : Array Json))),
    ("payload",toJson ((List.range (state.nextId+2)).map state.payload)),
    ("index",toJson ((List.range (limit+2)).map fun p => (List.range (limit+2)).map (state.index p))),
    ("counts",toJson ((List.range (limit+2)).map state.counts)),
    ("nextId",toJson state.nextId)]

def circularTreeSnapshot (root : Nat) (state : CircularTree.State Nat) (limit : Nat) : Json :=
  Json.mkObj [
    ("fields",toJson ((List.range (limit+2)).map fun v =>
      toJson (#[toJson (state.parent v),toJson (state.level v),toJson (state.present v),
        toJson (CircularTree.rootEdge root state v)] : Array Json))),
    ("children",treeFamilySnapshot state.children limit),
    ("roots",treeFamilySnapshot state.roots limit)]

def circularTreeAnswer (request : CircularTreeRequest) : Json := Id.run do
  let initial := CircularTree.initial request.root
  let mut state := initial.1
  let snapshot := circularTreeSnapshot request.root state request.limit
  let mut results : List Json := []
  for step in request.steps do
    let changed := match step.kind with
      | 0 => CircularTreeNodes.addNode request.root state step.vertex
      | 1 => CircularTreeEdges.addEdge request.root state step.parent step.vertex
      | 2 => CircularTreeEdges.removeEdge request.root state step.parent step.vertex
      | 3 => CircularTreeNodes.removeNode request.root state step.vertex
      | 4 => CircularTreeLevels.setLevel state step.vertex step.level
      | 5 => CircularTreePrepare.prepare request.root state step.vertex
      | 6 => CircularTreeReparent.reparent request.root state step.parent step.vertex
      | 7 => CircularTreeReparent.assign request.root state step.parent step.vertex
      | 8 => CircularDiscovery.hit request.root step.parent step.vertex state
      | _ => CircularDiscoveryRow.run request.root step.parent step.neighbors state
    state := changed.1
    results := Json.mkObj [("state",circularTreeSnapshot request.root state request.limit),
      ("charge",toJson changed.2)] :: results
  return Json.mkObj [("initial",snapshot),("initial_charge",toJson initial.2),("steps",toJson results.reverse)]

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let parsed ← IO.ofExcept (Json.parse line)
    let request ← IO.ofExcept (fromJson? parsed : Except String CircularTreeRequest)
    output.putStrLn (circularTreeAnswer request).compress
    output.flush
