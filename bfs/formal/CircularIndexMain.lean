import CircularIndexValues
import Lean

/-! Test adapter. Mutations receive vertex values only. Handle construction,
index maintenance, pointer edits and cached lengths execute in the proved
procedures; JSON serialization and request generation are test scaffolding. -/
open Lean DynamicLexBFS

structure IndexedStep where
  kind : Nat
  source : Nat
  target : Nat
  value : Nat
  deriving FromJson

structure IndexedRequest where
  rows : List (List Nat)
  steps : List IndexedStep
  nodes : Nat
  values : Nat
  deriving FromJson

def indexedSnapshot (state : CircularIndex.State Nat Nat) (owners nodes values : Nat) : Json :=
  Json.mkObj [
    ("heads",toJson ((List.range (owners+2)).map fun p => state.nodes.heads p)),
    ("links",toJson ((List.range (nodes+2)).map fun h =>
      toJson (#[toJson (state.nodes.heap.next h),toJson (state.nodes.heap.prev h)] : Array Json))),
    ("payload",toJson ((List.range (nodes+2)).map state.payload)),
    ("index",toJson ((List.range (owners+2)).map fun p =>
      (List.range (values+2)).map (state.index p))),
    ("counts",toJson ((List.range (owners+2)).map state.counts)),
    ("nextId",toJson state.nextId),
    ("queries",toJson ((List.range (owners+2)).map fun p => Json.mkObj [
      ("first",toJson (CircularIndexValues.first state p).1),
      ("last",toJson (CircularIndexValues.last state p).1),
      ("length",toJson (CircularIndexValues.length state p).1),
      ("contains",toJson ((List.range (values+2)).map fun v => (CircularIndexValues.contains state p v).1)),
      ("costs",toJson [ (CircularIndexValues.first state p).2,
        (CircularIndexValues.last state p).2,(CircularIndexValues.length state p).2,
        (CircularIndexValues.contains state p 0).2])]))]

def indexedAnswer (request : IndexedRequest) : Json := Id.run do
  let mut state : CircularIndex.State Nat Nat := CircularIndex.empty
  for (row,p) in request.rows.zipIdx do
    for v in row do
      state := (CircularIndexAppend.append state (p+1) v).1
  let initial := indexedSnapshot state request.rows.length request.nodes request.values
  let mut result : List Json := []
  for step in request.steps do
    let changed := match step.kind with
      | 0 => CircularIndexAppend.append state step.target step.value
      | 1 => CircularIndexErase.erase state step.source step.value
      | 2 => CircularIndexTransfer.appendErase state step.source step.target step.value
      | _ => CircularIndexTransfer.eraseAppend state step.source step.target step.value
    state := changed.1
    result := Json.mkObj [("state",indexedSnapshot state request.rows.length request.nodes request.values),
      ("charge",toJson changed.2)] :: result
  return Json.mkObj [("initial",initial),("steps",toJson result.reverse)]

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let parsed ← IO.ofExcept (Json.parse line)
    let request ← IO.ofExcept (fromJson? parsed : Except String IndexedRequest)
    output.putStrLn (indexedAnswer request).compress
    output.flush
