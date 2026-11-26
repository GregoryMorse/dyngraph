import CircularTransfer
import Lean

/-! Development adapter for the optional-link pointer programs. Handle
selection, initial row inputs and serialization are test scaffolding. -/
open Lean DynamicLexBFS

structure CircularStep where
  kind : Nat
  source : Nat
  target : Nat
  old : Nat
  fresh : Nat
  deriving FromJson

structure CircularRequest where
  rows : List (List Nat)
  steps : List CircularStep
  nodes : Nat
  deriving FromJson

def circularSnapshot (state : CircularFamily.State Nat Nat) (owners nodes : Nat) : Json :=
  Json.mkObj [
    ("heads",toJson ((List.range (owners+2)).map fun p => state.heads p)),
    ("links",toJson ((List.range (nodes+2)).map fun v =>
      toJson (#[toJson (state.heap.next v),toJson (state.heap.prev v)] : Array Json)))]

def circularAnswer (request : CircularRequest) : Json := Id.run do
  let mut state : CircularFamily.State Nat Nat := CircularFamily.empty
  for (row,p) in request.rows.zipIdx do
    for v in row do
      state := (CircularFamily.append state (p+1) v).1
  let initial := circularSnapshot state request.rows.length request.nodes
  let mut result : List Json := []
  for step in request.steps do
    let changed := match step.kind with
      | 0 => CircularFamily.append state step.target step.fresh
      | 1 => CircularFamily.erase state step.source step.old
      | 2 => CircularTransfer.appendErase state step.source step.target step.old step.fresh
      | _ => CircularTransfer.eraseAppend state step.source step.target step.old step.fresh
    state := changed.1
    result := Json.mkObj [("state",circularSnapshot state request.rows.length request.nodes),
      ("charge",toJson changed.2)] :: result
  return Json.mkObj [("initial",initial),("steps",toJson result.reverse)]

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let parsed ← IO.ofExcept (Json.parse line)
    let request ← IO.ofExcept (fromJson? parsed : Except String CircularRequest)
    output.putStrLn (circularAnswer request).compress
    output.flush
