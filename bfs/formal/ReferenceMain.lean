import All
import Lean

/-! JSON-lines adapter for differential testing of the proved definitions.
IO and serialization are test infrastructure, not new mathematical theorems.
Vertex labels here are Nat; the generic history theorems have no such limit.
-/
open Lean DynamicLexBFS

structure Request where
  n : Nat
  oldArcs : List (Nat × Nat)
  oldOrder : List Nat
  oldParents : List (Nat × Nat)
  oldPositions : List (Nat × Nat)
  oldTree : Json
  newOrder : List Nat
  insertion : Bool
  x : Nat
  y : Nat
  boundary : Nat
  fringeInput : List Nat
  deriving FromJson

def encodeTree : History.Tree Nat → Json
  | .cell C => toJson (#[(toJson "cell"), toJson (C.mergeSort (· ≤ ·))] : Array Json)
  | .done v _ => toJson (#[(toJson "cell"), toJson [v]] : Array Json)
  | .branch k t cache l r =>
      let (tag,pivot) := match k with
        | .root => ("root",0)
        | .hit p => ("hit",p)
        | .pop p => ("pop",p)
      toJson (#[toJson tag,toJson pivot,toJson t,toJson cache,encodeTree l,encodeTree r] : Array Json)

def decodeTree (oldOrder : List Nat) : Nat → Json → Except String (History.Tree Nat)
  | 0, _ => .error "tree depth exceeds finite decoding bound"
  | fuel+1, j => do
    let tag ← (← j.getArrVal? 0).getStr?
    if tag = "cell" then
      let members ← fromJson? (← j.getArrVal? 1)
      match members with
      | [v] => if oldOrder.contains v then
          return .done v (oldOrder.idxOf v + 1) else return .cell members
      | _ => return .cell members
    else
      let p ← (← j.getArrVal? 1).getNat?
      let t ← (← j.getArrVal? 2).getNat?
      let cache ← fromJson? (← j.getArrVal? 3)
      let l ← decodeTree oldOrder fuel (← j.getArrVal? 4)
      let r ← decodeTree oldOrder fuel (← j.getArrVal? 5)
      let k ← match tag with
        | "root" => pure History.Kind.root
        | "hit" => pure (History.Kind.hit p)
        | "pop" => pure (History.Kind.pop p)
        | _ => throw "unknown history event"
      return .branch k t cache l r

def parentRows (parents : Nat → Option Nat) (order : List Nat) : List (Nat × Nat) :=
  order.filterMap (fun v => if v = 1 then none else (parents v).map (fun p => (v,p)))

def answer (q : Request) : Except String Json := do
  let E := fun u v => q.oldArcs.contains (u,v)
  let E' := Dynamic.update q.insertion E q.x q.y
  let V := List.range' 1 q.n
  let base := Size.initial 1 V
  let canonicalOld := History.run E 1 q.oldOrder base
  let stored ← decodeTree q.oldOrder (4*q.n+4) q.oldTree
  let indexed := CertificateIndex.enumerate stored 1 0 0
  let leafRows := indexed.flatMap (fun nd => match nd.subtree with
    | .cell C => C.map (fun v => (v,nd.id))
    | .done v _ => [(v,nd.id)]
    | .branch _ _ _ _ _ => [])
  let fringeInput := q.fringeInput.map (fun v => (v,(leafRows.lookup v).getD 0))
  let walked := MemoWalk.batch (CertificateIndex.forest stored q.boundary)
    (fringeInput.map Prod.snd) (fun _ => none)
  let fringeLabels := List.zip q.fringeInput walked.answers
  let program := FringeProgram.reconstruct (CertificateIndex.forest stored q.boundary) fringeInput
  let parents := fun v => q.oldParents.lookup v
  let repaired := if q.boundary = 0 then stored else
    History.run E' (q.boundary+1) (q.newOrder.drop q.boundary)
      (Dynamic.amend q.insertion q.x q.y q.boundary (History.cut q.boundary stored))
  let fresh := History.run E' 1 q.newOrder base
  let newParents := if q.boundary = 0 then parents else
    ParentState.scan E' 1 (q.newOrder.drop q.boundary)
      (ParentState.seed E' 1 q.y (q.oldOrder.take q.boundary) parents)
  let computed := if q.boundary = 0 then
      let order := Completion.search E' 1 V
      VerifiedUpdate.State.mk order (History.run E' 1 order base) (ParentState.first E' 1 order)
    else VerifiedUpdate.update q.insertion E 1 q.x q.y V (q.oldOrder.take (q.boundary-1)) stored parents
  let composed := if q.boundary = 0 then computed else
    CellUpdate.update q.insertion E 1 q.x q.y V (q.oldOrder.take (q.boundary-1))
      (q.oldOrder.drop q.boundary) stored parents
  let composedMatches := decide (composed.order = computed.order ∧ composed.history = computed.history) &&
    V.all (fun v => composed.parents v == computed.parents v)
  let indexedResult := if q.boundary = 0 then none else
    some (IndexedUpdate.update q.insertion 1 q.x q.y V.length q.boundary
      (q.oldOrder.drop q.boundary) stored (fun v => q.oldPositions.lookup v)
      (fun v => V.filter (E' v)) (fun v => V.filter (fun p => E' p v)))
  let indexedOrder := indexedResult.map (fun out => q.oldOrder.take q.boundary ++ out.suffix)
  return Json.mkObj [
    ("oldCanonical", encodeTree canonicalOld), ("stored", encodeTree stored),
    ("repaired", encodeTree repaired), ("fresh", encodeTree fresh),
    ("parentsForPythonOrder", toJson (parentRows newParents q.newOrder)),
    ("computedOrder", toJson computed.order), ("computedTree", encodeTree computed.history),
    ("computedFresh", encodeTree (History.run E' 1 computed.order base)),
    ("computedParents", toJson (parentRows computed.parents computed.order)),
    ("composedMatchesReference", toJson composedMatches),
    ("composedOrder", toJson composed.order),
    ("composedTree", encodeTree composed.history),
    ("composedParents", toJson (parentRows composed.parents composed.order)),
    ("indexedOrder", toJson indexedOrder),
    ("indexedCharge", toJson (indexedResult.map (fun out => out.charge))),
    ("indexedOwners", toJson (indexedResult.map (fun out =>
      V.map (fun v => (v,out.machine.partition.members.owner v))))),
    ("fringeGroups", toJson (FringeGrouping.groups fringeLabels)),
    ("programGroups", toJson program.cells),
    ("programCharge", toJson program.charge),
    ("fringeVisits", toJson walked.visits),
    ("fringeInput", toJson fringeInput),
    ("liveLeaves", toJson (Fringe.liveLeaves q.boundary stored 1)),
    ("cutLabels", toJson (Fringe.cutLabels q.boundary stored 1)),
    ("indexedNodes", toJson (indexed.map (fun nd => [nd.id,nd.parent,nd.born])))]

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let parsed ← IO.ofExcept (Json.parse line)
    let request ← IO.ofExcept (fromJson? parsed : Except String Request)
    let result ← IO.ofExcept (answer request)
    output.putStrLn result.compress
    output.flush
