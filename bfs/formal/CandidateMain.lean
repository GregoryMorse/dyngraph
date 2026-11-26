import CandidateCertificate
import Lean

/-! Direct JSON-lines adapter for supplied Python certificates, including
their actual leaf/rest maps and residue. Serialization is test code. -/
open Lean DynamicLexBFS

structure CandidateRequest where
  n : Nat
  root : Nat
  order : List Nat
  rows : List (Nat × List Nat)
  tree : Json
  leaf : List (Nat × Nat)
  rest : List (Nat × Option Nat)
  residue : List Nat
  deriving FromJson

def decodeCandidate : Nat → Json → Except String (CandidateTree.View Nat)
  | 0,_ => .error "candidate depth exceeds decoding bound"
  | fuel+1,j => do
    let tag ← (← j.getArrVal? 0).getStr?
    let i ← (← j.getArrVal? 1).getNat?
    if tag="cell" then
      return .cell i (← fromJson? (← j.getArrVal? 2))
    else if tag="done" then
      return .done i (← (← j.getArrVal? 2).getNat?) (← (← j.getArrVal? 3).getNat?)
    else
      let p ← (← j.getArrVal? 2).getNat?
      let t ← (← j.getArrVal? 3).getNat?
      let cache ← fromJson? (← j.getArrVal? 4)
      let left ← decodeCandidate fuel (← j.getArrVal? 5)
      let right ← decodeCandidate fuel (← j.getArrVal? 6)
      let k ← match tag with
        | "root" => pure History.Kind.root
        | "pop" => pure (History.Kind.pop p)
        | "hit" => pure (History.Kind.hit p)
        | _ => throw "unknown candidate event"
      return .branch i k t cache left right

def candidateAnswer (q : CandidateRequest) : Except String Json := do
  let tree ← decodeCandidate (4*(q.n+q.rows.length+1)) q.tree
  let succ := q.rows.foldl (fun M row v => if v=row.1 then row.2 else M v) (fun _ => [])
  let input : CandidateCertificate.Input Nat := ⟨tree,q.leaf,q.rest,q.residue⟩
  let result := CandidateCertificate.check succ q.root (List.range' 1 q.n) q.order input
  let m := (q.rows.map (fun row => row.2.length)).sum
  let bound := 80*m+125*q.n+10*q.order.length+
    54*TreeCompare.weight (CandidateTree.forget tree)+8*q.leaf.length+8*q.rest.length+
    4*q.residue.length+120
  return Json.mkObj [("accepted",toJson result.1),("charge",toJson result.2),
    ("bound",toJson bound)]

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let parsed ← IO.ofExcept (Json.parse line)
    let request ← IO.ofExcept (fromJson? parsed : Except String CandidateRequest)
    let result ← IO.ofExcept (candidateAnswer request)
    output.putStrLn result.compress
    output.flush
