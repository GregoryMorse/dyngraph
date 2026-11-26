module

import SccReach.Proof.NuutilaMach
import SccReach.Test.NuutilaDiffData
meta import SccReach.Proof.NuutilaMach
meta import SccReach.Test.NuutilaDiffData

/-! X03b: differential test of the iterative machine (`mstep`) and of the recursive model (`runAll`) against the answers of the
released `nuutila_reach_scc`, produced by `tools/nuutila_diff.py` from the function text of `sccreach.py`: every digraph with
loops on 1, 2, 3 vertices with `subg is None` and with every `subg`, and random digraphs on 4, 5, 6 vertices with shuffled
successor lists. The check runs when this file is elaborated. -/

namespace SccReach.Test

open Nuutila

/-- Run the machine for at most `fuel` steps. -/
def exec {n : Nat} (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) (slen : Nat) : Nat → Cfg n → Cfg n
  | 0, c => c
  | f + 1, c => match mstep adj inS slen c with
    | none => c
    | some c' => exec adj inS slen f c'

/-- The outer loop of the released function over the machine; a run that does not halt is marked by `cnt = 10^6`. -/
def runIter {n : Nat} (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) (slen : Nat) : NSt n :=
  (List.finRange n).foldl (fun st v =>
    if inS v = true ∧ st.dsc v = false then
      let c := exec adj inS slen 100000 ⟨.pop, [⟨v, none, adj v⟩], st⟩
      match mstep adj inS slen c with
      | none => c.st
      | some _ => { c.st with cnt := 1000000 }
    else st) (NSt.init n)

def parseList (s : String) : List Nat := (s.splitOn ",").filterMap String.toNat?

def fmtList (l : List Nat) : String := ",".intercalate (l.map toString)

def mkFin (n : Nat) (l : List Nat) : List (Fin n) := l.filterMap fun x => if h : x < n then some ⟨x, h⟩ else none

/-- The answer `sccs`, `reach` of the machine (`useMachine`) or of the recursive model, in the format of the Python script. -/
def answer (n : Nat) (adjL : List (List Nat)) (S : Option (List Nat)) (useMachine : Bool) : String :=
  let adj : Fin n → List (Fin n) := fun v => mkFin n (adjL.getD v.val [])
  let inS : Fin n → Bool := match S with | none => fun _ => true | some l => fun v => l.contains v.val
  let slen : Nat := match S with | none => n + 1 | some l => l.length
  let st : NSt n := if useMachine then runIter adj inS slen
    else runAll adj inS slen (n + 1) (List.finRange n) (NSt.init n)
  let items := (List.finRange n).filterMap fun r =>
    if st.rt r then
      some (s!"{r.val}:" ++ fmtList (((List.finRange n).filter fun w => st.comp r w).map (·.val)) ++ ":" ++
        fmtList (((List.finRange n).filter fun w => st.rch r w).map (·.val)))
    else none
  "/".intercalate items

def checkLine (useMachine : Bool) (line : String) : Bool :=
  match line.splitOn ";" with
  | [ns, a, s, res] =>
    let S := if s == "-" then none else some (parseList (s.drop 1).toString)
    answer ns.toNat! ((a.splitOn "/").map parseList) S useMachine == res
  | _ => false

#guard (nuutilaDiffData.splitOn "\n").all (checkLine true)
#guard (nuutilaDiffData.splitOn "\n").all (checkLine false)
#guard (nuutilaDiffData.splitOn "\n").length > 5000

-- Negative controls: a wrong answer is rejected (vertex 0 without a loop does not reach itself).
#guard checkLine true "1;;-;0:0:"
#guard !checkLine true "1;;-;0:0:0"
#guard !checkLine false "1;;-;0:0:0"

end SccReach.Test
