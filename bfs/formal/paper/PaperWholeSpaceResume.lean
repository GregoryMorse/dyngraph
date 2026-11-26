module
public import PaperWholeSpaceCorrectionCore

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Allocation observations for the
actual resumed search. Reuse the fixed-word local blocks of the boundary
model, retaining all reservations until phase exit. Persistent record stores
and dictionary migration are separate. These are ghost counts; no input list,
certificate shape or observer list is scanned in addition to the source. -/
namespace DynamicLexBFS.PaperWholeSpaceResume
open History CertificateHeap PaperWholeSpacePrepare

def collectAlloc : List Nat → Nat
  | [] => 128
  | _::rest => 128+collectAlloc rest

def groupAlloc (input : List (Nat × Nat)) : Nat :=
  let state:=FringeGrouping.accumulate input FringeGrouping.empty
  128*(input.length+3*state.keys.length+PaperWholeSpaceGroupState.members state+3)

def transferAlloc (target : Nat) : List Nat → IndexedCells.State Nat → Nat
  | [],_ => 128
  | v::rest,state => 128+transferAlloc target rest (IndexedCells.move state v target).1

def splitAlloc (state : CertificateMachine.State Nat) (hits : List Nat) : Nat :=
  512+transferAlloc state.nextSlot hits state.partition.members

def loopAlloc : Rows → Nat → Nat → CertificateMachine.State Nat → Nat
  | [],_,_,_ => 128
  | (source,hits)::rest,pivot,time,state =>
    128+splitAlloc state hits+loopAlloc rest pivot time (CertificateMachine.split state source hits pivot time).1

def refineAlloc (state : CertificateMachine.State Nat) (neighbors : List Nat) (pivot time : Nat) : Nat :=
  let input:=(NeighborGroups.collect state.partition.members.owner neighbors).1
  128+collectAlloc neighbors+groupAlloc input+loopAlloc (FringeGrouping.groups input) pivot time state

def advanceAlloc (succ : Nat → List Nat) (state : LeafMachine.State Nat) (source v time : Nat) : Nat :=
  let popped:=(CertificateMachinePop.pop state.base source v time).1
  512+refineAlloc popped (succ v) v time

def scanAlloc (seen : Nat → Bool) : List Nat → Nat
  | [] => 128
  | p::rest => if seen p then 128 else 128+scanAlloc seen rest

def testAlloc (pred : Nat → List Nat) (r : Nat) (seen : Nat → Bool) (v : Nat) : Nat :=
  if v=r then 128 else 128+scanAlloc seen (pred v)

def finishAlloc (succ pred : Nat → List Nat) (r : Nat) : Nat → Nat → LeafMachine.State Nat → Nat
  | 0,_,_ => 128
  | fuel+1,time,state =>
    match (IndexedFront.peek state.base.partition).1 with
    | none => 128
    | some (source,v) =>
      if (IndexedReach.test pred r state.visited v).1 then
        256+testAlloc pred r state.visited v+advanceAlloc succ state source v time+
          finishAlloc succ pred r fuel (time+1) (LeafMachine.advance succ state source v time).1
      else 256+testAlloc pred r state.visited v

end DynamicLexBFS.PaperWholeSpaceResume
