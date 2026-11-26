module
public import PaperCallScratchCache
public import PaperRegistrationBatchMean
public import PaperInitializerMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3 / LEX:thm:correct, thm:complexity, lem:noop, extra:registration
and extra:mixed_sequences. Raw API composition on the existing ADTs and
retained-seed clients. No ghost order, graph relation, future state or
traversal budget selects a runtime branch. Native record updates below are
constant word-RAM operations; no new dictionary layout is introduced. -/
namespace DynamicLexBFS.PaperRawEntryProgram
open PaperVerifierMeter PaperBankProgram PaperGrowingStored

structure State where
  core : PaperActiveJoinMean.State
  boundaries : BoundaryArray.State
  registered : Nat
  tip : Nat

def fromInitializer (out : PaperInitializerMean.Output) : State :=
  ⟨⟨out.fields,out.links,out.rank,out.count,out.nextNode,out.nextSlot⟩,
    out.boundaries,out.registered,out.tip⟩

def payload (state : State) : PaperRegistrationRoot.Regs × Nat :=
  ((state.core.nextNode,state.core.nextSlot,state.tip),state.registered)

def install (state : State) (regs : PaperRegistrationRoot.Regs × Nat) (banks : Stores) : State :=
  {state with
    core := {state.core with
      fields := {state.core.fields with banks := banks},
      nextNode := regs.1.1,nextSlot := regs.1.2.1},registered := regs.2,tip := regs.1.2.2}

def registrations {width : Nat} (bits : Nat) (vertices : List Nat)
    (seed : PaperAffineHash.Seed width) (old : State) : Result State :=
  let out := run seed (PaperRegistrationBatch.program width bits (payload old) vertices) old.core.fields.banks
  ⟨install old out.value.1 out.value.2,units out+256,0⟩

def probePositions {width : Nat} (bits : Nat) (ins oldArc : Bool) (x y : Nat)
    (seed : PaperAffineHash.Seed width) (old : PaperActiveJoinHead.State) :
    Result (Bool × PaperActiveJoinHead.State) :=
  if oldArc=ins then ⟨(true,old),64,0⟩ else
    let first := PaperRequestProgram.run seed (PaperPrefixScanWord.read width bits x) old.position
    let next := {old with position := first.value.2}
    match first.value.1 with
    | none => ⟨(true,next),units first+128,0⟩
    | some T =>
      let second := PaperRequestProgram.run seed (PaperPrefixScanWord.read width bits y) next.position
      let final := {next with position := second.value.2}
      let idle := match second.value.1 with | none => false | some S => decide (S≤T)
      ⟨(idle,final),units first+units second+128,0⟩

def probe {width : Nat} (bits : Nat) (ins : Bool) (x y : Nat)
    (seed : PaperAffineHash.Seed width) (old : PaperActiveJoinHead.State) :
    Result (Bool × PaperActiveJoinHead.State) :=
  let arc := PaperRequestProgram.run seed (PaperRowWordModel.get width bits 0 x y) (old.banks .outgoing)
  let next := {old with banks := put old.banks .outgoing arc.value.2}
  let positions := probePositions bits ins arc.value.1.isSome x y seed next
  ⟨positions.value,units arc+units positions+128,0⟩

def edit {width : Nat} (bits : Nat) (ins : Bool) (x y : Nat)
    (seed : PaperAffineHash.Seed width) (old : PaperActiveJoinHead.State) : Result PaperActiveJoinHead.State :=
  let outgoing := PaperRequestProgram.run seed
    (PaperRowWordProgram.program width bits ins x y old.outgoing) (old.banks .outgoing)
  let incoming := PaperRequestProgram.run seed
    (PaperRowWordProgram.program width bits ins y x old.incoming) (old.banks .incoming)
  ⟨{old with
    banks := put (put old.banks .outgoing outgoing.value.2) .incoming incoming.value.2,
    outgoing := outgoing.value.1,incoming := incoming.value.1},units outgoing+units incoming+256,0⟩

def arc {width : Nat} (bits : Nat) (ins : Bool) (r x y : Nat)
    (seed : PaperAffineHash.Seed width) (old : State) : Result State :=
  let added := registrations bits (if ins then [x,y] else []) seed old
  let guard := probe bits ins x y seed added.value.core.fields
  let ready := {added.value with core := {added.value.core with fields := guard.value.2}}
  if guard.value.1 then
    let edited := edit bits ins x y seed ready.core.fields
    ⟨{ready with core := {ready.core with fields := edited.value}},
      units added+units guard+units edited+256,0⟩
  else
    let changed := PaperCacheJoinMean.execute bits ins r x y ready.tip ready.core.count ready.registered
      ready.core.nextNode ready.core.nextSlot ready.core.links ready.core.rank ready.boundaries seed ready.core.fields
    ⟨⟨changed.value.body.core,changed.value.body.boundaries,ready.registered,changed.value.tip⟩,
      units added+units guard+units changed+256,0⟩

def step {width : Nat} (bits r : Nat) (action : Action Nat)
    (seed : PaperAffineHash.Seed width) (old : State) : Result State :=
  match action with
  | .register v => registrations bits [v] seed old
  | .arc ins x y => arc bits ins r x y seed old

end DynamicLexBFS.PaperRawEntryProgram
