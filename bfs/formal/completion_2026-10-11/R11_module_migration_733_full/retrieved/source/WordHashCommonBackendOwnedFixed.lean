module
public import WordHashCommonBackendOwnedEraseUnlink
public import WordHashCommonBackendBankFixed

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedFixed
open WordHashLookupPacket (Word word)
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendControlState (Rep value)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCounterResult (headCounter liveCounter)
open WordHashCommonBackendOwnedMaterialized (selectedFrame)
open WordHashCommonBackendOwnedEraseUnlink (Stable)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendOwnedInput.produce WordHashCommonBackendOwnedRefresh.run

inductive Operation where
  | plant (location key value : Operand)
  | close

def fuel (destination : Bool) : Operation→Operand
  | .plant _ key _ => key
  | .close => .counter (liveCounter destination)

def argument : Operation→Operand
  | .plant _ _ value => value
  | .close => .current (.literal 0)

def next : Operation→Operand
  | .plant location _ _ => location
  | .close => .current (.literal 0)

def plan (destination : Bool) (operation : Operation) : WordHashCallerIngress.Source→Operand :=
  WordHashCommonBackendOwnedMaterialized.plan destination (fuel destination operation) (argument operation)
    (next operation) (.stored (.argument .live))

def bodyInput {dataWidth : Nat} (destination : Bool) (operation : Operation) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Input dataWidth :=
  WordHashCommonBackendOwnedMaterialized.callInput destination (fuel destination operation) (argument operation)
    (next operation) (.stored (.argument .live)) input physical

def bodyCore {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (operation : Operation)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalStack.State dataWidth :=
  match operation with
  | .plant location key val => WordHashPhysicalBank.plant base.val input.limit (selectedFrame destination input physical)
      destination input.packet (meaning location input physical) (meaning key input physical) (meaning val input physical) physical.core
  | .close => WordHashPhysicalBank.close base.val input.limit (selectedFrame destination input physical) destination input.packet physical.core

def bodyReference {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (operation : Operation)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  WordHashCommonBackendCounterResult.reference destination {physical with core:=bodyCore base destination operation input physical}

def bodyBound : Operation→Nat
  | .plant _ _ _ => ((474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+57)+
      WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance
  | .close => (474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance)+
      WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance

def bankRun (dataWidth : Nat) (destination : Bool) (operation : Operation)
    (state : WordHashCommonBackendBankState.Live dataWidth) : WordHashCommonBackendBankState.Live dataWidth×Nat :=
  match operation with
  | .plant _ _ _ => WordHashCommonBackendBankFixed.plant dataWidth destination state
  | .close => WordHashCommonBackendBankFixed.close dataWidth destination state

theorem bank_refines (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (operation : Operation)
    (state : WordHashCommonBackendBankState.Live dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth)
    (h : WordHashCommonBackendCore.CoreRep dataWidth state.val.backend physical.core)
    (hi : WordHashCommonBackendIngress.InputRep state.val (bodyInput destination operation input physical)) :
    WordHashCommonBackendCore.CoreRep dataWidth (bankRun dataWidth destination operation state).1.val.backend
      (bodyCore base destination operation input physical) ∧
    (bankRun dataWidth destination operation state).2≤bodyBound operation := by
  cases operation with
  | plant location key val =>
    exact WordHashCommonBackendBankFixed.plant_refines dataWidth base input.limit (selectedFrame destination input physical)
      destination input.packet (meaning location input physical) (meaning key input physical) (meaning val input physical)
      state physical.core h hi
  | close =>
    have he : bodyInput destination .close input physical=
      WordHashMaterializedSetup.source input.limit (selectedFrame destination input physical) physical.core.store.heap
        input.packet (WordHashControlFrames.live (selectedFrame destination input physical) destination)
        (word dataWidth 0) (word dataWidth 0) := by cases destination <;> rfl
    rw [he] at hi
    exact WordHashCommonBackendBankFixed.close_refines dataWidth base input.limit (selectedFrame destination input physical)
      destination input.packet state physical.core h hi

def finish (dataWidth : Nat) (destination : Bool) (prepared : State dataWidth×Nat)
    (changed : WordHashCommonBackendBankState.Live dataWidth×Nat) : State dataWidth×Nat :=
  let adapted:=WordHashCommonBackendOwnedCaller.withIngress dataWidth prepared.1 (changed.1.val,changed.2)
  let recorded:=WordHashCommonBackendCounterResult.profile dataWidth destination adapted.1.current.control
  let current:=WordHashCommonBackendControlLimit.replaceControl dataWidth adapted.1.current recorded
  ({adapted.1 with current:=current.1},prepared.2+adapted.2+current.2)

theorem finish_correct_cost (dataWidth : Nat) (destination : Bool) (prepared : State dataWidth×Nat)
    (changed : WordHashCommonBackendBankState.Live dataWidth×Nat) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (after : WordHashPhysicalStack.State dataWidth)
    (h : Rep prepared.1.current.control physical) (owned : OwnedRep prepared.1 input)
    (hc : WordHashCommonBackendCore.CoreRep dataWidth changed.1.val.backend after)
    (prior charge : Nat) (hp : prepared.2≤prior) (hn : changed.2≤charge) :
    Rep (finish dataWidth destination prepared changed).1.current.control
      (WordHashCommonBackendCounterResult.reference destination {physical with core:=after}) ∧
    Cache dataWidth (finish dataWidth destination prepared changed).1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth destination prepared changed).1 input ∧
    (finish dataWidth destination prepared changed).2≤prior+charge+12 := by
  let adapted:=WordHashCommonBackendOwnedCaller.withIngress dataWidth prepared.1 (changed.1.val,changed.2)
  have ha:=WordHashCommonBackendOwnedRefresh.with_ingress_rep dataWidth prepared.1 (changed.1.val,changed.2) physical after h hc
  have hr:=WordHashCommonBackendCounterResult.profile_refines dataWidth destination adapted.1.current.control
    {physical with core:=after} ha changed.1.property.1
  exact ⟨hr.1,hr.2.1,owned,Nat.add_le_add (Nat.add_le_add hp hn) hr.2.2⟩

def preparedLive (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : State dataWidth)
    (ready : Ready dataWidth state) : WordHashCommonBackendBankState.Live dataWidth :=
  ⟨(WordHashCommonBackendOwnedInput.produce dataWidth (plan destination operation) state).1.current.control.bank.bank,
    WordHashCommonBackendOwnedMaterialized.prepare_bank_ready dataWidth destination (fuel destination operation)
      (argument operation) (next operation) (.stored (.argument .live)) state ready⟩

def body (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : State dataWidth)
    (ready : Ready dataWidth state) : State dataWidth×Nat :=
  finish dataWidth destination (WordHashCommonBackendOwnedInput.produce dataWidth (plan destination operation) state)
    (bankRun dataWidth destination operation (preparedLive dataWidth destination operation state ready))

theorem body_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (operation : Operation)
    (state : State dataWidth) (ready : Ready dataWidth state) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (body dataWidth destination operation state ready).1.current.control (bodyReference base destination operation input physical) ∧
    Cache dataWidth (body dataWidth destination operation state ready).1.current.control.bank.bank.backend ∧
    OwnedRep (body dataWidth destination operation state ready).1 input ∧
    (body dataWidth destination operation state ready).2≤174+bodyBound operation+12 := by
  have hp:=WordHashCommonBackendOwnedMaterialized.prepare_refines dataWidth destination (fuel destination operation)
    (argument operation) (next operation) (.stored (.argument .live)) state input physical h cache owned
  have hb:=bank_refines dataWidth base destination operation (preparedLive dataWidth destination operation state ready)
    input physical hp.1.1 hp.2.2.2.1
  exact finish_correct_cost dataWidth destination
    (WordHashCommonBackendOwnedInput.produce dataWidth (plan destination operation) state)
    (bankRun dataWidth destination operation (preparedLive dataWidth destination operation state ready))
    input physical _ hp.1 hp.2.2.1 hb.1 174 (bodyBound operation) hp.2.2.2.2 hb.2

theorem body_ready (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : State dataWidth)
    (ready : Ready dataWidth state) : Ready dataWidth (body dataWidth destination operation state ready).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=body_correct_cost dataWidth (word dataWidth 0) destination operation state ⟨cache,input,physical,h,owned⟩
    input physical h cache owned
  exact ⟨hp.2.1,input,bodyReference (word dataWidth 0) destination operation input physical,hp.1,hp.2.2.1⟩

def reference {dataWidth : Nat} (base : Word dataWidth) (destination : Bool) (operation : Operation)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  bodyReference base destination operation input (WordHashCommonBackendOwnedRefresh.reference destination input physical)

def StableOperation : Operation→Prop
  | .plant location key val => Stable location ∧ Stable key ∧ Stable val
  | .close => True

theorem reference_core (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (operation : Operation)
    (stable : StableOperation operation) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    (reference base destination operation input physical).core=
      (match operation with
       | .plant location key val => WordHashPhysicalErase.plant base.val input.limit input.frame destination
           (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet
           (meaning location input physical) (meaning key input physical) (meaning val input physical) physical.core
       | .close => WordHashPhysicalErase.close base.val input.limit input.frame destination
           (value physical (headCounter destination)) (value physical (liveCounter destination)) input.packet physical.core) := by
  cases operation with
  | plant location key val =>
    simp only [reference,bodyReference,WordHashCommonBackendCounterResult.reference_core,bodyCore,
      WordHashCommonBackendOwnedEraseUnlink.selected_after_refresh]
    rw [WordHashCommonBackendOwnedEraseUnlink.stable_meaning dataWidth destination location stable.1,
      WordHashCommonBackendOwnedEraseUnlink.stable_meaning dataWidth destination key stable.2.1,
      WordHashCommonBackendOwnedEraseUnlink.stable_meaning dataWidth destination val stable.2.2]
    unfold WordHashPhysicalErase.plant
    dsimp only
    rw [WordHashCommonBackendOwnedEraseUnlink.refresh_frame]
    rfl
  | close =>
    simp only [reference,bodyReference,WordHashCommonBackendCounterResult.reference_core,bodyCore,
      WordHashCommonBackendOwnedEraseUnlink.selected_after_refresh]
    unfold WordHashPhysicalErase.close
    dsimp only
    rw [WordHashCommonBackendOwnedEraseUnlink.refresh_frame]
    rfl

def run (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : State dataWidth)
    (ready : Ready dataWidth state) : State dataWidth×Nat :=
  let refreshed:=WordHashCommonBackendOwnedRefresh.run dataWidth destination state ready
  let changed:=body dataWidth destination operation refreshed.1
    (WordHashCommonBackendOwnedRefresh.run_ready dataWidth destination state ready)
  (changed.1,refreshed.2+changed.2)

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (operation : Operation)
    (state : State dataWidth) (ready : Ready dataWidth state) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run dataWidth destination operation state ready).1.current.control (reference base destination operation input physical) ∧
    Cache dataWidth (run dataWidth destination operation state ready).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth destination operation state ready).1 input ∧
    (run dataWidth destination operation state ready).2≤
      (174+(474+WordHashCommonROMNativeCall.allowance+WordHashCommonROMNativeCall.allowance))+(174+bodyBound operation+12) := by
  have hr:=WordHashCommonBackendOwnedRefresh.run_correct_cost dataWidth destination state ready input physical h cache owned
  have hb:=body_correct_cost dataWidth base destination operation
    (WordHashCommonBackendOwnedRefresh.run dataWidth destination state ready).1
    (WordHashCommonBackendOwnedRefresh.run_ready dataWidth destination state ready) input
    (WordHashCommonBackendOwnedRefresh.reference destination input physical) hr.1 hr.2.1 hr.2.2.1
  exact ⟨hb.1,hb.2.1,hb.2.2.1,Nat.add_le_add hr.2.2.2 hb.2.2.2⟩

theorem run_ready (dataWidth : Nat) (destination : Bool) (operation : Operation) (state : State dataWidth)
    (ready : Ready dataWidth state) : Ready dataWidth (run dataWidth destination operation state ready).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth (word dataWidth 0) destination operation state ⟨cache,input,physical,h,owned⟩
    input physical h cache owned
  exact ⟨hp.2.1,input,reference (word dataWidth 0) destination operation input physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedFixed
