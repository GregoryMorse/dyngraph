module
public import WordHashCommonBackendCPUInitializeRaw
public import WordHashCommonBackendCPUInitializeReturn
public import WordHashCommonBackendCPUStepEnter
public import WordHashCommonBackendOwnedInitializeFull

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInitializeFull
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUStepEnter.run WordHashCommonBackendCPUInitializeRaw.run WordHashCommonBackendCPUInitializeReturn.run

def entered (dataWidth : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUStepEnter.run dataWidth limit frame scratch draw state valid

def initialized (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUInitializeRaw.run dataWidth base frame draw (entered dataWidth limit frame scratch draw state valid) (WordHashCommonBackendCPUStepEnter.valid_after dataWidth limit frame scratch draw state valid)

def run (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  (WordHashCommonBackendCPUInitializeReturn.run dataWidth (initialized dataWidth base limit frame scratch draw state valid).2
    (initialized dataWidth base limit frame scratch draw state valid).1
    (WordHashCommonBackendCPUInitializeRaw.valid_after dataWidth base frame draw (entered dataWidth limit frame scratch draw state valid) (WordHashCommonBackendCPUStepEnter.valid_after dataWidth limit frame scratch draw state valid)),
    (initialized dataWidth base limit frame scratch draw state valid).2)

def charge (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUStepEnter.charge dataWidth limit frame scratch draw state valid+
    WordHashCommonBackendCPUInitializeRaw.charge dataWidth base frame draw (entered dataWidth limit frame scratch draw state valid) (WordHashCommonBackendCPUStepEnter.valid_after dataWidth limit frame scratch draw state valid)+
    WordHashCommonBackendCPUInitializeReturn.charge dataWidth (initialized dataWidth base limit frame scratch draw state valid).2 (initialized dataWidth base limit frame scratch draw state valid).1
      (WordHashCommonBackendCPUInitializeRaw.valid_after dataWidth base frame draw (entered dataWidth limit frame scratch draw state valid) (WordHashCommonBackendCPUStepEnter.valid_after dataWidth limit frame scratch draw state valid))

def bound : Nat := 3525+WordHashCommonBackendCPUInitializeRaw.bound+WordHashCommonBackendCPUInitializeReturn.bound

theorem correct_cost (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth base limit frame scratch draw state valid).1 (WordHashCommonBackendOwnedInitializeFull.outputInput base limit frame scratch draw input physical)
      (WordHashCommonBackendOwnedInitializeFull.reference base limit frame scratch draw input physical).1 ∧
      (run dataWidth base limit frame scratch draw state valid).2=(WordHashCommonBackendOwnedInitializeFull.reference base limit frame scratch draw input physical).2 ∧
      charge dataWidth base limit frame scratch draw state valid≤bound := by
  have entry:=WordHashCommonBackendCPUStepEnter.correct_cost dataWidth limit frame scratch draw state valid view input physical bank control cache owned
  obtain ⟨first,b,c,k,o⟩:=entry.1
  have middle:=WordHashCommonBackendCPUInitializeRaw.correct_cost dataWidth base frame draw (entered dataWidth limit frame scratch draw state valid)
    (WordHashCommonBackendCPUStepEnter.valid_after dataWidth limit frame scratch draw state valid) first input (WordHashCommonBackendOwnedInitializeFull.enteredReference limit frame scratch draw physical) b c k o hword
  obtain ⟨second,sb,sc,sk,so⟩:=middle.1
  have returned:=WordHashCommonBackendCPUInitializeReturn.correct_cost dataWidth (initialized dataWidth base limit frame scratch draw state valid).2 (initialized dataWidth base limit frame scratch draw state valid).1
    (WordHashCommonBackendCPUInitializeRaw.valid_after dataWidth base frame draw (entered dataWidth limit frame scratch draw state valid) (WordHashCommonBackendCPUStepEnter.valid_after dataWidth limit frame scratch draw state valid))
    second input (WordHashCommonBackendOwnedInitializeFull.initializedReference base limit frame scratch draw physical).1 sb sc sk so
  have frameValue : (initialized dataWidth base limit frame scratch draw state valid).2=(WordHashCommonBackendOwnedInitializeFull.initializedReference base limit frame scratch draw physical).2 := middle.2.1
  have sameReference : WordHashCommonBackendOwnedInitializeReturn.reference (initialized dataWidth base limit frame scratch draw state valid).2 input
      (WordHashCommonBackendOwnedInitializeFull.initializedReference base limit frame scratch draw physical).1=
      (WordHashCommonBackendOwnedInitializeFull.reference base limit frame scratch draw input physical).1 := by rw [frameValue];rfl
  have sameInput : WordHashCommonBackendOwnedInitializeReturn.outputInput (initialized dataWidth base limit frame scratch draw state valid).2 input
      (WordHashCommonBackendOwnedInitializeFull.initializedReference base limit frame scratch draw physical).1=
      WordHashCommonBackendOwnedInitializeFull.outputInput base limit frame scratch draw input physical := by rw [frameValue];rfl
  rw [sameReference,sameInput] at returned
  have generic {S F : Type} (P : S→Prop) (state : S) (actual expected : F) (a b c ca cb cc : Nat)
      (hp : P state) (hv : actual=expected) (ha : a≤ca) (hb : b≤cb) (hc : c≤cc) :
      P (state,actual).1 ∧ (state,actual).2=expected ∧ a+b+c≤ca+cb+cc := by
    as_aux_lemma => exact ⟨hp,hv,Nat.add_le_add (Nat.add_le_add ha hb) hc⟩
  exact generic (fun next=>Result dataWidth next (WordHashCommonBackendOwnedInitializeFull.outputInput base limit frame scratch draw input physical)
      (WordHashCommonBackendOwnedInitializeFull.reference base limit frame scratch draw input physical).1)
    _ _ _ _ _ _ _ _ _ returned.1 frameValue entry.2 middle.2.2 returned.2

theorem valid_after (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth base limit frame scratch draw state valid).1 :=
  WordHashCommonBackendCPUInitializeReturn.valid_after dataWidth (initialized dataWidth base limit frame scratch draw state valid).2 (initialized dataWidth base limit frame scratch draw state valid).1
    (WordHashCommonBackendCPUInitializeRaw.valid_after dataWidth base frame draw (entered dataWidth limit frame scratch draw state valid) (WordHashCommonBackendCPUStepEnter.valid_after dataWidth limit frame scratch draw state valid))

theorem stored_actual (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (draw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (run dataWidth base limit frame scratch draw state valid).1.val.core.memory
      (WordHashPhysicalInitialize.initial base.val limit draw frame scratch physical.core) := by
  have correct:=correct_cost dataWidth base limit frame scratch draw state valid view input physical bank control cache owned hword
  obtain ⟨following,b,c,_,_⟩:=correct.1
  have same : (WordHashCommonBackendOwnedInitializeFull.reference base limit frame scratch draw input physical).1.core=
      WordHashPhysicalInitialize.initial base.val limit draw frame scratch physical.core := congrArg Prod.fst (WordHashCommonBackendOwnedInitializeFull.reference_actual dataWidth base limit frame scratch draw input physical)
  have actual:=WordHashCommonBackendCPUStoredCore.transport dataWidth _ following b _ c.1
  rw [same] at actual
  exact actual

end DynamicLexBFS.WordHashCommonBackendCPUInitializeFull
