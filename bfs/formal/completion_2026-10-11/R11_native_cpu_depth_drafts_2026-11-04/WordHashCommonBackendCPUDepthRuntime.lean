module
public import WordHashCommonBackendCPUDepthProgram

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUDepthRuntime
open WordHashLookupPacket (Word word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPULookupRound (Live fuel)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUDepthFields (Typed)
open WordHashCommonBackendCPUDepthProgram (code after)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

def raw (dataWidth : Nat) (up : Bool) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :=
  WordHashCommonBackendCPUTargetRuntime.run (.core (WordHashCommonBackendCPUProgram.compile (code dataWidth up))) physical

theorem erasure (dataWidth : Nat) (up : Bool) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
    (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile (code dataWidth up))) physical).1=raw dataWidth up physical :=
  WordHashCommonBackendCPUTargetRuntime.erasure _ _

theorem ready (dataWidth : Nat) (up : Bool) (state : Live dataWidth) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth (raw dataWidth up state.val) := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=WordHashCommonBackendCPUDepthProgram.bank_correct_cost dataWidth up state.val logical bank
  rw [erasure] at actual
  have preserved:=WordHashCommonBackendCPUDepthProgram.core_cache dataWidth up logical reference core cache
  exact ⟨after dataWidth up logical,reference,actual.1,preserved.1,preserved.2⟩

def run (dataWidth : Nat) (up : Bool) (state : Live dataWidth) : Live dataWidth :=
  ⟨raw dataWidth up state.val,ready dataWidth up state⟩

theorem correct_cost (dataWidth : Nat) (up : Bool) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (run dataWidth up state).val.core.memory (after dataWidth up logical) ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (after dataWidth up logical)) reference ∧
      Cache dataWidth (backend dataWidth (after dataWidth up logical)) ∧
      WordHashCommonBackendCPUDepthFields.frame dataWidth (after dataWidth up logical)=WordHashCommonBackendCPUDepthFields.frame dataWidth logical ∧
      (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile (code dataWidth up))) state.val).2=(if up then 29 else 30) := by
  have actual:=WordHashCommonBackendCPUDepthProgram.bank_correct_cost dataWidth up state.val logical bank
  rw [erasure] at actual
  have preserved:=WordHashCommonBackendCPUDepthProgram.core_cache dataWidth up logical reference core cache
  exact ⟨actual.1,preserved.1,preserved.2,WordHashCommonBackendCPUDepthProgram.frame _ _ _,actual.2⟩

theorem typed (dataWidth : Nat) (up : Bool) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) (initial : Typed dataWidth state.val depth) :
    Typed dataWidth (run dataWidth up state).val (word dataWidth (if up then depth.val+1 else depth.val-1)) := by
  have actual:=correct_cost dataWidth up state logical reference bank core cache
  apply (WordHashCommonBackendCPUDepthFields.typed_iff dataWidth _ _ _ actual.1).2
  exact WordHashCommonBackendCPUDepthProgram.typed_after dataWidth up logical reference depth core cache
    ((WordHashCommonBackendCPUDepthFields.typed_iff dataWidth _ _ _ bank).1 initial)

theorem fuel_unchanged (dataWidth : Nat) (up : Bool) (state : Live dataWidth) :
    fuel dataWidth (run dataWidth up state).val=fuel dataWidth state.val := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=correct_cost dataWidth up state logical reference bank core cache
  have before:=WordHashCommonBackendCPULookupRound.fuel_matches dataWidth state.val logical reference bank core
  have following:=WordHashCommonBackendCPULookupRound.fuel_matches dataWidth (run dataWidth up state).val
    (after dataWidth up logical) reference actual.1 actual.2.1
  exact following.trans before.symm

end DynamicLexBFS.WordHashCommonBackendCPUDepthRuntime
