module
public import WordHashCommonBackendCPURoundRuntime

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMLookupComposition
open WordHashLookupPacket (word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonBackendCPUPrimitive (ordinary)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUTarget.compile

def finish (dataWidth : Nat) (moved : State (layout dataWidth budget) × Nat) :=
  let checked:=WordHashCommonBackendCPUControlLiteral.test dataWidth moved.1
  (checked.1,moved.2+checked.2)

theorem sequence (dataWidth : Nat) (first : WordHashCommonBackendCPUTarget.Program dataWidth)
    (state : State (layout dataWidth budget)) :
    (let moved:=WordHashCommonBackendCPUTarget.execute
      (.sequence first (.sequence
        (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.atom dataWidth
          (.literal .next (word (WordHashCommonLayout.width (layout dataWidth budget)) 0))))
        (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth (ordinary .tag) (ordinary .next))))) state
     ((moved.1,WordHashCommonPrimitive.compare .equal
       (moved.1.core.registers .y) (moved.1.core.registers .z)),moved.2+1))=
      finish dataWidth (WordHashCommonBackendCPUTarget.execute first state) := by
  rfl

theorem reference (dataWidth : Nat) (base : WordHashLookupPacket.Word dataWidth)
    (state : State (layout dataWidth budget)) :
    WordHashCommonBackendCPULookupRound.profile dataWidth base state=
      finish dataWidth (WordHashCommonBackendCPULookupRound.advance dataWidth base state) := by
  rfl

end DynamicLexBFS.WordHashCommonBackendRAMLookupComposition
