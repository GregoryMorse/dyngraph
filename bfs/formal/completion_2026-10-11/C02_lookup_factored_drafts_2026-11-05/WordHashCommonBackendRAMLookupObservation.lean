module
public import WordHashCommonBackendRAMLookupComposition

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMLookupObservation
open WordHashLookupPacket (word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonBackendCPUPrimitive (ordinary)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUTarget.compile

def observe (dataWidth : Nat) (moved : State (layout dataWidth budget) × Nat) :=
  ((moved.1,WordHashCommonPrimitive.compare .equal
    (moved.1.core.registers .y) (moved.1.core.registers .z)),moved.2+1)

theorem sequence (dataWidth : Nat) (first : WordHashCommonBackendCPUTarget.Program dataWidth)
    (state : State (layout dataWidth budget)) :
    observe dataWidth (WordHashCommonBackendCPUTarget.execute
      (.sequence first (.sequence
        (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.atom dataWidth
          (.literal .next (word (WordHashCommonLayout.width (layout dataWidth budget)) 0))))
        (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth (ordinary .tag) (ordinary .next))))) state)=
      WordHashCommonBackendRAMLookupComposition.finish dataWidth (WordHashCommonBackendCPUTarget.execute first state) := by
  exact WordHashCommonBackendRAMLookupComposition.sequence dataWidth first state

end DynamicLexBFS.WordHashCommonBackendRAMLookupObservation
