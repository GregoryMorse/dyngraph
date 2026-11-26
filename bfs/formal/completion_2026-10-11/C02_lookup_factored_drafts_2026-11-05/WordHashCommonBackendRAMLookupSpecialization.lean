module
public import WordHashCommonBackendRAMLookupObservation
public import WordHashCommonBackendRAMLookupAdvance

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMLookupSpecialization
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonBackendCPUPrimitive (ordinary)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUTarget.compile

theorem sequence (dataWidth : Nat) (first : WordHashCommonBackendCPUTarget.Program dataWidth)
    (state : State (layout dataWidth budget)) :
    WordHashCommonBackendRAMLookupObservation.observe dataWidth (WordHashCommonBackendCPUTarget.execute
      (.sequence first (.sequence (WordHashCommonBackendRAMLookupAdvance.writeCode dataWidth .next 0)
        (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth (ordinary .tag) (ordinary .next))))) state)=
      WordHashCommonBackendRAMLookupComposition.finish dataWidth (WordHashCommonBackendCPUTarget.execute first state) := by
  exact WordHashCommonBackendRAMLookupObservation.sequence dataWidth first state

end DynamicLexBFS.WordHashCommonBackendRAMLookupSpecialization
