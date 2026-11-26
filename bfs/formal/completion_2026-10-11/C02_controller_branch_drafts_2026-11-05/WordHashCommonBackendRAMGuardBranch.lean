module
public import WordHashCommonBackendCPURoundRuntime

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMGuardBranch
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonBackendCPUTarget (Program)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUTarget.compile

-- C02.2b: consume the actual guard through a RAM comparison and branch.
def guardCode (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat) : Program dataWidth :=
  .sequence (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendGuard.program dataWidth location literal))
    (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth
      (WordHashCommonBackendCPUPrimitive.ordinary .x) (WordHashCommonBackendCPUPrimitive.ordinary .y)))

def code (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat)
    (comparison : WordHashCommonPrimitive.Comparison) (yes no : Program dataWidth) : Program dataWidth :=
  .sequence (guardCode dataWidth location literal) (.branch comparison .y .z yes no)

theorem run_eq (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat)
    (comparison : WordHashCommonPrimitive.Comparison) (yes no : Program dataWidth)
    (state : State (layout dataWidth budget)) :
    WordHashCommonBackendCPUTargetRuntime.run (code dataWidth location literal comparison yes no) state=
      let tested:=WordHashCommonBackendCPURoundRuntime.guard dataWidth location literal comparison state
      if tested.2 then WordHashCommonBackendCPUTargetRuntime.run yes tested.1
      else WordHashCommonBackendCPUTargetRuntime.run no tested.1 := by
  rfl

theorem execute_eq (dataWidth : Nat) (location : WordHashCallerIR.Location) (literal : Nat)
    (comparison : WordHashCommonPrimitive.Comparison) (yes no : Program dataWidth)
    (state : State (layout dataWidth budget)) :
    WordHashCommonBackendCPUTarget.execute (code dataWidth location literal comparison yes no) state=
      let tested:=WordHashCommonBackendCPUGuard.profile dataWidth location literal comparison state
      let selected:=if tested.1.2 then WordHashCommonBackendCPUTarget.execute yes tested.1.1
        else WordHashCommonBackendCPUTarget.execute no tested.1.1
      (selected.1,tested.2+selected.2) := by
  let checked:=WordHashCommonBackendCPUTarget.execute
    (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendGuard.program dataWidth location literal)) state
  let staged:=WordHashCommonBackendCPUTarget.execute
    (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth
      (WordHashCommonBackendCPUPrimitive.ordinary .x)
      (WordHashCommonBackendCPUPrimitive.ordinary .y))) checked.1
  let selected:=if WordHashCommonPrimitive.compare comparison
      (staged.1.core.registers .y) (staged.1.core.registers .z)
    then WordHashCommonBackendCPUTarget.execute yes staged.1
    else WordHashCommonBackendCPUTarget.execute no staged.1
  change (selected.1,(checked.2+staged.2)+(1+selected.2))=
    (selected.1,(checked.2+staged.2+1)+selected.2)
  exact congrArg (fun charge=>(selected.1,charge))
    (Nat.add_assoc (checked.2+staged.2) 1 selected.2).symm

end DynamicLexBFS.WordHashCommonBackendRAMGuardBranch
