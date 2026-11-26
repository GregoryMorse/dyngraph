module
public import WordHashCommonBackendRAMGuardBranch

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMWordBranch
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonBackendCPUTarget (Program)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

-- C02.2b: select a finite block by an actual comparison of hardware words.
def code (dataWidth : Nat) (preparation : Program dataWidth)
    (comparison : WordHashCommonPrimitive.Comparison) (yes no : Program dataWidth) : Program dataWidth :=
  .sequence preparation (.branch comparison .y .z yes no)

def observe (dataWidth : Nat) (preparation : Program dataWidth)
    (comparison : WordHashCommonPrimitive.Comparison) (state : State (layout dataWidth budget)) :
    (State (layout dataWidth budget) × Bool) × Nat :=
  let prepared:=WordHashCommonBackendCPUTarget.execute preparation state
  ((prepared.1,WordHashCommonPrimitive.compare comparison
    (prepared.1.core.registers .y) (prepared.1.core.registers .z)),prepared.2+1)

theorem execute_eq (dataWidth : Nat) (preparation : Program dataWidth)
    (comparison : WordHashCommonPrimitive.Comparison) (yes no : Program dataWidth)
    (state : State (layout dataWidth budget)) :
    WordHashCommonBackendCPUTarget.execute (code dataWidth preparation comparison yes no) state=
      let tested:=observe dataWidth preparation comparison state
      let selected:=if tested.1.2 then WordHashCommonBackendCPUTarget.execute yes tested.1.1
        else WordHashCommonBackendCPUTarget.execute no tested.1.1
      (selected.1,tested.2+selected.2) := by
  let prepared:=WordHashCommonBackendCPUTarget.execute preparation state
  let selected:=if WordHashCommonPrimitive.compare comparison
      (prepared.1.core.registers .y) (prepared.1.core.registers .z)
    then WordHashCommonBackendCPUTarget.execute yes prepared.1
    else WordHashCommonBackendCPUTarget.execute no prepared.1
  change (selected.1,prepared.2+(1+selected.2))=(selected.1,(prepared.2+1)+selected.2)
  exact congrArg (fun charge=>(selected.1,charge)) (Nat.add_assoc prepared.2 1 selected.2).symm

theorem run_eq (dataWidth : Nat) (preparation : Program dataWidth)
    (comparison : WordHashCommonPrimitive.Comparison) (yes no : Program dataWidth)
    (state : State (layout dataWidth budget)) :
    WordHashCommonBackendCPUTargetRuntime.run (code dataWidth preparation comparison yes no) state=
      let prepared:=WordHashCommonBackendCPUTargetRuntime.run preparation state
      if WordHashCommonPrimitive.compare comparison (prepared.core.registers .y) (prepared.core.registers .z)
      then WordHashCommonBackendCPUTargetRuntime.run yes prepared
      else WordHashCommonBackendCPUTargetRuntime.run no prepared := by
  rfl

end DynamicLexBFS.WordHashCommonBackendRAMWordBranch
