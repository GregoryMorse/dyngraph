module
public import WordHashCommonBackendRAMWordBranch
public import WordHashCommonBackendUnlinkFlow

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMUnlinkTemplate
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonBackendCPUTarget (Program)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

-- The fixed unlink decision tree has four word tests and five finite leaves.
structure Code (dataWidth : Nat) where
  fuel : Program dataWidth
  nullable : Program dataWidth
  missing : Program dataWidth
  matched : Program dataWidth
  load : Program dataWidth
  clear : Program dataWidth
  proceed : Program dataWidth
  done : Program dataWidth
  again : Program dataWidth

def code (dataWidth : Nat) (blocks : Code dataWidth) : Program dataWidth :=
  WordHashCommonBackendRAMWordBranch.code dataWidth blocks.fuel .equal blocks.done
    (WordHashCommonBackendRAMWordBranch.code dataWidth blocks.nullable .equal blocks.done
      (.sequence blocks.load
        (WordHashCommonBackendRAMWordBranch.code dataWidth blocks.missing .equal blocks.done
          (WordHashCommonBackendRAMWordBranch.code dataWidth blocks.matched .equal
            (.sequence blocks.clear blocks.done) (.sequence blocks.proceed blocks.again)))))

def measureCode (dataWidth : Nat) (blocks : Code dataWidth) (state : State (layout dataWidth budget)) :=
  WordHashCommonBackendCPUTarget.execute (code dataWidth blocks) state

def flow (dataWidth : Nat) (blocks : Code dataWidth) (state : State (layout dataWidth budget)) :=
  WordHashCommonBackendUnlinkFlow.flow
    (WordHashCommonBackendRAMWordBranch.observe dataWidth blocks.fuel .equal)
    (WordHashCommonBackendRAMWordBranch.observe dataWidth blocks.nullable .equal)
    (WordHashCommonBackendRAMWordBranch.observe dataWidth blocks.missing .equal)
    (WordHashCommonBackendRAMWordBranch.observe dataWidth blocks.matched .equal)
    (WordHashCommonBackendCPUTarget.execute blocks.load) (WordHashCommonBackendCPUTarget.execute blocks.clear)
    (WordHashCommonBackendCPUTarget.execute blocks.proceed) (WordHashCommonBackendCPUTarget.execute blocks.done)
    (WordHashCommonBackendCPUTarget.execute blocks.again) state

theorem execute_eq (dataWidth : Nat) (blocks : Code dataWidth) (state : State (layout dataWidth budget)) :
    measureCode dataWidth blocks state=flow dataWidth blocks state := by
  simp only [measureCode,code,flow,WordHashCommonBackendRAMWordBranch.execute_eq,
    WordHashCommonBackendUnlinkFlow.flow,WordHashCommonBackendCPUTarget.execute]
  split
  · simp_all only []
  · split
    · simp_all only [Nat.add_assoc]
    · split
      · simp_all only [Nat.add_assoc]
      · split <;> simp_all only [Nat.add_assoc]

end DynamicLexBFS.WordHashCommonBackendRAMUnlinkTemplate
