module
public import WordHashCommonBackendRAMWordBranch
public import WordHashCommonBackendRAMUnlinkFlowMap

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMResumeTemplate
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonBackendCPUTarget (Program)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

structure Code (dataWidth : Nat) where
  pop : Program dataWidth
  pair : Program dataWidth
  back : Program dataWidth
  restore : Program dataWidth
  write : Program dataWidth

def code (dataWidth : Nat) (blocks : Code dataWidth) : Program dataWidth :=
  .sequence blocks.pop (WordHashCommonBackendRAMWordBranch.code dataWidth blocks.pair .equal
    blocks.back (.sequence blocks.restore blocks.write))

def flow {S : Type} (pop back restore write : S→S×Nat) (pair : S→(S×Bool)×Nat) (state : S) : S×Nat :=
  let popped:=pop state
  let checked:=pair popped.1
  if checked.1.2 then
    let moved:=back checked.1.1
    (moved.1,popped.2+checked.2+moved.2)
  else
    let restored:=restore checked.1.1
    let moved:=write restored.1
    (moved.1,popped.2+checked.2+restored.2+moved.2)

def measureCode (dataWidth : Nat) (blocks : Code dataWidth) (state : State (layout dataWidth budget)) :=
  WordHashCommonBackendCPUTarget.execute (code dataWidth blocks) state

theorem execute_eq (dataWidth : Nat) (blocks : Code dataWidth) (state : State (layout dataWidth budget)) :
    measureCode dataWidth blocks state=flow
      (WordHashCommonBackendCPUTarget.execute blocks.pop) (WordHashCommonBackendCPUTarget.execute blocks.back)
      (WordHashCommonBackendCPUTarget.execute blocks.restore) (WordHashCommonBackendCPUTarget.execute blocks.write)
      (WordHashCommonBackendRAMWordBranch.observe dataWidth blocks.pair .equal) state := by
  simp only [measureCode,code,WordHashCommonBackendCPUTarget.execute,
    WordHashCommonBackendRAMWordBranch.execute_eq,flow]
  split <;> simp_all only [Nat.add_assoc]

theorem map_flow {A B : Type} (project : A→B) (pop back restore write : A→A×Nat)
    (pair : A→(A×Bool)×Nat) (rawPop rawBack rawRestore rawWrite : B→B×Nat) (rawPair : B→(B×Bool)×Nat)
    (popEq : ∀ current,WordHashCommonBackendRAMUnlinkFlowMap.action project (pop current)=rawPop (project current))
    (backEq : ∀ current,WordHashCommonBackendRAMUnlinkFlowMap.action project (back current)=rawBack (project current))
    (restoreEq : ∀ current,WordHashCommonBackendRAMUnlinkFlowMap.action project (restore current)=rawRestore (project current))
    (writeEq : ∀ current,WordHashCommonBackendRAMUnlinkFlowMap.action project (write current)=rawWrite (project current))
    (pairEq : ∀ current,WordHashCommonBackendRAMUnlinkFlowMap.guard project (pair current)=rawPair (project current))
    (state : A) :
    WordHashCommonBackendRAMUnlinkFlowMap.action project (flow pop back restore write pair state)=
      flow rawPop rawBack rawRestore rawWrite rawPair (project state) := by
  simp only [flow,←popEq,←pairEq,←backEq,←restoreEq,←writeEq,
    WordHashCommonBackendRAMUnlinkFlowMap.action,WordHashCommonBackendRAMUnlinkFlowMap.guard]
  split <;> rfl

end DynamicLexBFS.WordHashCommonBackendRAMResumeTemplate
