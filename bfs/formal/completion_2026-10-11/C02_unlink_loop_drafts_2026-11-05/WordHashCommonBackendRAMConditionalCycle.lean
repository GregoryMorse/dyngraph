module
public import WordHashCommonBackendRAMLookupCycle
public import WordHashCommonBackendRAMUnlinkFlowMap

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMConditionalCycle
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonBackendCPUTarget (Program)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

-- C02-A: a finite prepared word comparison, then halt or a finite continuation.
structure Code (dataWidth : Nat) where
  test : WordHashCommonBackendRAMLookupCycle.Code dataWidth
  more : Program dataWidth

def testRun (dataWidth : Nat) (block : WordHashCommonBackendRAMLookupCycle.Code dataWidth)
    (state : State (layout dataWidth budget)) : State (layout dataWidth budget)×Bool :=
  let moved:=WordHashCommonBackendCPUTargetRuntime.run block.body state
  (moved,WordHashCommonPrimitive.compare block.comparison
    (moved.core.registers block.left) (moved.core.registers block.right))

def finish {S : Type} (checked : (S×Bool)×Nat) (more : S→S×Nat) : (S×Bool)×Nat :=
  if checked.1.2 then checked else
    let moved:=more checked.1.1
    ((moved.1,false),checked.2+moved.2)

def profile (dataWidth : Nat) (block : Code dataWidth) (state : State (layout dataWidth budget)) :=
  finish (WordHashCommonBackendRAMLookupCycle.measureCode dataWidth block.test state)
    (WordHashCommonBackendCPUTarget.execute block.more)

def run (dataWidth : Nat) (block : Code dataWidth) (state : State (layout dataWidth budget)) :=
  let checked:=testRun dataWidth block.test state
  if checked.2 then checked else
    (WordHashCommonBackendCPUTargetRuntime.run block.more checked.1,false)

theorem test_erasure (dataWidth : Nat) (block : WordHashCommonBackendRAMLookupCycle.Code dataWidth)
    (state : State (layout dataWidth budget)) :
    (WordHashCommonBackendRAMLookupCycle.measureCode dataWidth block state).1=testRun dataWidth block state := by
  simp only [WordHashCommonBackendRAMLookupCycle.measureCode,testRun,WordHashCommonBackendCPUTargetRuntime.erasure]

theorem erasure (dataWidth : Nat) (block : Code dataWidth) (state : State (layout dataWidth budget)) :
    (profile dataWidth block state).1=run dataWidth block state := by
  simp only [profile,finish,run]
  rw [test_erasure]
  split
  · exact test_erasure dataWidth block.test state
  · exact congrArg (fun moved=>(moved,false)) (WordHashCommonBackendCPUTargetRuntime.erasure block.more _)

theorem positive (dataWidth : Nat) (block : Code dataWidth) (state : State (layout dataWidth budget)) :
    1≤(profile dataWidth block state).2 := by
  have lower {S : Type} (checked : (S×Bool)×Nat) (more : S→S×Nat) (one : 1≤checked.2) :
      1≤(finish checked more).2 := by
    cases selected : checked.1.2 with
    | true => simpa only [finish,selected,ite_true] using one
    | false =>
      simp only [finish,selected,Bool.false_eq_true,ite_false]
      omega
  apply lower
  simp only [WordHashCommonBackendRAMLookupCycle.measureCode]
  omega

theorem map_finish {A B : Type} (project : A→B) (checked : (A×Bool)×Nat)
    (more : A→A×Nat) (raw : B→B×Nat)
    (mapped : ∀ current,WordHashCommonBackendRAMUnlinkFlowMap.action project (more current)=raw (project current)) :
    WordHashCommonBackendRAMUnlinkFlowMap.guard project (finish checked more)=
      finish (WordHashCommonBackendRAMUnlinkFlowMap.guard project checked) raw := by
  simp only [finish,WordHashCommonBackendRAMUnlinkFlowMap.guard]
  split
  · rename_i selected
    simp only [selected,ite_true]
  · rename_i selected
    simp only [selected,Bool.false_eq_true,ite_false,←mapped,WordHashCommonBackendRAMUnlinkFlowMap.action]

end DynamicLexBFS.WordHashCommonBackendRAMConditionalCycle
