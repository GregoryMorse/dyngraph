module
public import WordHashCommonBackendRAMUnlinkLeaves

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMUnlinkAdvance
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendRAMUnlinkLeaves (blocks)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

def code (dataWidth : Nat) (base : Word dataWidth) := WordHashCommonBackendRAMUnlinkTemplate.code dataWidth (blocks dataWidth base)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :=
  WordHashCommonBackendRAMUnlinkTemplate.measureCode dataWidth (blocks dataWidth base) state

def run (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :=
  WordHashCommonBackendCPUTargetRuntime.run (code dataWidth base) state

attribute [local irreducible] profile run blocks
  WordHashCommonBackendRAMUnlinkTemplate.measureCode
  WordHashCommonBackendRAMUnlinkTemplate.code
  WordHashCommonBackendCPUUnlinkAdvance.profile

theorem profile_eq (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    profile dataWidth base state.val=
      WordHashCommonBackendRAMUnlinkFlowMap.action Subtype.val
        (WordHashCommonBackendCPUUnlinkAdvance.profile dataWidth base state) := by
  have mapped:=WordHashCommonBackendRAMUnlinkFlowMap.map_flow
    (fun current : Live dataWidth=>current.val)
    (WordHashCommonBackendCPUUnlinkAdvance.guardProfile dataWidth (.argument .initialized))
    (WordHashCommonBackendCPUUnlinkAdvance.guardProfile dataWidth (.packet false .cursor))
    (WordHashCommonBackendCPUUnlinkAdvance.guardProfile dataWidth (.packet false .nodeTag))
    (WordHashCommonBackendCPUUnlinkAdvance.pairProfile dataWidth)
    (WordHashCommonBackendCPUUnlinkAdvance.kernelProfile dataWidth .recordLoad)
    (WordHashCommonBackendCPUUnlinkAdvance.kernelProfile dataWidth .unlinkClear)
    (WordHashCommonBackendCPUUnlinkAdvance.continueProfile dataWidth base)
    (WordHashCommonBackendCPUUnlinkAdvance.tagProfile dataWidth false)
    (WordHashCommonBackendCPUUnlinkAdvance.tagProfile dataWidth true)
    _ _ _ _ _ _ _ _ _
    (WordHashCommonBackendRAMUnlinkLeaves.guard_map dataWidth (.argument .initialized))
    (WordHashCommonBackendRAMUnlinkLeaves.guard_map dataWidth (.packet false .cursor))
    (WordHashCommonBackendRAMUnlinkLeaves.guard_map dataWidth (.packet false .nodeTag))
    (WordHashCommonBackendRAMUnlinkLeaves.pair_map dataWidth)
    (WordHashCommonBackendRAMUnlinkLeaves.kernel_map dataWidth .recordLoad)
    (WordHashCommonBackendRAMUnlinkLeaves.kernel_map dataWidth .unlinkClear)
    (WordHashCommonBackendRAMUnlinkLeaves.continue_map dataWidth base)
    (WordHashCommonBackendRAMUnlinkLeaves.tag_map dataWidth false)
    (WordHashCommonBackendRAMUnlinkLeaves.tag_map dataWidth true) state
  have same : WordHashCommonBackendRAMUnlinkFlowMap.action Subtype.val
      (WordHashCommonBackendCPUUnlinkAdvance.profile dataWidth base state)=
      WordHashCommonBackendRAMUnlinkTemplate.flow dataWidth (blocks dataWidth base) state.val := by
    simpa only [WordHashCommonBackendCPUUnlinkAdvance.profile,WordHashCommonBackendRAMUnlinkTemplate.flow,blocks,
      Bool.false_eq_true,ite_false,ite_true] using mapped
  simpa only [profile] using
    (WordHashCommonBackendRAMUnlinkTemplate.execute_eq dataWidth (blocks dataWidth base) state.val).trans same.symm

theorem erasure (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :
    (profile dataWidth base state).1=run dataWidth base state := by
  have generic (block : WordHashCommonBackendRAMUnlinkTemplate.Code dataWidth) :
      (WordHashCommonBackendRAMUnlinkTemplate.measureCode dataWidth block state).1=
        WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendRAMUnlinkTemplate.code dataWidth block) state := by
    simpa only [WordHashCommonBackendRAMUnlinkTemplate.measureCode] using
      WordHashCommonBackendCPUTargetRuntime.erasure (WordHashCommonBackendRAMUnlinkTemplate.code dataWidth block) state
  simpa only [profile,run,code] using generic (blocks dataWidth base)

theorem run_eq (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    run dataWidth base state.val=(WordHashCommonBackendCPUUnlinkAdvance.run dataWidth base state).val := by
  have first {A B : Type} (project : A→B) (left : B×Nat) (right : A×Nat)
      (same : left=WordHashCommonBackendRAMUnlinkFlowMap.action project right) :
      left.1=project right.1 := by
    exact congrArg Prod.fst same
  have same:=first Subtype.val _ _ (profile_eq dataWidth base state)
  exact (erasure dataWidth base state.val).symm.trans
    (same.trans (congrArg Subtype.val (WordHashCommonBackendCPUUnlinkAdvance.erasure dataWidth base state)))

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    run dataWidth base state.val=(WordHashCommonBackendCPUUnlinkAdvance.run dataWidth base state).val ∧
      (profile dataWidth base state.val).2=WordHashCommonBackendCPUUnlinkAdvance.charge dataWidth base state := by
  have second {A B : Type} (project : A→B) (left : B×Nat) (right : A×Nat)
      (same : left=WordHashCommonBackendRAMUnlinkFlowMap.action project right) :
      left.2=right.2 := by
    exact congrArg Prod.snd same
  have counter_function : WordHashCommonBackendCPUUnlinkAdvance.charge=
      (fun (width : Nat) (origin : Word width) (current : Live width)=>
        (WordHashCommonBackendCPUUnlinkAdvance.profile width origin current).2) := by
    rfl
  have counter_eq:=congrFun (congrFun (congrFun counter_function dataWidth) base) state
  exact ⟨run_eq dataWidth base state,
    (second Subtype.val _ _ (profile_eq dataWidth base state)).trans counter_eq.symm⟩

end DynamicLexBFS.WordHashCommonBackendRAMUnlinkAdvance
