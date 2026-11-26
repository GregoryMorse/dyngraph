module
public import WordHashCommonBackendRAMUnlinkDescentCycle
public import WordHashCommonBackendRAMResumeProgram
public import WordHashCommonBackendCPUUnwindStep

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMUnwindComposition
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonBackendCPUUnwindDomain (Live)
open WordHashCommonBackendCPUTarget (Program)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

theorem sequence_map {A B : Type} (project : A→B) (first : A×Nat) (second : A→A×Nat)
    (rawFirst : B×Nat) (rawSecond : B→B×Nat)
    (firstEq : WordHashCommonBackendRAMUnlinkFlowMap.action project first=rawFirst)
    (secondEq : ∀ current,WordHashCommonBackendRAMUnlinkFlowMap.action project (second current)=rawSecond (project current)) :
    WordHashCommonBackendRAMUnlinkFlowMap.action project ((second first.1).1,first.2+(second first.1).2)=
      ((rawSecond rawFirst.1).1,rawFirst.2+(rawSecond rawFirst.1).2) := by
  simp only [←firstEq,←secondEq,WordHashCommonBackendRAMUnlinkFlowMap.action]

theorem repack {A : Type} (value : A×Nat) (output : A) (same : value.1=output) :
    (output,value.2)=value := by
  apply Prod.ext
  · exact same.symm
  · rfl

theorem resume_code (dataWidth : Nat) (base : Word dataWidth) :
    WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendRAMResumeProgram.code dataWidth base)=
      WordHashCommonBackendRAMResumeProgram.profile dataWidth base := by
  unfold WordHashCommonBackendRAMResumeProgram.profile WordHashCommonBackendRAMResumeProgram.code
    WordHashCommonBackendRAMResumeTemplate.measureCode
  rfl

theorem resume_map (dataWidth : Nat) (base : Word dataWidth) (current : Live dataWidth) :
    WordHashCommonBackendRAMUnlinkFlowMap.action (fun next : Live dataWidth=>next.val.val)
      (WordHashCommonBackendCPUUnwindDomain.resume dataWidth base current,
        (WordHashCommonBackendCPUResume.profile dataWidth base current.val).2)=
      WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendRAMResumeProgram.code dataWidth base) current.val.val := by
  have mapped:=congrArg (WordHashCommonBackendRAMUnlinkFlowMap.action Subtype.val)
    (repack _ _ (WordHashCommonBackendCPUResume.erasure dataWidth base current.val))
  change WordHashCommonBackendRAMUnlinkFlowMap.action Subtype.val
    (WordHashCommonBackendCPUResume.run dataWidth base current.val,
      (WordHashCommonBackendCPUResume.profile dataWidth base current.val).2)=_
  exact mapped.trans ((WordHashCommonBackendRAMResumeProgram.profile_eq dataWidth base current.val).symm.trans
    (congrFun (resume_code dataWidth base) current.val.val).symm)

theorem depth_map (dataWidth : Nat) (state : Live dataWidth) :
    WordHashCommonBackendRAMUnlinkFlowMap.action (fun next : Live dataWidth=>next.val.val)
      (WordHashCommonBackendCPUUnwindDomain.down dataWidth state,
        (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendRAMUnlinkDescentCycle.depthCode dataWidth false) state.val.val).2)=
      WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendRAMUnlinkDescentCycle.depthCode dataWidth false) state.val.val := by
  exact WordHashCommonBackendRAMUnlinkDescentCycle.depth_map dataWidth false state.val

theorem execute_sequence (dataWidth : Nat) (first second : Program dataWidth) (state : State (layout dataWidth budget)) :
    WordHashCommonBackendCPUTarget.execute (.sequence first second) state=
      ((WordHashCommonBackendCPUTarget.execute second (WordHashCommonBackendCPUTarget.execute first state).1).1,
        (WordHashCommonBackendCPUTarget.execute first state).2+
          (WordHashCommonBackendCPUTarget.execute second (WordHashCommonBackendCPUTarget.execute first state).1).2) := by
  rfl

theorem composed (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    WordHashCommonBackendRAMUnlinkFlowMap.action (fun next : Live dataWidth=>next.val.val)
      (WordHashCommonBackendCPUUnwindDomain.resume dataWidth base (WordHashCommonBackendCPUUnwindDomain.down dataWidth state),
        (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendRAMUnlinkDescentCycle.depthCode dataWidth false) state.val.val).2+
          (WordHashCommonBackendCPUResume.profile dataWidth base (WordHashCommonBackendCPUUnwindDomain.down dataWidth state).val).2)=
      WordHashCommonBackendCPUTarget.execute
        (.sequence (WordHashCommonBackendRAMUnlinkDescentCycle.depthCode dataWidth false)
          (WordHashCommonBackendRAMResumeProgram.code dataWidth base)) state.val.val := by
  have scalar {A B : Type} (project : A→B) (before after : A) (spent tail : Nat)
      (rawFirst : B×Nat) (rawMore : B→B×Nat)
      (firstEq : WordHashCommonBackendRAMUnlinkFlowMap.action project (before,spent)=rawFirst)
      (secondEq : WordHashCommonBackendRAMUnlinkFlowMap.action project (after,tail)=rawMore (project before)) :
      WordHashCommonBackendRAMUnlinkFlowMap.action project (after,spent+tail)=
        ((rawMore rawFirst.1).1,rawFirst.2+(rawMore rawFirst.1).2) := by
    simp only [←firstEq,←secondEq,WordHashCommonBackendRAMUnlinkFlowMap.action]
  have mapped:=scalar (fun next : Live dataWidth=>next.val.val)
    (WordHashCommonBackendCPUUnwindDomain.down dataWidth state)
    (WordHashCommonBackendCPUUnwindDomain.resume dataWidth base (WordHashCommonBackendCPUUnwindDomain.down dataWidth state))
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendRAMUnlinkDescentCycle.depthCode dataWidth false) state.val.val).2
    (WordHashCommonBackendCPUResume.profile dataWidth base (WordHashCommonBackendCPUUnwindDomain.down dataWidth state).val).2
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendRAMUnlinkDescentCycle.depthCode dataWidth false) state.val.val)
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendRAMResumeProgram.code dataWidth base))
    (depth_map dataWidth state) (resume_map dataWidth base (WordHashCommonBackendCPUUnwindDomain.down dataWidth state))
  exact mapped.trans (execute_sequence dataWidth (WordHashCommonBackendRAMUnlinkDescentCycle.depthCode dataWidth false)
    (WordHashCommonBackendRAMResumeProgram.code dataWidth base) state.val.val).symm

end DynamicLexBFS.WordHashCommonBackendRAMUnwindComposition
