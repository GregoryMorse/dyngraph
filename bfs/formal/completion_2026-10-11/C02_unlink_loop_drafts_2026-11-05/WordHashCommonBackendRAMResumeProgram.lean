module
public import WordHashCommonBackendRAMResumeTemplate
public import WordHashCommonBackendCPUResume

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMResumeProgram
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashInteriorUnlinkCost (popCode backCode restoreCode)
open WordHashCommonBackendUnlinkLocal (pop_supported back_supported restore_supported)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUTarget.compile

def listCode (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly source) :=
  WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendStackLists.compile dataWidth base source supported)

def pairCode (dataWidth : Nat) : WordHashCommonBackendCPUTarget.Program dataWidth :=
  .sequence (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendCPUPairGuard.program dataWidth
    (.register (.packet false .cursor)) (.saved .next)))
    (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth
      (WordHashCommonBackendCPUPrimitive.ordinary .x) (WordHashCommonBackendCPUPrimitive.ordinary .y)))

def blocks (dataWidth : Nat) (base : Word dataWidth) : WordHashCommonBackendRAMResumeTemplate.Code dataWidth :=
  ⟨listCode dataWidth base popCode pop_supported,pairCode dataWidth,
    listCode dataWidth base backCode back_supported,listCode dataWidth base restoreCode restore_supported,
    WordHashCommonBackendCPUTarget.compile (.callback (.kernel .unlinkWrite))⟩

def code (dataWidth : Nat) (base : Word dataWidth) := WordHashCommonBackendRAMResumeTemplate.code dataWidth (blocks dataWidth base)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :=
  WordHashCommonBackendRAMResumeTemplate.measureCode dataWidth (blocks dataWidth base) state

def run (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :=
  WordHashCommonBackendCPUTargetRuntime.run (code dataWidth base) state

theorem list_map (dataWidth : Nat) (base : Word dataWidth) (source : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly source) (state : Live dataWidth) :
    WordHashCommonBackendRAMUnlinkFlowMap.action Subtype.val
      (WordHashCommonBackendCPUResume.listProfile dataWidth base source supported state)=
      WordHashCommonBackendCPUTarget.execute (listCode dataWidth base source supported) state.val := by
  apply Prod.ext
  · exact (WordHashCommonBackendCPUTargetRuntime.erasure _ state.val).symm
  · rfl

theorem pair_map (dataWidth : Nat) (state : Live dataWidth) :
    WordHashCommonBackendRAMUnlinkFlowMap.guard Subtype.val
      (WordHashCommonBackendCPUResume.pairProfile dataWidth state)=
      WordHashCommonBackendRAMWordBranch.observe dataWidth (pairCode dataWidth) .equal state.val := by
  apply Prod.ext
  · change WordHashCommonBackendCPUPairGuard.raw dataWidth
      (.register (.packet false .cursor)) (.saved .next) .equal state.val=
        (WordHashCommonBackendCPUPairGuard.profile dataWidth
          (.register (.packet false .cursor)) (.saved .next) .equal state.val).1
    exact (WordHashCommonBackendCPUPairGuard.erasure _ _ _ _ _).symm
  · rfl

theorem kernel_map (dataWidth : Nat) (state : Live dataWidth) :
    WordHashCommonBackendRAMUnlinkFlowMap.action Subtype.val
      (WordHashCommonBackendCPUResume.kernelProfile dataWidth state)=
      WordHashCommonBackendCPUTarget.execute
        (WordHashCommonBackendCPUTarget.compile (.callback (.kernel .unlinkWrite))) state.val := by
  apply Prod.ext
  · exact (WordHashCommonBackendCPUTargetRuntime.erasure _ state.val).symm
  · rfl

attribute [local irreducible] profile run blocks
  WordHashCommonBackendRAMResumeTemplate.measureCode WordHashCommonBackendRAMResumeTemplate.code
  WordHashCommonBackendCPUResume.profile

theorem profile_eq (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    profile dataWidth base state.val=WordHashCommonBackendRAMUnlinkFlowMap.action Subtype.val
      (WordHashCommonBackendCPUResume.profile dataWidth base state) := by
  have mapped:=WordHashCommonBackendRAMResumeTemplate.map_flow Subtype.val
    (WordHashCommonBackendCPUResume.listProfile dataWidth base popCode pop_supported)
    (WordHashCommonBackendCPUResume.listProfile dataWidth base backCode back_supported)
    (WordHashCommonBackendCPUResume.listProfile dataWidth base restoreCode restore_supported)
    (WordHashCommonBackendCPUResume.kernelProfile dataWidth) (WordHashCommonBackendCPUResume.pairProfile dataWidth)
    _ _ _ _ _ (list_map dataWidth base popCode pop_supported) (list_map dataWidth base backCode back_supported)
    (list_map dataWidth base restoreCode restore_supported) (kernel_map dataWidth) (pair_map dataWidth) state
  have same : WordHashCommonBackendRAMUnlinkFlowMap.action Subtype.val
      (WordHashCommonBackendCPUResume.profile dataWidth base state)=
      WordHashCommonBackendRAMResumeTemplate.flow
        (WordHashCommonBackendCPUTarget.execute (blocks dataWidth base).pop)
        (WordHashCommonBackendCPUTarget.execute (blocks dataWidth base).back)
        (WordHashCommonBackendCPUTarget.execute (blocks dataWidth base).restore)
        (WordHashCommonBackendCPUTarget.execute (blocks dataWidth base).write)
        (WordHashCommonBackendRAMWordBranch.observe dataWidth (blocks dataWidth base).pair .equal) state.val := by
    simpa only [WordHashCommonBackendCPUResume.profile,WordHashCommonBackendRAMResumeTemplate.flow,blocks] using mapped
  simpa only [profile] using
    (WordHashCommonBackendRAMResumeTemplate.execute_eq dataWidth (blocks dataWidth base) state.val).trans same.symm

theorem erasure (dataWidth : Nat) (base : Word dataWidth) (state : State (layout dataWidth budget)) :
    (profile dataWidth base state).1=run dataWidth base state := by
  have generic (block : WordHashCommonBackendRAMResumeTemplate.Code dataWidth) :
      (WordHashCommonBackendRAMResumeTemplate.measureCode dataWidth block state).1=
        WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendRAMResumeTemplate.code dataWidth block) state := by
    simpa only [WordHashCommonBackendRAMResumeTemplate.measureCode] using
      WordHashCommonBackendCPUTargetRuntime.erasure (WordHashCommonBackendRAMResumeTemplate.code dataWidth block) state
  simpa only [profile,run,code] using generic (blocks dataWidth base)

theorem run_eq (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    run dataWidth base state.val=(WordHashCommonBackendCPUResume.run dataWidth base state).val := by
  have first {A B : Type} (project : A→B) (left : B×Nat) (right : A×Nat)
      (same : left=WordHashCommonBackendRAMUnlinkFlowMap.action project right) : left.1=project right.1 := by
    exact congrArg Prod.fst same
  exact (erasure dataWidth base state.val).symm.trans
    ((first Subtype.val _ _ (profile_eq dataWidth base state)).trans
      (congrArg Subtype.val (WordHashCommonBackendCPUResume.erasure dataWidth base state)))

end DynamicLexBFS.WordHashCommonBackendRAMResumeProgram
