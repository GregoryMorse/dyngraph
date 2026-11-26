module
public import WordHashCommonBackendRAMUnlinkTemplate
public import WordHashCommonBackendRAMUnlinkFlowMap
public import WordHashCommonBackendRAMLookupAdvance
public import WordHashCommonBackendCPUUnlinkAdvance

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRAMUnlinkLeaves
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonBackendCPUTarget (Program)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashLookupPacket (Word)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUTarget.compile

def pairCode (dataWidth : Nat) : Program dataWidth :=
  .sequence (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendCPUPairGuard.program dataWidth
    (.register (.packet false .key)) (.register (.packet false .query))))
    (.core (WordHashCommonBackendCPUProgram.comparisonPrefix dataWidth
      (WordHashCommonBackendCPUPrimitive.ordinary .x) (WordHashCommonBackendCPUPrimitive.ordinary .y)))

def blocks (dataWidth : Nat) (base : Word dataWidth) : WordHashCommonBackendRAMUnlinkTemplate.Code dataWidth :=
  {fuel:=WordHashCommonBackendRAMGuardBranch.guardCode dataWidth (.argument .initialized) 0,
   nullable:=WordHashCommonBackendRAMGuardBranch.guardCode dataWidth (.packet false .cursor) 0,
   missing:=WordHashCommonBackendRAMGuardBranch.guardCode dataWidth (.packet false .nodeTag) 0,
   matched:=pairCode dataWidth,
   load:=WordHashCommonBackendCPUTarget.compile (.callback (.kernel .recordLoad)),
   clear:=WordHashCommonBackendCPUTarget.compile (.callback (.kernel .unlinkClear)),
   proceed:=WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendUnlinkLocal.continueProgram dataWidth base),
   done:=WordHashCommonBackendRAMLookupAdvance.writeCode dataWidth .tag 0,
   again:=WordHashCommonBackendRAMLookupAdvance.writeCode dataWidth .tag 1}

theorem observe_guard (dataWidth : Nat) (location : WordHashCallerIR.Location) (state : State (layout dataWidth budget)) :
    WordHashCommonBackendRAMWordBranch.observe dataWidth
      (WordHashCommonBackendRAMGuardBranch.guardCode dataWidth location 0) .equal state=
      WordHashCommonBackendCPUGuard.profile dataWidth location 0 .equal state := by
  rfl

theorem observe_pair (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    WordHashCommonBackendRAMWordBranch.observe dataWidth (pairCode dataWidth) .equal state=
      WordHashCommonBackendCPUPairGuard.profile dataWidth
        (.register (.packet false .key)) (.register (.packet false .query)) .equal state := by
  rfl

theorem guard_map (dataWidth : Nat) (location : WordHashCallerIR.Location) (state : Live dataWidth) :
    WordHashCommonBackendRAMUnlinkFlowMap.guard Subtype.val
      (WordHashCommonBackendCPUUnlinkAdvance.guardProfile dataWidth location state)=
      WordHashCommonBackendRAMWordBranch.observe dataWidth
        (WordHashCommonBackendRAMGuardBranch.guardCode dataWidth location 0) .equal state.val := by
  rw [observe_guard]
  apply Prod.ext
  · change WordHashCommonBackendCPURoundRuntime.guard dataWidth location 0 .equal state.val=
      (WordHashCommonBackendCPUGuard.profile dataWidth location 0 .equal state.val).1
    exact (WordHashCommonBackendCPURoundRuntime.guard_erasure dataWidth location 0 .equal state.val).symm
  · rfl

theorem pair_map (dataWidth : Nat) (state : Live dataWidth) :
    WordHashCommonBackendRAMUnlinkFlowMap.guard Subtype.val
      (WordHashCommonBackendCPUUnlinkAdvance.pairProfile dataWidth state)=
      WordHashCommonBackendRAMWordBranch.observe dataWidth (pairCode dataWidth) .equal state.val := by
  rw [observe_pair]
  apply Prod.ext
  · change WordHashCommonBackendCPUPairGuard.raw dataWidth
      (.register (.packet false .key)) (.register (.packet false .query)) .equal state.val=
        (WordHashCommonBackendCPUPairGuard.profile dataWidth
          (.register (.packet false .key)) (.register (.packet false .query)) .equal state.val).1
    exact (WordHashCommonBackendCPUPairGuard.erasure dataWidth
      (.register (.packet false .key)) (.register (.packet false .query)) .equal state.val).symm
  · rfl

theorem kernel_map (dataWidth : Nat) (kernel : WordHashBankFootprint.Kernel) (state : Live dataWidth) :
    WordHashCommonBackendRAMUnlinkFlowMap.action Subtype.val
      (WordHashCommonBackendCPUUnlinkAdvance.kernelProfile dataWidth kernel state)=
      WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.kernel kernel))) state.val := by
  apply Prod.ext
  · exact (WordHashCommonBackendCPUTargetRuntime.erasure _ state.val).symm
  · rfl

theorem continue_map (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    WordHashCommonBackendRAMUnlinkFlowMap.action Subtype.val
      (WordHashCommonBackendCPUUnlinkAdvance.continueProfile dataWidth base state)=
      WordHashCommonBackendCPUTarget.execute
        (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendUnlinkLocal.continueProgram dataWidth base)) state.val := by
  apply Prod.ext
  · exact (WordHashCommonBackendCPUTargetRuntime.erasure _ state.val).symm
  · rfl

theorem tag_map (dataWidth : Nat) (flag : Bool) (state : Live dataWidth) :
    WordHashCommonBackendRAMUnlinkFlowMap.action Subtype.val
      (WordHashCommonBackendCPUUnlinkAdvance.tagProfile dataWidth flag state)=
      WordHashCommonBackendCPUTarget.execute
        (WordHashCommonBackendRAMLookupAdvance.writeCode dataWidth .tag (if flag then 1 else 0)) state.val := by
  apply Prod.ext
  · exact (WordHashCommonBackendCPURoundRuntime.write_erasure dataWidth .tag (if flag then 1 else 0) state.val).symm
  · rfl

end DynamicLexBFS.WordHashCommonBackendRAMUnlinkLeaves
