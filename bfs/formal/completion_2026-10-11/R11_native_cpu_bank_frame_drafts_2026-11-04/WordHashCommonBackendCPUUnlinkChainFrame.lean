module
public import WordHashCommonBackendCPUBankFrameLeaves

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUUnlinkChainFrame
open WordHashLookupPacket (Word word)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUUnlinkLeaves (Stable)
open WordHashCommonBackendCPUDepthFields (Typed frame)
open WordHashInteriorKernelCost (rootPushCode)
open WordHashCommonBackendUnlinkEdges (root_supported prefixExpected)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUUnlinkLeaves.frame frame

theorem prefix_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (WordHashCommonBackendCPUUnlinkEdges.prefixRun dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (prefixExpected base reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      (WordHashCommonBackendCPUUnlinkEdges.prefixProfile dataWidth base state hword).2≤WordHashCommonROMNativeCall.allowance+1975 := by
  obtain ⟨view,b,c,k,s,_⟩:=WordHashCommonBackendCPUResumeLeaves.list_correct_cost dataWidth base rootPushCode root_supported state logical reference bank core cache
  have prepared:=WordHashCommonBackendCPUPreparation.correct_cost dataWidth base false
    (WordHashCommonBackendCPUCoreList.run dataWidth base rootPushCode root_supported state) hword view
    (WordHashPhysicalStack.run base.val rootPushCode reference) b c k
  have bounded:=WordHashCommonBackendCPUUnlinkEdges.prefix_correct_cost dataWidth base state hword logical reference bank core cache
  exact ⟨WordHashCommonBackendCPUPreparation.after dataWidth false
    (WordHashCommonBackendCPUCoreList.run dataWidth base rootPushCode root_supported state).val view,
    prepared.1,prepared.2.1,prepared.2.2.1,
    (WordHashCommonBackendCPUQueryFrame.preparation_stable _ _ _ _).trans s,bounded.choose_spec.2.2.2⟩

theorem chain_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (WordHashCommonBackendCPUUnlinkChain.run dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalKernels.unlinkChain base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Typed dataWidth (WordHashCommonBackendCPUUnlinkChain.run dataWidth base state hword).val (word dataWidth 0) ∧
      frame dataWidth following=frame dataWidth logical ∧
      (WordHashCommonBackendCPUUnlinkChain.profile dataWidth base state hword).2≤2*WordHashCommonROMNativeCall.allowance+5180+
        (3*WordHashCommonROMNativeCall.allowance+9682)*WordHashUnlinkMachine.visits base.val (prefixExpected base reference) := by
  have cleared:=WordHashCommonBackendCPUDepthInitialize.correct_cost dataWidth state logical reference bank core cache
  obtain ⟨prefixView,pb,pc,pk,ps,_⟩:=prefix_correct_cost dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth state) hword
    (WordHashCommonBackendCPUDepthInitialize.after dataWidth logical) reference cleared.1 cleared.2.1 cleared.2.2.1
  obtain ⟨innerView,ib,ic,ik,it,innerFrame,_⟩:=WordHashCommonBackendCPUUnlink.correct_cost dataWidth base
    (WordHashCommonBackendCPUUnlinkEdges.prefixRun dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth state) hword)
    prefixView (prefixExpected base reference) pb pc pk
  obtain ⟨following,fb,fc,fk,fs,_⟩:=WordHashCommonBackendCPUUnlinkEdges.suffix_correct_cost dataWidth base
    (WordHashCommonBackendCPUUnlink.run dataWidth base
      (WordHashCommonBackendCPUUnlinkEdges.prefixRun dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth state) hword))
    innerView (WordHashPhysicalLoops.unlink base.val (prefixExpected base reference)) ib ic ik
  have typed:=WordHashCommonBackendCPUUnlinkDepthFrame.typed dataWidth _ _ innerView following (word dataWidth 0) ib fb fs it
  have sameFrame:=(WordHashCommonBackendCPUUnlinkDepthFrame.frame dataWidth innerView following fs).trans
    (innerFrame.trans ((WordHashCommonBackendCPUUnlinkDepthFrame.frame dataWidth _ _ ps).trans cleared.2.2.2.2.1))
  have bounded:=WordHashCommonBackendCPUUnlinkChain.correct_cost dataWidth base state hword logical reference bank core cache
  exact ⟨following,fb,fc,fk,typed,sameFrame,bounded.choose_spec.2.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUUnlinkChainFrame
