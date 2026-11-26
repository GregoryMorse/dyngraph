module
public import WordHashCommonBackendCPUUnlinkChainFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUBankUnlinkFrame
open WordHashLookupPacket (Word word Packet)
open WordHashFlatControl (Frame)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUDepthFields (Typed)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUUnlinkLeaves.frame WordHashCommonBackendCPUDepthFields.frame

theorem correct_cost (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (key : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical))
    (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val
      (WordHashMaterializedSetup.source limit frame reference.store.heap scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0))) :
    let input:=WordHashMaterializedSetup.source limit frame reference.store.heap scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0)
    ∃ following,Rep dataWidth (WordHashCommonBackendCPUBankUnlink.run dataWidth base destination state hword input incoming).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalBank.unlink base.val limit frame destination scratch key reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Typed dataWidth (WordHashCommonBackendCPUBankUnlink.run dataWidth base destination state hword input incoming).val (word dataWidth 0) ∧
      WordHashCommonBackendCPUDepthFields.frame dataWidth following=WordHashCommonBackendCPUDepthFields.frame dataWidth logical ∧
      (WordHashCommonBackendCPUBankUnlink.profile dataWidth base destination state hword input incoming).2≤5*WordHashCommonROMNativeCall.allowance+7912+
        (3*WordHashCommonROMNativeCall.allowance+9682)*WordHashUnlinkMachine.visits base.val
          (WordHashCommonBackendUnlinkEdges.prefixExpected base
            (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value reference)) := by
  dsimp only
  let input:=WordHashMaterializedSetup.source limit frame reference.store.heap scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0)
  have hashed:=WordHashCommonBackendCPUBankFront.hashed_correct_cost dataWidth destination .value state input incoming logical reference bank core cache
  let view:=WordHashCommonBackendCPUBankFront.hashedAfter dataWidth destination .value state input incoming logical
  obtain ⟨middle,b,c,k,t,chainFrame,_⟩:=WordHashCommonBackendCPUUnlinkChainFrame.chain_correct_cost dataWidth base
    (WordHashCommonBackendCPUBankFront.hashedRun dataWidth destination .value state input incoming) hword view
    (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value reference)
    hashed.1 hashed.2.1 hashed.2.2.1
  obtain ⟨following,fb,fc,fk,stable,_⟩:=WordHashCommonBackendCPUFrameLeaves.callback_correct_cost dataWidth (.caller .bankReturn)
    (WordHashCommonBackendCPUUnlinkChain.run dataWidth base (WordHashCommonBackendCPUBankFront.hashedRun dataWidth destination .value state input incoming) hword)
    middle (WordHashPhysicalKernels.unlinkChain base.val
      (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value reference)) b c k
  rw [WordHashCommonBackendCPUCoreCallback.caller_result] at fc
  change WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following)
    (WordHashPhysicalBank.returned (WordHashPhysicalKernels.unlinkChain base.val
      (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value reference))) at fc
  have typed:=WordHashCommonBackendCPUUnlinkDepthFrame.typed dataWidth _ _ middle following (word dataWidth 0) b fb stable t
  have sameFrame:=(WordHashCommonBackendCPUUnlinkDepthFrame.frame dataWidth middle following stable).trans
    (chainFrame.trans (WordHashCommonBackendCPUUnlinkDepthFrame.frame dataWidth _ _
      (WordHashCommonBackendCPUBankFrameLeaves.hashed_stable dataWidth destination .value state input incoming logical)))
  have same_runtime : (fun (current : Live dataWidth) (seen : WordHashCommonBackendCPUIngress.InputRep dataWidth current.val input)=>
      WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .bankReturn)
        (WordHashCommonBackendCPUUnlinkChain.run dataWidth base (WordHashCommonBackendCPUBankFront.hashedRun dataWidth destination .value current input seen) hword))=
      (fun current seen=>WordHashCommonBackendCPUBankUnlink.run dataWidth base destination current hword input seen) := by
    as_aux_lemma => unfold WordHashCommonBackendCPUBankUnlink.run;rfl
  rw [congrFun (congrFun same_runtime state) incoming] at fb typed
  have same_reference : (fun current : WordHashPhysicalStack.State dataWidth=>WordHashPhysicalBank.returned
      (WordHashPhysicalKernels.unlinkChain base.val
        (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value current)))=
      WordHashPhysicalBank.unlink base.val limit frame destination scratch key := by
    as_aux_lemma => unfold WordHashPhysicalBank.unlink;rfl
  rw [congrFun same_reference reference] at fc
  have bounded:=WordHashCommonBackendCPUBankUnlink.correct_cost dataWidth base limit frame destination scratch key state hword logical reference bank core cache incoming
  exact ⟨following,fb,fc,fk,typed,sameFrame,bounded.choose_spec.2.2.2.2⟩

theorem owned_correct_cost (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (key : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (ownedInput : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical ownedInput)
    (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val
      (WordHashMaterializedSetup.source limit frame physical.core.store.heap scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0))) :
    let input:=WordHashMaterializedSetup.source limit frame physical.core.store.heap scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0)
    Result dataWidth (WordHashCommonBackendCPUBankUnlink.run dataWidth base destination state hword input incoming) ownedInput
      {physical with core:=WordHashPhysicalBank.unlink base.val limit frame destination scratch key physical.core} ∧
      Typed dataWidth (WordHashCommonBackendCPUBankUnlink.run dataWidth base destination state hword input incoming).val (word dataWidth 0) ∧
      (WordHashCommonBackendCPUBankUnlink.profile dataWidth base destination state hword input incoming).2≤5*WordHashCommonROMNativeCall.allowance+7912+
        (3*WordHashCommonROMNativeCall.allowance+9682)*WordHashUnlinkMachine.visits base.val
          (WordHashCommonBackendUnlinkEdges.prefixExpected base
            (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value physical.core)) := by
  obtain ⟨following,b,c,k,t,s,bounded⟩:=correct_cost dataWidth base limit frame destination scratch key state hword logical physical.core bank control.1 cache incoming
  have preserved:=WordHashCommonBackendCPUOwnedFrames.transport dataWidth logical following ownedInput physical _ control owned c s
  exact ⟨⟨following,b,preserved.1,k,preserved.2⟩,t,bounded⟩

end DynamicLexBFS.WordHashCommonBackendCPUBankUnlinkFrame
