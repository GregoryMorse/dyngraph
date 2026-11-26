module
public import WordHashCommonBackendCPUUnlinkChain

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUBankUnlink
open WordHashLookupPacket (Word word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUDepthFields (Typed)
open WordHashCallerIngress (Input)

def run (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) : Live dataWidth :=
  WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .bankReturn)
    (WordHashCommonBackendCPUUnlinkChain.run dataWidth base
      (WordHashCommonBackendCPUBankFront.hashedRun dataWidth destination .value state input incoming) hword)

def profile (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) : Live dataWidth × Nat :=
  let hashed:=WordHashCommonBackendCPUBankFront.hashedRun dataWidth destination .value state input incoming
  let unlinked:=WordHashCommonBackendCPUUnlinkChain.run dataWidth base hashed hword
  (run dataWidth base destination state hword input incoming,
    WordHashCommonBackendCPUBankFront.hashedCharge dataWidth destination .value state input incoming+
    (WordHashCommonBackendCPUUnlinkChain.profile dataWidth base hashed hword).2+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.caller .bankReturn))) unlinked.val).2)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem erasure (dataWidth : Nat) (base : Word dataWidth) (destination : Bool) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (input : Input dataWidth) (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val input) :
    (profile dataWidth base destination state hword input incoming).1=run dataWidth base destination state hword input incoming := rfl

theorem correct_cost (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (key : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical))
    (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val
      (WordHashMaterializedSetup.source limit frame reference.store.heap scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0))) :
    let input:=WordHashMaterializedSetup.source limit frame reference.store.heap scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0)
    ∃ following,Rep dataWidth (run dataWidth base destination state hword input incoming).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalBank.unlink base.val limit frame destination scratch key reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Typed dataWidth (run dataWidth base destination state hword input incoming).val (word dataWidth 0) ∧
      (profile dataWidth base destination state hword input incoming).2≤5*WordHashCommonROMNativeCall.allowance+7912+
        (3*WordHashCommonROMNativeCall.allowance+9682)*WordHashUnlinkMachine.visits base.val
          (WordHashCommonBackendUnlinkEdges.prefixExpected base
            (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value reference)) := by
  dsimp only
  have returned (current : Live dataWidth) (before : State dataWidth) (target : WordHashPhysicalStack.State dataWidth)
      (b : Rep dataWidth current.val.core.memory before)
      (c : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth before) target)
      (k : Cache dataWidth (backend dataWidth before)) (t : Typed dataWidth current.val (word dataWidth 0)) :
      ∃ following,Rep dataWidth (WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .bankReturn) current).val.core.memory following ∧
        WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalBank.returned target) ∧
        Cache dataWidth (backend dataWidth following) ∧
        Typed dataWidth (WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .bankReturn) current).val (word dataWidth 0) ∧
        (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.caller .bankReturn))) current.val).2≤WordHashCommonROMNativeCall.allowance+55 := by
    as_aux_lemma =>
      have actual:=WordHashCommonBackendCPUCoreCallback.correct_cost dataWidth (.caller .bankReturn) current before target b c k
      rw [WordHashCommonBackendCPUCoreCallback.caller_result] at actual
      have stable : WordHashCommonBackendCPUUnlinkLeaves.Stable dataWidth before
          (WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth (.caller .bankReturn) current.val before) := rfl
      have typed:=WordHashCommonBackendCPUUnlinkDepthFrame.typed dataWidth _ _ before
        (WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth (.caller .bankReturn) current.val before)
        (word dataWidth 0) b actual.1 stable t
      exact ⟨_,actual.1,actual.2.1,actual.2.2.1,typed,actual.2.2.2⟩
  have hashed:=WordHashCommonBackendCPUBankFront.hashed_correct_cost dataWidth destination .value state _ incoming logical reference bank core cache
  obtain ⟨view,b,c,k,t,chainBound⟩:=WordHashCommonBackendCPUUnlinkChain.correct_cost dataWidth base
    (WordHashCommonBackendCPUBankFront.hashedRun dataWidth destination .value state _ incoming) hword
    (WordHashCommonBackendCPUBankFront.hashedAfter dataWidth destination .value state _ incoming logical)
    (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value reference)
    hashed.1 hashed.2.1 hashed.2.2.1
  obtain ⟨following,fb,fc,fk,ft,returnBound⟩:=returned
    (WordHashCommonBackendCPUUnlinkChain.run dataWidth base (WordHashCommonBackendCPUBankFront.hashedRun dataWidth destination .value state _ incoming) hword)
    view (WordHashPhysicalKernels.unlinkChain base.val
      (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value reference)) b c k t
  let input:=WordHashMaterializedSetup.source limit frame reference.store.heap scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0)
  have same_runtime : (fun (current : Live dataWidth) (seen : WordHashCommonBackendCPUIngress.InputRep dataWidth current.val input)=>
      WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .bankReturn)
        (WordHashCommonBackendCPUUnlinkChain.run dataWidth base (WordHashCommonBackendCPUBankFront.hashedRun dataWidth destination .value current input seen) hword))=
      (fun current seen=>run dataWidth base destination current hword input seen) := by
    as_aux_lemma =>
      unfold run
      rfl
  rw [congrFun (congrFun same_runtime state) incoming] at fb ft
  have same_reference : (fun current : WordHashPhysicalStack.State dataWidth=>WordHashPhysicalBank.returned
      (WordHashPhysicalKernels.unlinkChain base.val
        (WordHashPhysicalBank.hashed limit frame destination scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0) .value current)))=
      WordHashPhysicalBank.unlink base.val limit frame destination scratch key := by
    as_aux_lemma =>
      unfold WordHashPhysicalBank.unlink
      rfl
  rw [congrFun same_reference reference] at fc
  refine ⟨following,fb,fc,fk,ft,?_⟩
  have frontBound:=hashed.2.2.2.2.2
  have normalized : WordHashCommonBackendCPUBankFront.hashedBound=2*WordHashCommonROMNativeCall.allowance+2677 := by
    unfold WordHashCommonBackendCPUBankFront.hashedBound WordHashCommonBackendCPUBankFront.frontBound
    omega
  rw [normalized] at frontBound
  change _+_+_≤_
  have summed (a b c allowance tail : Nat) (front : a≤2*allowance+2677)
      (chain : b≤2*allowance+5180+tail) (returned : c≤allowance+55) :
      a+b+c≤5*allowance+7912+tail := by
    as_aux_lemma => omega
  exact summed _ _ _ _ _ frontBound chainBound returnBound

theorem stored_reference (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (destination : Bool)
    (scratch : Packet dataWidth) (key : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical))
    (incoming : WordHashCommonBackendCPUIngress.InputRep dataWidth state.val
      (WordHashMaterializedSetup.source limit frame reference.store.heap scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0))) :
    let input:=WordHashMaterializedSetup.source limit frame reference.store.heap scratch (WordHashControlFrames.live frame destination) key (word dataWidth 0)
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (run dataWidth base destination state hword input incoming).val.core.memory
      (WordHashPhysicalBank.unlink base.val limit frame destination scratch key reference) := by
  obtain ⟨following,b,c,_,_,_⟩:=correct_cost dataWidth base limit frame destination scratch key state hword logical reference bank core cache incoming
  exact WordHashCommonBackendCPUStoredCore.transport dataWidth _ following b _ c

end DynamicLexBFS.WordHashCommonBackendCPUBankUnlink
