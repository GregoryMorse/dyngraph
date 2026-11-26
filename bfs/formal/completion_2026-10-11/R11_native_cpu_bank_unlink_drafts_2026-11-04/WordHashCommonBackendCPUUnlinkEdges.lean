module
public import WordHashCommonBackendCPUUnlink
public import WordHashCommonBackendUnlinkEdges

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUUnlinkEdges
open WordHashLookupPacket (Word)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUUnlinkLeaves (Stable)
open WordHashInteriorKernelCost (rootPushCode headCode)
open WordHashInteriorUnlinkCost (popCode)
open WordHashCommonBackendUnlinkEdges (root_supported head_supported prefixExpected suffixExpected)
open WordHashCommonBackendUnlinkLocal (pop_supported)

def prefixRun (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUPreparation.run dataWidth base false
    (WordHashCommonBackendCPUCoreList.run dataWidth base rootPushCode root_supported state) hword

def prefixProfile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let pushed:=WordHashCommonBackendCPUCoreList.run dataWidth base rootPushCode root_supported state
  (prefixRun dataWidth base state hword,
    (WordHashCommonBackendCPUResume.listProfile dataWidth base rootPushCode root_supported state).2+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendPreparation.program dataWidth false)) pushed.val).2)

def suffixRun (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel .headWrite)
    (WordHashCommonBackendCPUCoreList.run dataWidth base headCode head_supported
      (WordHashCommonBackendCPUCoreList.run dataWidth base popCode pop_supported state))

def suffixProfile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Nat :=
  let popped:=WordHashCommonBackendCPUCoreList.run dataWidth base popCode pop_supported state
  let headed:=WordHashCommonBackendCPUCoreList.run dataWidth base headCode head_supported popped
  (suffixRun dataWidth base state,
    (WordHashCommonBackendCPUResume.listProfile dataWidth base popCode pop_supported state).2+
    (WordHashCommonBackendCPUResume.listProfile dataWidth base headCode head_supported popped).2+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.kernel .headWrite))) headed.val).2)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem prefix_erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) :
    (prefixProfile dataWidth base state hword).1=prefixRun dataWidth base state hword := rfl

theorem prefix_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (prefixRun dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (prefixExpected base reference) ∧
      Cache dataWidth (backend dataWidth following) ∧
      (prefixProfile dataWidth base state hword).2≤WordHashCommonROMNativeCall.allowance+1975 := by
  obtain ⟨view,b,c,k,_,rootBound⟩:=WordHashCommonBackendCPUResumeLeaves.list_correct_cost dataWidth base rootPushCode root_supported state logical reference bank core cache
  have prepared:=WordHashCommonBackendCPUPreparation.correct_cost dataWidth base false
    (WordHashCommonBackendCPUCoreList.run dataWidth base rootPushCode root_supported state) hword view
    (WordHashPhysicalStack.run base.val rootPushCode reference) b c k
  refine ⟨WordHashCommonBackendCPUPreparation.after dataWidth false
    (WordHashCommonBackendCPUCoreList.run dataWidth base rootPushCode root_supported state).val view,
    prepared.1,prepared.2.1,prepared.2.2.1,?_⟩
  change (WordHashCommonBackendCPUResume.listProfile dataWidth base rootPushCode root_supported state).2≤1792 at rootBound
  have prepBound : (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
    (WordHashCommonBackendPreparation.program dataWidth false))
    (WordHashCommonBackendCPUCoreList.run dataWidth base rootPushCode root_supported state).val).2≤WordHashCommonROMNativeCall.allowance+183 := prepared.2.2.2
  change _+_≤_
  have summed (a b allowance : Nat) (first : a≤1792) (second : b≤allowance+183) : a+b≤allowance+1975 := by
    as_aux_lemma => omega
  exact summed _ _ _ rootBound prepBound

theorem suffix_erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (suffixProfile dataWidth base state).1=suffixRun dataWidth base state := rfl

theorem suffix_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (suffixRun dataWidth base state).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (suffixExpected base reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      (suffixProfile dataWidth base state).2≤WordHashCommonROMNativeCall.allowance+3191 := by
  obtain ⟨popped,pb,pc,pk,ps,popBound⟩:=WordHashCommonBackendCPUResumeLeaves.list_correct_cost dataWidth base popCode pop_supported state logical reference bank core cache
  obtain ⟨headed,hb,hc,hk,hs,headBound⟩:=WordHashCommonBackendCPUResumeLeaves.list_correct_cost dataWidth base headCode head_supported
    (WordHashCommonBackendCPUCoreList.run dataWidth base popCode pop_supported state) popped
    (WordHashPhysicalStack.run base.val popCode reference) pb pc pk
  obtain ⟨following,fb,fc,fk,fs,kernelBound⟩:=WordHashCommonBackendCPUUnlinkLeaves.kernel_correct_cost dataWidth base .headWrite
    (WordHashCommonBackendCPUCoreList.run dataWidth base headCode head_supported
      (WordHashCommonBackendCPUCoreList.run dataWidth base popCode pop_supported state)) headed
    (WordHashPhysicalStack.run base.val headCode (WordHashPhysicalStack.run base.val popCode reference)) hb hc hk
  rw [←WordHashCommonBackendUnlinkAdvanceProof.kernel_eq dataWidth base] at fc
  have same_runtime : (fun current : Live dataWidth=>WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel .headWrite)
      (WordHashCommonBackendCPUCoreList.run dataWidth base headCode head_supported
        (WordHashCommonBackendCPUCoreList.run dataWidth base popCode pop_supported current)))=suffixRun dataWidth base := by
    as_aux_lemma =>
      unfold suffixRun
      rfl
  rw [congrFun same_runtime state] at fb
  have same_reference : (fun current : WordHashPhysicalStack.State dataWidth=>WordHashPhysicalLoops.kernelRaw base.val .headWrite
      (WordHashPhysicalStack.run base.val headCode (WordHashPhysicalStack.run base.val popCode current)))=suffixExpected base := by
    as_aux_lemma =>
      unfold suffixExpected
      rfl
  rw [congrFun same_reference reference] at fc
  refine ⟨following,fb,fc,fk,fs.trans (hs.trans ps),?_⟩
  change (WordHashCommonBackendCPUResume.listProfile dataWidth base popCode pop_supported state).2≤1792 at popBound
  change (WordHashCommonBackendCPUResume.listProfile dataWidth base headCode head_supported
    (WordHashCommonBackendCPUCoreList.run dataWidth base popCode pop_supported state)).2≤1344 at headBound
  change _+_+_≤_
  have summed (a b c allowance : Nat) (first : a≤1792) (second : b≤1344) (third : c≤allowance+55) :
      a+b+c≤allowance+3191 := by
    as_aux_lemma => omega
  exact summed _ _ _ _ popBound headBound kernelBound

end DynamicLexBFS.WordHashCommonBackendCPUUnlinkEdges
