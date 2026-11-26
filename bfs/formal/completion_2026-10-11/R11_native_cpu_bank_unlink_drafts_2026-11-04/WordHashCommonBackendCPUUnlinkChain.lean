module
public import WordHashCommonBackendCPUUnlinkEdges

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUUnlinkChain
open WordHashLookupPacket (Word word)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUDepthFields (Typed)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUUnlinkEdges.suffixRun dataWidth base
    (WordHashCommonBackendCPUUnlink.run dataWidth base
      (WordHashCommonBackendCPUUnlinkEdges.prefixRun dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth state) hword))

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let cleared:=WordHashCommonBackendCPUDepthInitialize.run dataWidth state
  let prefixed:=WordHashCommonBackendCPUUnlinkEdges.prefixRun dataWidth base cleared hword
  let unlinked:=WordHashCommonBackendCPUUnlink.run dataWidth base prefixed
  (run dataWidth base state hword,
    (WordHashCommonBackendCPUTarget.execute (.core (WordHashCommonBackendCPUProgram.compile (WordHashCommonBackendCPUDepthInitialize.code dataWidth))) state.val).2+
    (WordHashCommonBackendCPUUnlinkEdges.prefixProfile dataWidth base cleared hword).2+
    (WordHashCommonBackendCPUUnlink.profile dataWidth base prefixed).2+
    (WordHashCommonBackendCPUUnlinkEdges.suffixProfile dataWidth base unlinked).2)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) :
    (profile dataWidth base state hword).1=run dataWidth base state hword := rfl

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (run dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalKernels.unlinkChain base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Typed dataWidth (run dataWidth base state hword).val (word dataWidth 0) ∧
      (profile dataWidth base state hword).2≤2*WordHashCommonROMNativeCall.allowance+5180+
        (3*WordHashCommonROMNativeCall.allowance+9682)*WordHashUnlinkMachine.visits base.val
          (WordHashCommonBackendUnlinkEdges.prefixExpected base reference) := by
  have cleared:=WordHashCommonBackendCPUDepthInitialize.correct_cost dataWidth state logical reference bank core cache
  obtain ⟨prefixView,pb,pc,pk,prefixBound⟩:=WordHashCommonBackendCPUUnlinkEdges.prefix_correct_cost dataWidth base
    (WordHashCommonBackendCPUDepthInitialize.run dataWidth state) hword
    (WordHashCommonBackendCPUDepthInitialize.after dataWidth logical) reference cleared.1 cleared.2.1 cleared.2.2.1
  obtain ⟨innerView,ib,ic,ik,it,_,innerBound⟩:=WordHashCommonBackendCPUUnlink.correct_cost dataWidth base
    (WordHashCommonBackendCPUUnlinkEdges.prefixRun dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth state) hword)
    prefixView (WordHashCommonBackendUnlinkEdges.prefixExpected base reference) pb pc pk
  obtain ⟨following,fb,fc,fk,stable,suffixBound⟩:=WordHashCommonBackendCPUUnlinkEdges.suffix_correct_cost dataWidth base
    (WordHashCommonBackendCPUUnlink.run dataWidth base
      (WordHashCommonBackendCPUUnlinkEdges.prefixRun dataWidth base (WordHashCommonBackendCPUDepthInitialize.run dataWidth state) hword))
    innerView (WordHashPhysicalLoops.unlink base.val (WordHashCommonBackendUnlinkEdges.prefixExpected base reference)) ib ic ik
  have typed:=WordHashCommonBackendCPUUnlinkDepthFrame.typed dataWidth _ _ innerView following (word dataWidth 0) ib fb stable it
  refine ⟨following,fb,fc,fk,typed,?_⟩
  change _+_+_+_≤_
  have seven:=cleared.2.2.2.2.2
  have summed (a b c d allowance visits : Nat) (clear : a=7) (beforeBound : b≤allowance+1975)
      (inner : c≤(3*allowance+9682)*visits+7) (afterBound : d≤allowance+3191) :
      a+b+c+d≤2*allowance+5180+(3*allowance+9682)*visits := by
    as_aux_lemma => omega
  exact summed _ _ _ _ _ _ seven prefixBound innerBound suffixBound

end DynamicLexBFS.WordHashCommonBackendCPUUnlinkChain
