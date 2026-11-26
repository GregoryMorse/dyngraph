module
public import WordHashCommonBackendUnlinkEdges

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendUnlinkChain
open WordHashLookupPacket (Word word)
open WordHashCommonBackendUnlinkControl (Live)
open WordHashCommonBackendDepth (Rep)

attribute [local irreducible] WordHashCommonROMNativeCall.allowance WordHashCommonBackendUnlink.factor

def start (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let next:=WordHashCommonBackendMachine.execute (WordHashCommonBackendUnlinkEdges.entryProgram dataWidth base) state.val.backend
  let valid : WordHashCommonBackendCore.Ready dataWidth next.1 := by
    obtain ⟨cache,physical,depth,h⟩:=state.property
    have hn:=WordHashCommonBackendUnlinkEdges.prefix_refines dataWidth base state.val.backend physical h.1 cache hword
    exact ⟨hn.2.1,WordHashCommonBackendUnlinkEdges.prefixExpected base physical,hn.1⟩
  WordHashCommonBackendUnwindControl.liftResult dataWidth state next valid

def finish (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Nat :=
  let next:=WordHashCommonBackendMachine.execute (WordHashCommonBackendUnlinkEdges.suffix dataWidth base) state.val.backend
  let valid : WordHashCommonBackendCore.Ready dataWidth next.1 := by
    obtain ⟨cache,physical,depth,h⟩:=state.property
    have hn:=WordHashCommonBackendUnlinkEdges.suffix_refines dataWidth base state.val.backend physical h.1 cache
    exact ⟨hn.2.1,WordHashCommonBackendUnlinkEdges.suffixExpected base physical,hn.1⟩
  WordHashCommonBackendUnwindControl.liftResult dataWidth state next valid

theorem start_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth) (h : Rep dataWidth state.val physical depth) :
    Rep dataWidth (start dataWidth base state hword).1.val (WordHashCommonBackendUnlinkEdges.prefixExpected base physical) depth ∧
    (start dataWidth base state hword).2≤WordHashCommonROMNativeCall.allowance+240 := by
  have hp:=WordHashCommonBackendUnlinkEdges.prefix_refines dataWidth base state.val.backend physical h.1 state.property.1 hword
  refine ⟨?_,?_⟩
  · unfold start
    exact WordHashCommonBackendUnwindControl.lift_rep dataWidth state _ _ physical _ depth h hp.1
  · unfold start
    rw [WordHashCommonBackendUnwindControl.lift_count]
    exact hp.2.2

theorem finish_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth) (h : Rep dataWidth state.val physical depth) :
    Rep dataWidth (finish dataWidth base state).1.val (WordHashCommonBackendUnlinkEdges.suffixExpected base physical) depth ∧
    (finish dataWidth base state).2≤WordHashCommonROMNativeCall.allowance+392 := by
  have hp:=WordHashCommonBackendUnlinkEdges.suffix_refines dataWidth base state.val.backend physical h.1 state.property.1
  refine ⟨?_,?_⟩
  · unfold finish
    exact WordHashCommonBackendUnwindControl.lift_rep dataWidth state _ _ physical _ depth h hp.1
  · unfold finish
    rw [WordHashCommonBackendUnwindControl.lift_count]
    exact hp.2.2

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  (finish dataWidth base (WordHashCommonBackendUnlink.run dataWidth base (start dataWidth base state hword).1)).1

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let prepared:=start dataWidth base state hword
  let unlinked:=WordHashCommonBackendUnlink.profile dataWidth base prepared.1
  let returned:=finish dataWidth base unlinked.1
  (returned.1,prepared.2+unlinked.2+returned.2)

theorem run_eq_profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) :
    run dataWidth base state hword=(profile dataWidth base state hword).1 := by
  unfold run profile
  rw [WordHashCommonBackendUnlink.run_eq_profile]

theorem run_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth) (h : Rep dataWidth state.val physical depth) :
    Rep dataWidth (run dataWidth base state hword).val (WordHashPhysicalKernels.unlinkChain base.val physical) (word dataWidth 0) ∧
    (profile dataWidth base state hword).2≤(WordHashCommonROMNativeCall.allowance+240)+
      (WordHashCommonBackendUnlink.factor*WordHashUnlinkMachine.visits base.val (WordHashCommonBackendUnlinkEdges.prefixExpected base physical)+2)+
      (WordHashCommonROMNativeCall.allowance+392) := by
  have hp:=start_refines dataWidth base state hword physical depth h
  have hu:=WordHashCommonBackendUnlink.run_refines dataWidth base (start dataWidth base state hword).1 _ depth hp.1
  have hc:=WordHashCommonBackendUnlink.profile_bound dataWidth base (start dataWidth base state hword).1 _ depth hp.1
  have hf:=finish_refines dataWidth base _ _ (word dataWidth 0) hu
  refine ⟨hf.1,?_⟩
  have hh:=hf.2
  rw [WordHashCommonBackendUnlink.run_eq_profile] at hh
  exact Nat.add_le_add (Nat.add_le_add hp.2 hc) hh

end DynamicLexBFS.WordHashCommonBackendUnlinkChain
