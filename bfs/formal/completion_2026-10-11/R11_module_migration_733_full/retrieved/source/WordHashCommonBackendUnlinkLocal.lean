module
public import WordHashCommonBackendPairGuard

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendUnlinkLocal
open WordHashLookupPacket (Word)
open WordHashCommonBackendMachine (State Program execute)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCore (CoreRep)
open WordHashInteriorUnlinkCost (pushCode popCode restoreCode backCode)

theorem push_supported : WordHashPhysicalStack.codeOnly pushCode := by repeat' constructor
theorem pop_supported : WordHashPhysicalStack.codeOnly popCode := by repeat' constructor
theorem restore_supported : WordHashPhysicalStack.codeOnly restoreCode := by repeat' constructor
theorem back_supported : WordHashPhysicalStack.codeOnly backCode := by repeat' constructor

def continueProgram (dataWidth : Nat) (base : Word dataWidth) : Program dataWidth :=
  .sequence (WordHashCommonBackendStackLists.compile dataWidth base pushCode push_supported)
    (.sequence (.callback (.kernel .unlinkMove))
      (WordHashCommonBackendStackCode.instruction dataWidth base .decrementFuel True.intro))

theorem continue_refines (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (execute (continueProgram dataWidth base) state).1 (WordHashPhysicalLoops.continueLoaded base.val physical) ∧
    Cache dataWidth (execute (continueProgram dataWidth base) state).1 ∧
    (execute (continueProgram dataWidth base) state).2≤WordHashCommonROMNativeCall.allowance+280 := by
  have hp:=WordHashCommonBackendCore.list_refines dataWidth base pushCode push_supported state physical h cache
  have hm:=WordHashCommonBackendLookupStep.kernel_refines dataWidth base .unlinkMove _ _ hp.1 hp.2
  have hd:=WordHashCommonBackendCore.instruction_refines dataWidth base .decrementFuel True.intro _ _ hm.1 hm.2.1
  refine ⟨?_,?_,?_⟩
  · rw [continueProgram,WordHashCommonBackendMachine.sequence_state,WordHashCommonBackendMachine.sequence_state]
    exact hd.1
  · rw [continueProgram,WordHashCommonBackendMachine.sequence_state,WordHashCommonBackendMachine.sequence_state]
    exact hd.2
  · have hc:=WordHashCommonBackendStackLists.compile_count dataWidth base pushCode push_supported state
    have ht:=WordHashCommonBackendStackCode.instruction_count dataWidth base .decrementFuel True.intro
      (execute (.callback (.kernel .unlinkMove))
        (execute (WordHashCommonBackendStackLists.compile dataWidth base pushCode push_supported) state).1).1
    change (execute (WordHashCommonBackendStackLists.compile dataWidth base pushCode push_supported) state).2≤224 at hc
    rw [continueProgram,WordHashCommonBackendMachine.sequence_count,WordHashCommonBackendMachine.sequence_count]
    have hmCount:=hm.2.2
    omega

def resume (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth) : State dataWidth × Nat :=
  let popped:=execute (WordHashCommonBackendStackLists.compile dataWidth base popCode pop_supported) state
  let checked:=WordHashCommonBackendPairGuard.profile dataWidth (.register (.packet false .cursor)) (.saved .next) .equal popped.1
  if checked.1.2 then
    let result:=execute (WordHashCommonBackendStackLists.compile dataWidth base backCode back_supported) checked.1.1
    (result.1,popped.2+checked.2+result.2)
  else
    let restored:=execute (WordHashCommonBackendStackLists.compile dataWidth base restoreCode restore_supported) checked.1.1
    let result:=execute (.callback (.kernel .unlinkWrite)) restored.1
    (result.1,popped.2+checked.2+restored.2+result.2)

theorem resume_refines (dataWidth : Nat) (base : Word dataWidth) (state : State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (h : CoreRep dataWidth state physical) (cache : Cache dataWidth state) :
    CoreRep dataWidth (resume dataWidth base state).1 (WordHashPhysicalLoops.resume base.val physical) ∧
    Cache dataWidth (resume dataWidth base state).1 ∧
    (resume dataWidth base state).2≤WordHashCommonROMNativeCall.allowance+855 := by
  let popped:=execute (WordHashCommonBackendStackLists.compile dataWidth base popCode pop_supported) state
  let expected:=WordHashPhysicalStack.run base.val popCode physical
  have hp:=WordHashCommonBackendCore.list_refines dataWidth base popCode pop_supported state physical h cache
  have hg:=WordHashCommonBackendPairGuard.profile_refines dataWidth (.register (.packet false .cursor)) (.saved .next) .equal popped.1 expected hp.1 hp.2
  have ht : (WordHashCommonBackendPairGuard.profile dataWidth (.register (.packet false .cursor)) (.saved .next) .equal popped.1).1.2=
      decide ((expected.store.registers (.packet false .cursor)).val=expected.saved.next.val) := hg.2.2.1
  let checked:=WordHashCommonBackendPairGuard.profile dataWidth (.register (.packet false .cursor)) (.saved .next) .equal popped.1
  have hc:=WordHashCommonBackendStackLists.compile_count dataWidth base popCode pop_supported state
  change popped.2≤224 at hc
  by_cases same : (expected.store.registers (.packet false .cursor)).val=expected.saved.next.val
  · dsimp only [expected] at same
    have selected : checked.1.2=true := by rw [ht];exact decide_eq_true same
    have hb:=WordHashCommonBackendCore.list_refines dataWidth base backCode back_supported checked.1.1 expected hg.1 hg.2.1
    have cost:=WordHashCommonBackendStackLists.compile_count dataWidth base backCode back_supported checked.1.1
    change (execute (WordHashCommonBackendStackLists.compile dataWidth base backCode back_supported) checked.1.1).2≤56 at cost
    dsimp only [checked,popped] at selected
    simp only [resume,selected,ite_true]
    refine ⟨?_,hb.2,?_⟩
    · simpa only [WordHashPhysicalLoops.resume,same,ite_true] using hb.1
    · have guardCost:=hg.2.2.2
      dsimp only [checked,popped] at cost guardCost hc
      omega
  · dsimp only [expected] at same
    have selected : checked.1.2=false := by rw [ht];exact decide_eq_false same
    have hr:=WordHashCommonBackendCore.list_refines dataWidth base restoreCode restore_supported checked.1.1 expected hg.1 hg.2.1
    have hw:=WordHashCommonBackendLookupStep.kernel_refines dataWidth base .unlinkWrite _ _ hr.1 hr.2
    have cost:=WordHashCommonBackendStackLists.compile_count dataWidth base restoreCode restore_supported checked.1.1
    change (execute (WordHashCommonBackendStackLists.compile dataWidth base restoreCode restore_supported) checked.1.1).2≤616 at cost
    dsimp only [checked,popped] at selected
    simp only [resume,selected,Bool.false_eq_true,ite_false]
    refine ⟨?_,hw.2.1,?_⟩
    · simpa only [WordHashPhysicalLoops.resume,same,ite_false] using hw.1
    · have guardCost:=hg.2.2.2;have kernelCost:=hw.2.2
      dsimp only [checked,popped] at cost guardCost hc kernelCost
      omega

end DynamicLexBFS.WordHashCommonBackendUnlinkLocal
