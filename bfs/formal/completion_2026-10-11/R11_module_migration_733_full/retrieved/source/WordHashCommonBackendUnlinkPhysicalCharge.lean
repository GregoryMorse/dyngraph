module
public import WordHashCommonBackendUnlinkCall
public import WordHashPhysicalUnlinkCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendUnlinkPhysicalCharge
open WordHashLookupPacket (Word word)

theorem descend_visits {width : Nat} (base : Nat) (depth : Word width)
    (state : WordHashPhysicalStack.State width) :
    WordHashUnlinkMachine.visits base state≤(WordHashPhysicalLoopCost.descendProfile base depth state).2 := by
  generalize hn : (WordHashInteriorLookup.fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing depth state with
  | ind n ih =>
    subst n
    rw [WordHashPhysicalLoopCost.descendProfile,WordHashUnlinkMachine.visits]
    generalize ha : (WordHashPhysicalLoopCost.advanceProfile base state).1=decision
    have he : WordHashUnlinkMachine.advance base state=decision :=
      (WordHashPhysicalLoopCost.advance_erasure base state).symm.trans ha
    rw [he]
    cases decision with
    | halt result => dsimp only;omega
    | more next =>
      have hd:=WordHashUnlinkMachine.more_fuel base state next he
      have child:=ih _ (by omega) (word width (depth.val+1)) next rfl
      dsimp only
      omega

theorem unlink_visits {width : Nat} (base : Nat) (state : WordHashPhysicalStack.State width) :
    WordHashUnlinkMachine.visits base state≤(WordHashPhysicalLoopCost.unlinkProfile base state).2 := by
  have child:=descend_visits base (word width 0) state
  dsimp only [WordHashPhysicalLoopCost.unlinkProfile]
  omega

theorem chain_visits {width : Nat} (base : Word width) (state : WordHashPhysicalStack.State width) :
    WordHashUnlinkMachine.visits base.val (WordHashCommonBackendUnlinkEdges.prefixExpected base state)≤
      (WordHashPhysicalUnlinkCost.chainProfile base.val state).2 := by
  have child:=unlink_visits base.val (WordHashCommonBackendUnlinkEdges.prefixExpected base state)
  have included : (WordHashPhysicalLoopCost.unlinkProfile base.val
      (WordHashCommonBackendUnlinkEdges.prefixExpected base state)).2≤
      (WordHashPhysicalUnlinkCost.chainProfile base.val state).2 := by
    dsimp only [WordHashPhysicalUnlinkCost.chainProfile]
    simp only [WordHashPhysicalUnlinkCost.prepare_erasure,WordHashPhysicalStack.run_phase_erasure]
    change (WordHashPhysicalLoopCost.unlinkProfile base.val
      (WordHashPhysicalKernels.prepareUnlink base.val
        (WordHashPhysicalStack.run base.val WordHashInteriorKernelCost.rootPushCode state))).2≤_
    omega
  exact Nat.le_trans child included
end DynamicLexBFS.WordHashCommonBackendUnlinkPhysicalCharge
