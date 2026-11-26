module
public import WordHashCommonBackendCPUUnlinkAdvance

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUUnlinkRound
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPULookupRound (Live fuel)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUUnlinkLeaves (Stable)
open WordHashCommonBackendCPUUnlinkAdvance (decisionPair)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance
  WordHashCommonBackendCPUUnlinkAdvance.profile WordHashCommonBackendCPUUnlinkAdvance.run

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Bool :=
  WordHashCommonBackendCPUUnlinkLeaves.test dataWidth (WordHashCommonBackendCPUUnlinkAdvance.run dataWidth base state)
def charge (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Nat :=
  WordHashCommonBackendCPUUnlinkAdvance.charge dataWidth base state+
    WordHashCommonBackendCPUUnlinkLeaves.testCharge dataWidth (WordHashCommonBackendCPUUnlinkAdvance.run dataWidth base state)

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (run dataWidth base state).1.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (decisionPair (WordHashUnlinkMachine.advance base.val reference)).1 ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      (run dataWidth base state).2= !(decisionPair (WordHashUnlinkMachine.advance base.val reference)).2 ∧ ((WordHashCommonBackendCPUUnlinkAdvance.profile dataWidth base state).2+
        WordHashCommonBackendCPUUnlinkLeaves.testCharge dataWidth (WordHashCommonBackendCPUUnlinkAdvance.run dataWidth base state))≤2*WordHashCommonROMNativeCall.allowance+2719 := by
  unfold run
  generalize advanced_eq : WordHashCommonBackendCPUUnlinkAdvance.run dataWidth base state = advanced
  have before:=WordHashCommonBackendCPUUnlinkAdvance.correct_cost dataWidth base state logical reference bank core cache
  rw [advanced_eq] at before
  obtain ⟨view,b,c,k,s,cost⟩:=before
  cases outcome : WordHashUnlinkMachine.advance base.val reference with
  | halt target =>
    rw [outcome] at c
    obtain ⟨following,fb,fc,fk,fs,flag,bounded⟩:=WordHashCommonBackendCPUUnlinkLeaves.test_correct_cost dataWidth advanced view target b c.1 k
    have selected : (WordHashCommonBackendCPUUnlinkLeaves.test dataWidth advanced).2=true := by
      rw [flag,c.2,WordHashCommonCode.small_value (layout dataWidth budget) 0 (by decide)]
      rfl
    exact ⟨following,fb,fc,fk,fs.trans s,selected,by omega⟩
  | more target =>
    rw [outcome] at c
    obtain ⟨following,fb,fc,fk,fs,flag,bounded⟩:=WordHashCommonBackendCPUUnlinkLeaves.test_correct_cost dataWidth advanced view target b c.1 k
    have selected : (WordHashCommonBackendCPUUnlinkLeaves.test dataWidth advanced).2=false := by
      rw [flag,c.2,WordHashCommonCode.small_value (layout dataWidth budget) 1 (by decide)]
      rfl
    exact ⟨following,fb,fc,fk,fs.trans s,selected,by omega⟩

theorem decreases (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (continuing : ¬(run dataWidth base state).2=true) :
    fuel dataWidth (run dataWidth base state).1.val<fuel dataWidth state.val := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  obtain ⟨following,fb,fc,_,_,flag,_⟩:=correct_cost dataWidth base state logical reference bank core cache
  cases outcome : WordHashUnlinkMachine.advance base.val reference with
  | halt target =>
    rw [outcome] at flag
    exact False.elim (continuing flag)
  | more target =>
    rw [outcome] at fc
    have before:=WordHashCommonBackendCPULookupRound.fuel_matches dataWidth state.val logical reference bank core
    have after:=WordHashCommonBackendCPULookupRound.fuel_matches dataWidth (run dataWidth base state).1.val following target fb fc
    have exactDrop:=WordHashUnlinkMachine.more_fuel base.val reference target outcome
    rw [before,after]
    omega

end DynamicLexBFS.WordHashCommonBackendCPUUnlinkRound
