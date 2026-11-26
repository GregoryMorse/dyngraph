module
public import WordHashCommonBackendCPUDispatch
public import WordHashCommonBackendOwnedArithmetic

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUArithmeticCode
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendRegisterArithmetic (Op)
open WordHashCommonBackendCPUFields (backend lift)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonROMLayout (layout budget)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

def program (dataWidth : Nat) : Op→WordHashCommonBackendCPUTarget.Program dataWidth
  | .copy source target => WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendRegisterArithmetic.copyCode dataWidth source target)
  | .bump up source target => WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendRegisterArithmetic.bumpCode dataWidth up source target)
  | .shift direction source amount target => WordHashCommonBackendCPUShiftCaller.program dataWidth direction source amount target
  | .binary subtract left right target => WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendBinary.program dataWidth subtract left right target)

theorem copy_correct_cost (dataWidth : Nat) (source : WordHashInteriorUnlinkCost.Source) (target : WordHashCallerIR.Location)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (view : State dataWidth)
    (reference : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth physical.core.memory view)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) reference) (cache : Cache dataWidth (backend dataWidth view)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (program dataWidth (.copy source target)) physical).1.core.memory
      (WordHashCommonBackendOwnedArithmetic.run dataWidth (.copy source target) view).1 ∧
      (WordHashCommonBackendCPUTarget.execute (program dataWidth (.copy source target)) physical).2≤192 := by
  obtain ⟨address,value,full⟩:=core
  have loaded:=WordHashCommonBackendCPUActionSetup.source_correct_cost dataWidth source physical view bank cache
  have specification:=WordHashCommonBackendAtomic.source_refines dataWidth source (backend dataWidth view) ⟨reference,address,value⟩ full cache
  have written:=WordHashCommonBackendCPUActionSetup.write_correct_cost dataWidth target
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.source dataWidth source)) physical).1
    (lift dataWidth view (WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.source dataWidth source) (backend dataWidth view)).1)
    loaded.1 specification.2
  refine ⟨written.1,?_⟩
  change _+_≤192
  have first:=loaded.2
  have last:=written.2
  omega

theorem bump_correct_cost (dataWidth : Nat) (up : Bool) (source : WordHashInteriorUnlinkCost.Source) (target : WordHashCallerIR.Location)
    (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)) (view : State dataWidth)
    (reference : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth physical.core.memory view)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) reference) (cache : Cache dataWidth (backend dataWidth view)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (program dataWidth (.bump up source target)) physical).1.core.memory
      (WordHashCommonBackendOwnedArithmetic.run dataWidth (.bump up source target) view).1 ∧
      (WordHashCommonBackendCPUTarget.execute (program dataWidth (.bump up source target)) physical).2≤192 := by
  obtain ⟨address,value,full⟩:=core
  let loadedPhysical:=(WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.source dataWidth source)) physical).1
  let loadedView:=lift dataWidth view (WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.source dataWidth source) (backend dataWidth view)).1
  have loaded:=WordHashCommonBackendCPUActionSetup.source_correct_cost dataWidth source physical view bank cache
  have sourceSpec:=WordHashCommonBackendAtomic.source_refines dataWidth source (backend dataWidth view) ⟨reference,address,value⟩ full cache
  have bumped:=WordHashCommonBackendCPUFieldBump.correct_cost dataWidth up .value loadedPhysical loadedView loaded.1
  have bumpSpec:=WordHashCommonBackendAtomic.bump_refines dataWidth up .value (backend dataWidth loadedView) _ sourceSpec.1 sourceSpec.2
  have written:=WordHashCommonBackendCPUActionSetup.write_correct_cost dataWidth target
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendActions.bump dataWidth up .value)) loadedPhysical).1
    (lift dataWidth loadedView (WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.bump dataWidth up .value) (backend dataWidth loadedView)).1)
    bumped.1 bumpSpec.2
  refine ⟨written.1,?_⟩
  have scalar (a b c : Nat) (ha : a≤40) (hb : b=(if up then 29 else 30)) (hc : c=23) : a+(b+c)≤192 := by
    as_aux_lemma => cases up <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hb <;> omega
  exact scalar _ _ _ loaded.2 bumped.2 written.2

theorem correct_cost (dataWidth : Nat) (op : Op) (physical : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (view : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth physical.core.memory view)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) reference) (cache : Cache dataWidth (backend dataWidth view)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (program dataWidth op) physical).1.core.memory (WordHashCommonBackendOwnedArithmetic.run dataWidth op view).1 ∧
      (WordHashCommonBackendCPUTarget.execute (program dataWidth op) physical).2≤192 := by
  cases op with
  | copy source target => exact copy_correct_cost dataWidth source target physical view reference bank core cache
  | bump up source target => exact bump_correct_cost dataWidth up source target physical view reference bank core cache
  | shift direction source amount target =>
    have actual:=WordHashCommonBackendCPUShiftCaller.correct_cost dataWidth direction source amount target physical view bank reference core cache
    exact ⟨actual.1,Nat.le_trans actual.2 (by decide)⟩
  | binary subtract left right target =>
    obtain ⟨address,value,full⟩:=core
    have actual:=WordHashCommonBackendCPUHashCaller.binary_correct_cost dataWidth subtract left right target physical view bank ⟨reference,address,value⟩ full cache
    exact ⟨actual.1,Nat.le_trans actual.2 (by decide)⟩

end DynamicLexBFS.WordHashCommonBackendCPUArithmeticCode
