module
public import WordHashCommonBackendCPUCallbackContinuation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCallbackSequence
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUCallbackContinuation (Ready typedAfter logicalAfter)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

structure State (dataWidth : Nat) where
  physical : WordHashCommonMetadataMachine.State (layout dataWidth budget)
  logical : WordHashCommonBackendOwnedCaller.State dataWidth
  typed : WordHashCommonRAM.Typed (layout dataWidth budget)

def Good (dataWidth : Nat) (state : State dataWidth) : Prop :=
  Ready dataWidth state.physical state.logical state.typed

def step (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State dataWidth) : State dataWidth × Nat :=
  let actual:=WordHashCommonBackendCPUCallback.run dataWidth key state.physical
  (⟨actual.1,logicalAfter dataWidth key state.physical state.logical,typedAfter dataWidth key state.typed⟩,actual.2)

def run (dataWidth : Nat) : List WordHashCommonFamily.Entry → State dataWidth → State dataWidth × Nat
  | [],state => (state,0)
  | key::rest,state =>
      let next:=step dataWidth key state
      let tail:=run dataWidth rest next.1
      (tail.1,next.2+tail.2)

theorem step_good_cost (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (state : State dataWidth)
    (good : Good dataWidth state) :
    Good dataWidth (step dataWidth key state).1 ∧ (step dataWidth key state).2≤WordHashCommonROMNativeCall.allowance+55 := by
  exact ⟨WordHashCommonBackendCPUCallbackContinuation.advance_ready dataWidth key state.physical state.logical state.typed good,
    (WordHashCommonBackendCPUCallback.correct_reference_cost dataWidth key state.physical state.logical good.1 state.typed good.2.1 good.2.2).2⟩

theorem run_good_cost (dataWidth : Nat) (keys : List WordHashCommonFamily.Entry) (state : State dataWidth)
    (good : Good dataWidth state) :
    Good dataWidth (run dataWidth keys state).1 ∧
      (run dataWidth keys state).2≤keys.length*(WordHashCommonROMNativeCall.allowance+55) := by
  induction keys generalizing state with
  | nil => exact ⟨good,by simp only [run,List.length_nil,Nat.zero_mul,Nat.le_refl]⟩
  | cons key rest ih =>
    have first:=step_good_cost dataWidth key state good
    have tail:=ih (step dataWidth key state).1 first.1
    constructor
    · exact tail.1
    · change (step dataWidth key state).2+(run dataWidth rest (step dataWidth key state).1).2≤_
      have sum:=Nat.add_le_add first.2 tail.2
      have arithmetic (n c : Nat) : c+n*c=(n+1)*c := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
      simpa only [List.length_cons,arithmetic] using sum

end DynamicLexBFS.WordHashCommonBackendCPUCallbackSequence
