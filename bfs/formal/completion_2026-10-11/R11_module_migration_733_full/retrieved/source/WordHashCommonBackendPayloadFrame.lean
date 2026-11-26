module
public import WordHashCommonBackendExtraFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendPayloadFrame
open WordHashCommonBackendMachine (State execute)
open WordHashCommonBackendExtraFrame (PreservesExtra execute_preserves)

theorem operands_frame (dataWidth : Nat) (left : WordHashInteriorUnlinkCost.Source) (right : WordHashCallerIR.Location) :
    PreservesExtra .address (WordHashCommonBackendOperands.program dataWidth left right) := by
  exact ⟨WordHashCommonBackendExtraFrame.source_preserves_address dataWidth left,⟨True.intro,True.intro⟩⟩

theorem binary_frame (dataWidth : Nat) (subtract : Bool) (left : WordHashInteriorUnlinkCost.Source)
    (right destination : WordHashCallerIR.Location) :
    PreservesExtra .address (WordHashCommonBackendBinary.program dataWidth subtract left right destination) := by
  refine ⟨operands_frame dataWidth left right,?_,WordHashCommonBackendExtraFrame.write_preserves_address dataWidth destination⟩
  simp [WordHashCommonBackendBinary.suffix,WordHashCommonBackendActions.atom,PreservesExtra]

theorem shift_address (dataWidth : Nat) (state : State dataWidth) :
    (WordHashCommonBackendShift.suffix dataWidth state).1.extra .address=state.extra .address := by
  exact WordHashCommonBackendMachine.put_other state .value .address _ (by decide)

theorem shifted_address (dataWidth : Nat) (state : State dataWidth) :
    (WordHashCommonBackendHash.shifted dataWidth state).1.extra .address=state.extra .address := by
  have ho:=execute_preserves dataWidth .address _ (operands_frame dataWidth (.register (.argument .start)) (.argument .capacity)) state
  have hs:=shift_address dataWidth
    (execute (WordHashCommonBackendOperands.program dataWidth (.register (.argument .start)) (.argument .capacity)) state).1
  have hw:=execute_preserves dataWidth .address _ (WordHashCommonBackendExtraFrame.write_preserves_address dataWidth (.packet false .query))
    (WordHashCommonBackendShift.suffix dataWidth
      (execute (WordHashCommonBackendOperands.program dataWidth (.register (.argument .start)) (.argument .capacity)) state).1).1
  exact hw.trans (hs.trans ho)

theorem hash_address (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg) (state : State dataWidth) :
    (WordHashCommonBackendHash.profile dataWidth reg state).1.extra .address=state.extra .address := by
  have hp:=execute_preserves dataWidth .address _
    (binary_frame dataWidth false (.register (.parameter .salt)) (.packet false reg) (.argument .start)) state
  have ha:=execute_preserves dataWidth .address _
    (binary_frame dataWidth true (.literal dataWidth) (.parameter .bits) (.argument .capacity))
    (execute (WordHashCommonBackendHash.productProgram dataWidth reg) state).1
  have hs:=shifted_address dataWidth
    (execute (WordHashCommonBackendHash.amountProgram dataWidth)
      (execute (WordHashCommonBackendHash.productProgram dataWidth reg) state).1).1
  exact hs.trans (ha.trans hp)

theorem ingress_instruction_address (dataWidth : Nat) (code : WordHashCallerIngress.Instruction)
    (state : WordHashCommonBackendIngress.State dataWidth) :
    (WordHashCommonBackendIngress.instruction dataWidth code state).1.backend.extra .address=state.backend.extra .address := by
  have hw:=execute_preserves dataWidth .address _
    (WordHashCommonBackendExtraFrame.write_preserves_address dataWidth code.1)
    (WordHashCommonBackendIngress.load dataWidth code.2 state).1.backend
  exact hw.trans (WordHashCommonBackendMachine.put_other state.backend .value .address _ (by decide))

theorem ingress_address (dataWidth : Nat) (code : List WordHashCallerIngress.Instruction)
    (state : WordHashCommonBackendIngress.State dataWidth) :
    (WordHashCommonBackendIngress.profile dataWidth code state).1.backend.extra .address=state.backend.extra .address := by
  induction code generalizing state with
  | nil => rfl
  | cons first rest ih =>
    exact (ih (WordHashCommonBackendIngress.instruction dataWidth first state).1).trans
      (ingress_instruction_address dataWidth first state)

theorem front_address (dataWidth : Nat) (destination refresh : Bool) (state : WordHashCommonBackendIngress.State dataWidth) :
    (WordHashCommonBackendBankFront.front dataWidth destination refresh state).1.backend.extra .address=state.backend.extra .address := by
  unfold WordHashCommonBackendBankFront.front
  simp only [WordHashCommonBackendMachine.callback_extra]
  exact ingress_address dataWidth WordHashCallerIngress.program state

theorem live_front_address (dataWidth : Nat) (destination refresh : Bool) (state : WordHashCommonBackendBankState.Live dataWidth) :
    (WordHashCommonBackendBankLiveFront.front dataWidth destination refresh state).1.val.backend.extra .address=state.val.backend.extra .address :=
  front_address dataWidth destination refresh state.val

theorem live_hash_address (dataWidth : Nat) (reg : WordHashScalarLanguage.Reg) (state : WordHashCommonBackendBankState.Live dataWidth) :
    (WordHashCommonBackendBankLiveFront.hash dataWidth reg state).1.val.backend.extra .address=state.val.backend.extra .address :=
  hash_address dataWidth reg state.val.backend

theorem live_hashed_address (dataWidth : Nat) (destination : Bool) (reg : WordHashScalarLanguage.Reg)
    (state : WordHashCommonBackendBankState.Live dataWidth) :
    (WordHashCommonBackendBankLiveFront.hashed dataWidth destination reg state).1.val.backend.extra .address=state.val.backend.extra .address := by
  exact (live_hash_address dataWidth reg (WordHashCommonBackendBankLiveFront.front dataWidth destination false state).1).trans
    (live_front_address dataWidth destination false state)

end DynamicLexBFS.WordHashCommonBackendPayloadFrame
