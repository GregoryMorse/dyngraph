module
public import WordHashCommonBackendBankLiveFront

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendExtraFrame
open WordHashCommonBackendMachine (State Field Program execute)

def PreservesExtra {dataWidth : Nat} (target : Field) : Program dataWidth → Prop
  | .core _ | .read _ _ | .callback _ => True
  | .capture destination _ => destination≠target
  | .sequence first second => PreservesExtra target first ∧ PreservesExtra target second
  | .branch _ _ _ yes no => PreservesExtra target yes ∧ PreservesExtra target no

theorem execute_preserves (dataWidth : Nat) (target : Field) (program : Program dataWidth)
    (h : PreservesExtra target program) (state : State dataWidth) :
    (execute program state).1.extra target=state.extra target := by
  induction program generalizing state with
  | core code | read source destination | callback entry => rfl
  | capture destination source =>
    exact WordHashCommonBackendMachine.put_other state destination target _ (Ne.symm h)
  | sequence first second ihf ihs =>
    exact (ihs h.2 (execute first state).1).trans (ihf h.1 state)
  | branch comparison left right yes no ihy ihn =>
    simp only [execute]
    split
    · exact ihy h.1 state
    · exact ihn h.2 state

theorem source_preserves_address (dataWidth : Nat) (source : WordHashInteriorUnlinkCost.Source) :
    PreservesExtra .address (WordHashCommonBackendActions.source dataWidth source) := by
  cases source <;> simp [WordHashCommonBackendActions.source,WordHashCommonBackendActions.copy,PreservesExtra]

theorem write_preserves_address (dataWidth : Nat) (location : WordHashCallerIR.Location) :
    PreservesExtra .address (WordHashCommonBackendActions.writeRegister dataWidth location) := by
  simp [WordHashCommonBackendActions.writeRegister,WordHashCommonBackendActions.through,
    WordHashCommonBackendActions.atom,PreservesExtra]

end DynamicLexBFS.WordHashCommonBackendExtraFrame
