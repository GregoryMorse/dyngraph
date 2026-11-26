module
public import WordHashCommonBackendOwnedInput

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCoreUnique
open WordHashCommonBackendMachine (State)
open WordHashCommonBackendCore (CoreRep)
open WordHashInteriorUnlinkCost (SavedField savedGet)

theorem saved_ext {dataWidth : Nat} (left right : WordHashInteriorUnlink.Saved dataWidth)
    (same : ∀ field : SavedField,savedGet left field=savedGet right field) : left=right := by
  cases left with
  | mk la ln lk lv =>
    cases right with
    | mk ra rn rk rv =>
      have ha : la=ra := same .address
      have hn : ln=rn := same .next
      have hk : lk=rk := same .key
      have hv : lv=rv := same .value
      cases ha;cases hn;cases hk;cases hv;rfl

theorem core_unique (dataWidth : Nat) (state : State dataWidth)
    (left right : WordHashPhysicalStack.State dataWidth)
    (hl : CoreRep dataWidth state left) (hr : CoreRep dataWidth state right) : left=right := by
  obtain ⟨la,lv,hl⟩:=hl
  obtain ⟨ra,rv,hr⟩:=hr
  have store : left.store=right.store :=
    (WordHashCommonBackendRepresentation.store_project hl.memory).symm.trans
      (WordHashCommonBackendRepresentation.store_project hr.memory)
  have fields (field : WordHashCommonBackendMachine.Field) :
      WordHashCommonBackendRepresentation.field ⟨left,la,lv⟩ field=
      WordHashCommonBackendRepresentation.field ⟨right,ra,rv⟩ field :=
    WordHashCommonRAM.data_injective _ ((hl.fields field).symm.trans (hr.fields field))
  have sp : left.sp=right.sp := fields .sp
  have cursor : left.cursor=right.cursor := fields .cursor
  have saved : left.saved=right.saved := saved_ext left.saved right.saved (fun field=>fields (.saved field))
  cases left;cases right;cases store;cases sp;cases saved;cases cursor;rfl

theorem ready_for_core (dataWidth : Nat) (state : WordHashCommonBackendOwnedCaller.State dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (ready : WordHashCommonBackendOwnedInput.Ready dataWidth state)
    (core : CoreRep dataWidth state.current.control.bank.bank.backend physical) :
    ∃ input control,WordHashCommonBackendControlState.Rep state.current.control control ∧
      WordHashCommonBackendOwnedCaller.OwnedRep state input ∧ control.core=physical := by
  obtain ⟨_,input,control,h,owned⟩:=ready
  exact ⟨input,control,h,owned,core_unique dataWidth state.current.control.bank.bank.backend control.core physical h.1 core⟩

end DynamicLexBFS.WordHashCommonBackendCoreUnique
