module
public import WordHashCommonBackendCPUOwnedFound
public import WordHashCommonBackendOwnedInside

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedEraseReady
open WordHashLookupPacket (Word)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)

theorem missing (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (WordHashCommonBackendCPUEraseGuards.missing dataWidth state).1 := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=WordHashCommonBackendCPUOwnedEraseFront.missing_correct_cost dataWidth state logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input physical actual.1

theorem loadMissing (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (WordHashCommonBackendCPUEraseGuards.loadMissing dataWidth state).1 := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=WordHashCommonBackendCPUOwnedEraseFront.load_missing_correct_cost dataWidth state logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input physical actual.1

theorem last (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (WordHashCommonBackendCPUEraseLast.run dataWidth state).1 := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=WordHashCommonBackendCPUOwnedEraseFront.last_correct_cost dataWidth state logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input physical actual.1

theorem searched (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (WordHashCommonBackendCPUEraseFront.searchedRun dataWidth base state hword) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=WordHashCommonBackendCPUOwnedEraseFront.searched_correct_cost dataWidth base state hword logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _ actual.1

theorem loaded (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (WordHashCommonBackendCPUEraseFront.loadedRun dataWidth state) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=WordHashCommonBackendCPUOwnedEraseFront.loaded_correct_cost dataWidth base state logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedEraseReady
