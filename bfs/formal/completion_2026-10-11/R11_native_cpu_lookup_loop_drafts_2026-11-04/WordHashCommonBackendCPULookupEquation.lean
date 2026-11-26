module
public import WordHashCommonBackendCPULookupLoop

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPULookupEquation
open WordHashLookupPacket (Word)
open WordHashCommonBackendCPULookupRound (Live round fuel)
open WordHashCommonBackendCPULookupLoop (profile)

theorem profile_equation (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    profile dataWidth base state=
      let checked:=round dataWidth base state
      if checked.1.2 then (checked.1.1,checked.2)
      else
        let returned:=profile dataWidth base checked.1.1
        (returned.1,checked.2+returned.2) :=
  WordHashCommonBackendCPUFuelLoop.equation (round dataWidth base) (fun current=>fuel dataWidth current.val)
    (fun current continuing=>WordHashCommonBackendCPULookupRound.round_decreases dataWidth base current continuing) state

theorem profile_unique (dataWidth : Nat) (base : Word dataWidth) (candidate : Live dataWidth → Live dataWidth × Nat)
    (agrees : ∀ state, candidate state=
      let checked:=round dataWidth base state
      if checked.1.2 then (checked.1.1,checked.2)
      else
        let returned:=candidate checked.1.1
        (returned.1,checked.2+returned.2)) : candidate=profile dataWidth base :=
  WordHashCommonBackendCPUFuelLoop.unique (round dataWidth base) (fun current=>fuel dataWidth current.val)
    (fun current continuing=>WordHashCommonBackendCPULookupRound.round_decreases dataWidth base current continuing) candidate agrees

end DynamicLexBFS.WordHashCommonBackendCPULookupEquation
