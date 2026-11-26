module
public import WordHashCommonBackendCPUOwnedStack
public import WordHashCommonBackendOwnedProtectedUnlink

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedProtectedUnlink
open WordHashLookupPacket (Word word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)
open WordHashInteriorUnlinkCost (popCode)
open WordHashCommonBackendUnlinkLocal (pop_supported)

def run (dataWidth : Nat) (base : Word dataWidth) (again destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth :=
  let saved:=WordHashCommonBackendCPUCoreList.run dataWidth base (WordHashPhysicalErase.savedCode again) (WordHashPhysicalErase.saved_only again) state
  let savedValid:=WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base (WordHashPhysicalErase.savedCode again) (WordHashPhysicalErase.saved_only again) state valid
  let removed:=WordHashCommonBackendCPUOwnedEraseUnlink.run dataWidth base destination key saved savedValid hword
  WordHashCommonBackendCPUCoreList.run dataWidth base popCode pop_supported removed

def profile (dataWidth : Nat) (base : Word dataWidth) (again destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let saved:=WordHashCommonBackendCPUCoreList.run dataWidth base (WordHashPhysicalErase.savedCode again) (WordHashPhysicalErase.saved_only again) state
  let savedValid:=WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base (WordHashPhysicalErase.savedCode again) (WordHashPhysicalErase.saved_only again) state valid
  let removed:=WordHashCommonBackendCPUOwnedEraseUnlink.run dataWidth base destination key saved savedValid hword
  (run dataWidth base again destination key state valid hword,
    (WordHashCommonBackendCPUResume.listProfile dataWidth base (WordHashPhysicalErase.savedCode again) (WordHashPhysicalErase.saved_only again) state).2+
    (WordHashCommonBackendCPUOwnedEraseUnlink.profile dataWidth base destination key saved savedValid hword).2+
    (WordHashCommonBackendCPUResume.listProfile dataWidth base popCode pop_supported removed).2)

def visits (dataWidth : Nat) (base : Word dataWidth) (again destination : Bool) (key : Operand) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : Nat :=
  WordHashCommonBackendCPUOwnedUnlinkPrepared.visits dataWidth base destination key input
    (WordHashCommonBackendOwnedRefresh.reference destination input
      (WordHashCommonBackendOwnedStack.reference base (WordHashPhysicalErase.savedCode again) physical))

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedUnlinkPrepared.visits visits

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (again destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth base again destination key state valid hword) input
      (WordHashCommonBackendOwnedProtectedUnlink.reference base again destination key input physical) ∧
      WordHashCommonBackendCPUDepthFields.Typed dataWidth (run dataWidth base again destination key state valid hword).val (word dataWidth 0) ∧
      (profile dataWidth base again destination key state valid hword).2≤7*WordHashCommonROMNativeCall.allowance+16619+
        (3*WordHashCommonROMNativeCall.allowance+9682)*visits dataWidth base again destination key input physical := by
  let saved:=WordHashCommonBackendCPUCoreList.run dataWidth base (WordHashPhysicalErase.savedCode again) (WordHashPhysicalErase.saved_only again) state
  let savedValid:=WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base (WordHashPhysicalErase.savedCode again) (WordHashPhysicalErase.saved_only again) state valid
  have first:=WordHashCommonBackendCPUOwnedStack.correct_cost dataWidth base (WordHashPhysicalErase.savedCode again) (WordHashPhysicalErase.saved_only again)
    state logical input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=first.1
  have removed:=WordHashCommonBackendCPUOwnedEraseUnlink.correct_cost dataWidth base destination key saved savedValid hword
    middle input (WordHashCommonBackendOwnedStack.reference base (WordHashPhysicalErase.savedCode again) physical) b c k o
  obtain ⟨afterRemoval,rb,rc,rk,ro⟩:=removed.1
  have restored:=WordHashCommonBackendCPUOwnedStack.correct_cost dataWidth base popCode pop_supported
    (WordHashCommonBackendCPUOwnedEraseUnlink.run dataWidth base destination key saved savedValid hword)
    afterRemoval input _ rb rc rk ro
  have typed:=WordHashCommonBackendCPUOwnedStack.typed dataWidth base popCode pop_supported
    (WordHashCommonBackendCPUOwnedEraseUnlink.run dataWidth base destination key saved savedValid hword) (word dataWidth 0) removed.2.1
  refine ⟨restored.1,typed,?_⟩
  have saveBound : (WordHashCommonBackendCPUResume.listProfile dataWidth base (WordHashPhysicalErase.savedCode again) (WordHashPhysicalErase.saved_only again) state).2≤1792 := by
    cases again <;> exact first.2
  have popBound : (WordHashCommonBackendCPUResume.listProfile dataWidth base popCode pop_supported
      (WordHashCommonBackendCPUOwnedEraseUnlink.run dataWidth base destination key saved savedValid hword)).2≤1792 := restored.2
  have removedBound : (WordHashCommonBackendCPUOwnedEraseUnlink.profile dataWidth base destination key saved savedValid hword).2≤
      7*WordHashCommonROMNativeCall.allowance+13035+(3*WordHashCommonROMNativeCall.allowance+9682)*visits dataWidth base again destination key input physical := by
    unfold visits
    exact removed.2.2
  change _+_+_≤_
  have summed (a b c allowance tail : Nat) (first : a≤1792) (second : b≤7*allowance+13035+tail) (third : c≤1792) :
      a+b+c≤7*allowance+16619+tail := by
    as_aux_lemma => omega
  exact summed _ _ _ _ _ saveBound removedBound popBound

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (again destination : Bool) (key : Operand)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base again destination key state valid hword) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base again destination key state ⟨logical,bank,cache,input,physical,control,owned⟩ hword
    logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedProtectedUnlink
