module
public import WordHashCommonBackendCPUCache

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCallback
open WordHashLookupPacket (Word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State execute)
open WordHashCommonBackendCPULenses (get memory)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendCPUPrimitive (project lift ordinary)
open WordHashCommonBackendOwnedCaller (CPURegister)
attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

def restored (dataWidth : Nat) (physical : State (layout dataWidth budget)) : State (layout dataWidth budget) :=
  (execute (WordHashCommonBackendCPURestore.program dataWidth) physical).1

def called (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (physical : State (layout dataWidth budget)) : State (layout dataWidth budget) × Nat :=
  WordHashCommonROMNativeCall.invoke dataWidth key (restored dataWidth physical)

def run (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (physical : State (layout dataWidth budget)) : State (layout dataWidth budget) × Nat :=
  let before:=execute (WordHashCommonBackendCPURestore.program dataWidth) physical
  let native:=called dataWidth key physical
  let after:=execute (WordHashCommonBackendCPUCommit.program dataWidth) native.1
  (after.1,before.2.length+native.2+after.2.length)

def ordinaryIndex : CPURegister → Option WordHashCommonPrimitive.Register
  | .existing (.existing (.existing (.existing (.existing (.existing (.ordinary register)))))) => some register
  | _ => none

theorem run_state (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (physical : State (layout dataWidth budget)) :
    (run dataWidth key physical).1=(execute (WordHashCommonBackendCPUCommit.program dataWidth) (called dataWidth key physical).1).1 := rfl

theorem run_charge (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (physical : State (layout dataWidth budget)) :
    (run dataWidth key physical).2=55+(called dataWidth key physical).2 := by
  have arithmetic (n : Nat) : 28+n+27=55+n := by omega
  change (execute (WordHashCommonBackendCPURestore.program dataWidth) physical).2.length+(called dataWidth key physical).2+
    (execute (WordHashCommonBackendCPUCommit.program dataWidth) (called dataWidth key physical).1).2.length=_
  rw [WordHashCommonBackendCPURestore.program_count,WordHashCommonBackendCPUCommit.program_count]
  exact arithmetic _

theorem ordinary_words (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (physical : State (layout dataWidth budget))
    (register : WordHashCommonPrimitive.Register) :
    (run dataWidth key physical).1.core.memory (WordHashCommonBackendCPURestore.cell dataWidth register)=
      (called dataWidth key physical).1.core.registers register := by
  rw [run_state]
  exact WordHashCommonBackendCPUCommit.program_read dataWidth _ register

theorem representation (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (physical : State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (represented : Rep dataWidth physical.core.memory logical)
    (typed : WordHashCommonRAM.Typed (layout dataWidth budget))
    (original : WordHashCommonRAM.Rep (layout dataWidth budget) (memory logical) typed)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth logical.current.control.bank.bank.backend) :
    Rep dataWidth (run dataWidth key physical).1.core.memory (lift logical (called dataWidth key physical).1) := by
  have ready:=WordHashCommonBackendCPUCache.restore_ready dataWidth physical logical represented typed original cache
  have native:=WordHashCommonROMNativeCall.invoke_correct_cost dataWidth key (restored dataWidth physical) typed
    ready.1 ready.2.1 ready.2.2.1 ready.2.2.2.1 ready.2.2.2.2
  have restoredSame:=WordHashCommonBackendCPURestore.restored_structure dataWidth physical logical represented
  have restoredBase:=congrArg (fun state : State (layout dataWidth budget)=>state.base) restoredSame
  have restoredMask:=congrArg (fun state : State (layout dataWidth budget)=>state.mask) restoredSame
  have baseSame : (called dataWidth key physical).1.base=(project logical).base :=
    native.2.1.trans restoredBase
  have maskSame : (called dataWidth key physical).1.mask=(project logical).mask :=
    native.2.2.1.trans restoredMask
  have bankBefore (register : CPURegister) : (called dataWidth key physical).1.core.memory (WordHashCommonBackendCPUStorage.address dataWidth register)=get logical register := by
    have kept:=WordHashCommonBackendCPUStorage.callback_preserves_cpu dataWidth key (restored dataWidth physical) typed
      ready.1 ready.2.1 ready.2.2.1 ready.2.2.2.1 ready.2.2.2.2 register
    exact kept.trans ((congrFun (WordHashCommonBackendCPURestore.program_memory dataWidth physical) _).trans (represented.bank register))
  have nonordinary (register : CPURegister) (none : ordinaryIndex register=Option.none) :
      (execute (WordHashCommonBackendCPUCommit.program dataWidth) (called dataWidth key physical).1).1.core.memory
        (WordHashCommonBackendCPUStorage.address dataWidth register)=get logical register := by
    apply Eq.trans (WordHashCommonBackendCPUCommit.program_nonordinary dataWidth _ register ?_) (bankBefore register)
    intro other same
    have decoded:=congrArg ordinaryIndex same
    rw [none] at decoded
    change Option.none=some other at decoded
    cases decoded
  rw [run_state]
  constructor
  · intro register
    cases register with
    | owned source => exact nonordinary _ rfl
    | existing register =>
      cases register with
      | limit => exact nonordinary _ rfl
      | existing register =>
        cases register with
        | counter counter => exact nonordinary _ rfl
        | existing register =>
          cases register with
          | depth => exact nonordinary _ rfl
          | existing register =>
            cases register with
            | incoming source => exact nonordinary _ rfl
            | existing register =>
              cases register with
              | extra field => exact nonordinary _ rfl
              | existing register =>
                cases register with
                | ordinary register => exact WordHashCommonBackendCPUCommit.program_read dataWidth _ register
                | base => exact (nonordinary _ rfl).trans baseSame.symm
                | mask => exact (nonordinary _ rfl).trans maskSame.symm
  · intro target outside
    exact WordHashCommonBackendCPUCommit.program_frame dataWidth _ target (fun register=>outside (ordinary register))

theorem correct_reference_cost (dataWidth : Nat) (key : WordHashCommonFamily.Entry) (physical : State (layout dataWidth budget))
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (represented : Rep dataWidth physical.core.memory logical)
    (typed : WordHashCommonRAM.Typed (layout dataWidth budget))
    (original : WordHashCommonRAM.Rep (layout dataWidth budget) (memory logical) typed)
    (cache : WordHashCommonBackendRepresentation.Cache dataWidth logical.current.control.bank.bank.backend) :
    WordHashCommonFrontends.project (layout dataWidth budget) (run dataWidth key physical).1.core.memory=
      (WordHashCommonSource.reference (WordHashCommonFamily.source key) typed.core.store).1 ∧
    (run dataWidth key physical).2≤WordHashCommonROMNativeCall.allowance+55 := by
  have ready:=WordHashCommonBackendCPUCache.restore_ready dataWidth physical logical represented typed original cache
  have native:=WordHashCommonROMNativeCall.invoke_correct_cost dataWidth key (restored dataWidth physical) typed
    ready.1 ready.2.1 ready.2.2.1 ready.2.2.2.1 ready.2.2.2.2
  have reference:=WordHashCommonROMNativeCall.invoke_reference dataWidth key (restored dataWidth physical) typed
    ready.1 ready.2.1 ready.2.2.1 ready.2.2.2.1 ready.2.2.2.2
  have bound:=WordHashCommonROMNativeCall.uniform_cost dataWidth key (restored dataWidth physical) typed
    ready.1 ready.2.1 ready.2.2.1 ready.2.2.2.1 ready.2.2.2.2
  constructor
  · rw [run_state]
    have committed:=WordHashCommonBackendCPUCommit.program_rep dataWidth (called dataWidth key physical).1 _ native.1
    exact (WordHashCommonFrontends.project_rep committed).trans ((WordHashCommonFrontends.project_rep native.1).symm.trans reference)
  · rw [run_charge]
    have arithmetic (n limit : Nat) (inside : n≤limit) : 55+n≤limit+55 := by omega
    exact arithmetic _ _ bound

end DynamicLexBFS.WordHashCommonBackendCPUCallback
