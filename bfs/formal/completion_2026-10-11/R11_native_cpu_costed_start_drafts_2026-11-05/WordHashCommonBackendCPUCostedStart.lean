module
public import WordHashCommonBackendCPUStartupView
public import WordHashCommonLiteralWrites

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCostedStart
open WordHashLookupPacket (word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPULookupRound (Live Ready)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMSetupRuntime.run WordHashCommonLiteralWrites.run

def initial (dataWidth : Nat) (physical : WordHashPhysicalControl.State dataWidth) : WordHashCommonMetadataMachine.State (layout dataWidth budget) :=
  {core:=
    {memory:=WordHashCommonInputMemory.memory (layout dataWidth budget) physical.core.store,
     registers:=fun _=>word (width (layout dataWidth budget)) 0},
   base:=word (width (layout dataWidth budget)) 0,
   mask:=word (width (layout dataWidth budget)) 0}

def prepared (dataWidth : Nat) (physical : WordHashPhysicalControl.State dataWidth) := WordHashCommonROMSetupRuntime.run dataWidth (initial dataWidth physical)

def view (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :=
  WordHashCommonBackendCPUStartupView.view dataWidth input physical (prepared dataWidth physical)

def raw (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :=
  let machine:=prepared dataWidth physical
  {machine with
    core:=WordHashCommonLiteralWrites.run (layout dataWidth budget) (WordHashCommonBackendCPUStorage.address dataWidth)
      (WordHashCommonBackendOwnedCaller.read (view dataWidth input physical)) WordHashCommonBackendOwnedCaller.registers machine.core}

def charge (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :=
  WordHashCommonROMSetupRuntime.charge dataWidth (initial dataWidth physical)+
    WordHashCommonLiteralWrites.charge (layout dataWidth budget) (WordHashCommonBackendCPUStorage.address dataWidth)
      (WordHashCommonBackendOwnedCaller.read (view dataWidth input physical)) WordHashCommonBackendOwnedCaller.registers (prepared dataWidth physical).core

theorem bank (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCPUInstructions.Rep dataWidth (raw dataWidth input physical).core.memory (view dataWidth input physical) := by
  have generic (d : Nat) (logical : WordHashCommonBackendOwnedCaller.State d)
      (before : WordHashCommonPrimitive.Machine (layout d budget)) (memory : before.memory=WordHashCommonBackendCPULenses.memory logical) :
      WordHashCommonBackendCPUInstructions.Rep d
        (WordHashCommonLiteralWrites.run (layout d budget) (WordHashCommonBackendCPUStorage.address d)
          (WordHashCommonBackendOwnedCaller.read logical) WordHashCommonBackendOwnedCaller.registers before).memory logical := by
    as_aux_lemma =>
      rw [WordHashCommonLiteralWrites.memory,memory]
      exact WordHashCommonBackendCPUInstructions.installed_rep d logical
  exact generic dataWidth (view dataWidth input physical) (prepared dataWidth physical).core rfl

theorem ready (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Ready dataWidth (raw dataWidth input physical) := by
  have typed:=WordHashCommonROMSetupRuntime.typed dataWidth (initial dataWidth physical) _ (WordHashCommonInputMemory.typed_rep (layout dataWidth budget) physical.core.store)
  have control:=WordHashCommonBackendCPUStartupView.control dataWidth input physical (prepared dataWidth physical) typed
  exact ⟨view dataWidth input physical,physical.core,bank dataWidth input physical,control.1,
    WordHashCommonROMSetupRuntime.cache_fields dataWidth (initial dataWidth physical)⟩

def construct (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Live dataWidth :=
  ⟨raw dataWidth input physical,ready dataWidth input physical⟩

theorem result (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Result dataWidth (construct dataWidth input physical) input physical := by
  have typed:=WordHashCommonROMSetupRuntime.typed dataWidth (initial dataWidth physical) _ (WordHashCommonInputMemory.typed_rep (layout dataWidth budget) physical.core.store)
  exact ⟨view dataWidth input physical,bank dataWidth input physical,
    WordHashCommonBackendCPUStartupView.control dataWidth input physical (prepared dataWidth physical) typed,
    WordHashCommonROMSetupRuntime.cache_fields dataWidth (initial dataWidth physical),
    WordHashCommonBackendCPUStartupView.owned dataWidth input physical (prepared dataWidth physical)⟩

theorem valid (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : Valid dataWidth (construct dataWidth input physical) :=
  WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input physical (result dataWidth input physical)

theorem charge_exact (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    charge dataWidth input physical=5*dataWidth+30*WordHashCommonROMInstall.nativeCode.length+752 := by
  rw [charge,WordHashCommonROMSetupRuntime.charge_exact,WordHashCommonLiteralWrites.charge_exact,WordHashCommonBackendOwnedCaller.registers_length]

end DynamicLexBFS.WordHashCommonBackendCPUCostedStart
