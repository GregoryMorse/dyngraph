module
public import WordHashCommonBackendCPUResidentHistory
public import WordHashCommonROMSetupRuntime

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUStartupView
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity

def native (dataWidth : Nat) (physical : WordHashPhysicalControl.State dataWidth) (prepared : WordHashCommonMetadataMachine.State (layout dataWidth budget)) : WordHashCommonBackendMachine.State dataWidth :=
  {machine:=prepared,
   extra:=fun field=>WordHashCommonRAM.data (layout dataWidth budget)
     (WordHashCommonBackendRepresentation.field ⟨physical.core,word dataWidth 0,word dataWidth 0⟩ field)}

def view (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) (prepared : WordHashCommonMetadataMachine.State (layout dataWidth budget)) : State dataWidth :=
  {current:=
    {control:=
      {bank:=
        {bank:=
          {backend:=native dataWidth physical prepared,
           incoming:=fun source=>WordHashCommonRAM.data (layout dataWidth budget) (WordHashCallerIngress.read input source)},
         depth:=word (width (layout dataWidth budget)) 0},
       counters:=fun counter=>WordHashCommonRAM.data (layout dataWidth budget) (WordHashCommonBackendControlState.value physical counter)},
     limit:=WordHashCommonRAM.data (layout dataWidth budget) input.limit},
   owned:=fun source=>WordHashCommonRAM.data (layout dataWidth budget) (WordHashCallerIngress.read input source)}

theorem control (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (prepared : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (memory : WordHashCommonRAM.Rep (layout dataWidth budget) prepared.core.memory (WordHashCommonInputMemory.typed (layout dataWidth budget) physical.core.store)) :
    WordHashCommonBackendControlState.Rep (view dataWidth input physical prepared).current.control physical :=
  ⟨⟨word dataWidth 0,word dataWidth 0,⟨⟨_,memory,rfl⟩,fun _=>rfl⟩⟩,fun _=>rfl⟩

theorem owned (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (prepared : WordHashCommonMetadataMachine.State (layout dataWidth budget)) : OwnedRep (view dataWidth input physical prepared) input := fun _=>rfl

end DynamicLexBFS.WordHashCommonBackendCPUStartupView
