module
public import WordHashCommonInputMemory
public import WordHashCommonBackendCPUInitializedHistory
public import WordHashCommonROMDirectoryInitialize

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInitialView
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

def image (dataWidth : Nat) (physical : WordHashPhysicalControl.State dataWidth) :=
  WordHashCommonROMInstall.install dataWidth budget (WordHashCommonInputMemory.memory (layout dataWidth budget) physical.core.store) 0 WordHashCommonROMInstall.nativeCode

def installed (dataWidth : Nat) (physical : WordHashPhysicalControl.State dataWidth) :=
  WordHashCommonROMDirectoryCells.install dataWidth (image dataWidth physical) WordHashCommonROMDirectoryLayout.start WordHashCommonROMDirectoryIndex.values

def native (dataWidth : Nat) (physical : WordHashPhysicalControl.State dataWidth) : WordHashCommonBackendMachine.State dataWidth :=
  {machine:=
    {core:=
      {memory:=installed dataWidth physical,
       registers:=fun _=>word (width (layout dataWidth budget)) 0},
     base:=word (width (layout dataWidth budget)) (2^dataWidth),
     mask:=word (width (layout dataWidth budget)) (2^dataWidth-1)},
   extra:=fun field=>WordHashCommonRAM.data (layout dataWidth budget)
     (WordHashCommonBackendRepresentation.field ⟨physical.core,word dataWidth 0,word dataWidth 0⟩ field)}

def view (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : State dataWidth :=
  {current:=
    {control:=
      {bank:=
        {bank:=
          {backend:=native dataWidth physical,
           incoming:=fun source=>WordHashCommonRAM.data (layout dataWidth budget) (WordHashCallerIngress.read input source)},
         depth:=word (width (layout dataWidth budget)) 0},
       counters:=fun counter=>WordHashCommonRAM.data (layout dataWidth budget) (WordHashCommonBackendControlState.value physical counter)},
     limit:=WordHashCommonRAM.data (layout dataWidth budget) input.limit},
   owned:=fun source=>WordHashCommonRAM.data (layout dataWidth budget) (WordHashCallerIngress.read input source)}

theorem memory_typed (dataWidth : Nat) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonRAM.Rep (layout dataWidth budget) (installed dataWidth physical)
      (WordHashCommonInputMemory.typed (layout dataWidth budget) physical.core.store) := by
  have first:=WordHashCommonROMInstall.install_rep dataWidth budget _ _
    (WordHashCommonInputMemory.typed_rep (layout dataWidth budget) physical.core.store) 0 WordHashCommonROMInstall.nativeCode
    (by simpa only [Nat.zero_add] using WordHashCommonROMInstall.actual_catalogue_room)
  exact WordHashCommonROMDirectoryCells.install_rep dataWidth WordHashCommonROMDirectoryLayout.start WordHashCommonROMDirectoryIndex.values _ _ first WordHashCommonROMDirectoryIndex.actual_room

theorem core (dataWidth : Nat) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendCore.CoreRep dataWidth (native dataWidth physical) physical.core :=
  ⟨word dataWidth 0,word dataWidth 0,⟨⟨_,memory_typed dataWidth physical,rfl⟩,fun _=>rfl⟩⟩

theorem cache (dataWidth : Nat) (physical : WordHashPhysicalControl.State dataWidth) : Cache dataWidth (native dataWidth physical) := by
  exact ⟨rfl,rfl,WordHashCommonROMDirectoryIndex.actual_loaded dataWidth _,
    WordHashCommonROMDirectoryInitialize.install_image dataWidth WordHashCommonROMDirectoryIndex.values _ WordHashCommonROMDirectoryIndex.actual_room 0 WordHashCommonROMInstall.nativeCode
      (by have h:=WordHashCommonROMInstall.nativeCode_length;omega)
      (WordHashCommonROMInstall.actual_catalogue_loaded dataWidth _)⟩

theorem control (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :
    WordHashCommonBackendControlState.Rep (view dataWidth input physical).current.control physical := ⟨core dataWidth physical,fun _=>rfl⟩

theorem owned (dataWidth : Nat) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) : OwnedRep (view dataWidth input physical) input := fun _=>rfl

end DynamicLexBFS.WordHashCommonBackendCPUInitialView
