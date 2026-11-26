module
public import WordHashCommonBackendRetainedPut
public import WordHashCommonBackendRetainedUnlink

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendRetainedBinding
open WordHashLookupPacket (Word Packet)
open WordHashCommonBackendArgumentStage (frame scratch key)
open WordHashCommonBackendControlState (value)
open WordHashCommonBackendCounterResult (headCounter liveCounter)

theorem ingress_write {width : Nat} (input : WordHashCallerIngress.Input width)
    (location : WordHashCallerIR.Location) (word : Word width) (physical : WordHashPhysicalStack.State width) :
    WordHashPhysicalCaller.ingress input WordHashCallerIngress.program
      (WordHashPhysicalCaller.write location word physical)=
      WordHashPhysicalCaller.ingress input WordHashCallerIngress.program physical := by
  unfold WordHashPhysicalCaller.ingress
  rw [WordHashCommonBackendStagingErasure.store_override,WordHashCommonBackendStagingErasure.store_override]
  rfl

theorem setup_write {width : Nat} (limit : Word width) (current : WordHashFlatControl.Frame width)
    (destination : Bool) (packet : Packet width) (fuel word next : Word width)
    (location : WordHashCallerIR.Location) (assigned : Word width) (physical : WordHashPhysicalStack.State width) :
    WordHashPhysicalBank.setup limit current destination packet fuel word next
      (WordHashPhysicalCaller.write location assigned physical)=
      WordHashPhysicalBank.setup limit current destination packet fuel word next physical := by
  have heap : (WordHashPhysicalCaller.write location assigned physical).store.heap=physical.store.heap := rfl
  simp only [WordHashPhysicalBank.setup,heap,ingress_write]

theorem hashed_write {width : Nat} (limit : Word width) (current : WordHashFlatControl.Frame width)
    (destination : Bool) (packet : Packet width) (fuel word next : Word width) (reg : WordHashScalarLanguage.Reg)
    (location : WordHashCallerIR.Location) (assigned : Word width) (physical : WordHashPhysicalStack.State width) :
    WordHashPhysicalBank.hashed limit current destination packet fuel word next reg
      (WordHashPhysicalCaller.write location assigned physical)=
      WordHashPhysicalBank.hashed limit current destination packet fuel word next reg physical := by
  simp only [WordHashPhysicalBank.hashed,setup_write]

theorem put_write {width : Nat} (base : Nat) (limit : Word width) (current : WordHashFlatControl.Frame width)
    (destination : Bool) (packet : Packet width) (lookupKey word : Word width)
    (location : WordHashCallerIR.Location) (assigned : Word width) (physical : WordHashPhysicalStack.State width) :
    WordHashPhysicalBank.put base limit current destination packet lookupKey word
      (WordHashPhysicalCaller.write location assigned physical)=
      WordHashPhysicalBank.put base limit current destination packet lookupKey word physical := by
  simp only [WordHashPhysicalBank.put,hashed_write]

theorem unlink_write {width : Nat} (base : Nat) (limit : Word width) (current : WordHashFlatControl.Frame width)
    (destination : Bool) (packet : Packet width) (lookupKey : Word width)
    (location : WordHashCallerIR.Location) (assigned : Word width) (physical : WordHashPhysicalStack.State width) :
    WordHashPhysicalBank.unlink base limit current destination packet lookupKey
      (WordHashPhysicalCaller.write location assigned physical)=
      WordHashPhysicalBank.unlink base limit current destination packet lookupKey physical := by
  simp only [WordHashPhysicalBank.unlink,hashed_write]

theorem restored_frame {width : Nat} (limit : Word width) (physical : WordHashPhysicalStack.State width) :
    frame (WordHashPhysicalCaller.write (.argument .live) limit physical)=frame physical := rfl

theorem restored_scratch {width : Nat} (limit : Word width) (physical : WordHashPhysicalStack.State width) :
    scratch (WordHashPhysicalCaller.write (.argument .live) limit physical)=scratch physical := rfl

theorem restored_key {width : Nat} (limit : Word width) (physical : WordHashPhysicalStack.State width) :
    key (WordHashPhysicalCaller.write (.argument .live) limit physical)=key physical := rfl

theorem refresh_store {width : Nat} (current : WordHashFlatControl.Frame width) (destination : Bool)
    (heads lives : Word width) (packet : Packet width) (physical : WordHashPhysicalStack.State width) :
    (WordHashPhysicalBank.refresh current destination heads lives packet physical).store=
      WordHashInteriorPorts.refreshStore current destination ⟨physical.store.heap,heads,lives⟩ packet := by
  unfold WordHashPhysicalBank.refresh
  rw [WordHashPhysicalABI.raw_reference,WordHashPhysicalCaller.raw_reference]
  change WordHashFlatABI.run (WordHashABIBank.refreshCode destination)
    (WordHashFlatCaller.run WordHashInteriorPorts.loadCode
      (WordHashCallerIngress.run (WordHashInteriorPorts.source current ⟨physical.store.heap,heads,lives⟩ packet)
        WordHashCallerIngress.program physical.store))=_
  unfold WordHashInteriorPorts.refreshStore WordHashInteriorPorts.loaded WordHashInteriorPorts.incoming
    WordHashCallerIngress.initializeStore
  rw [WordHashCommonBackendStagingErasure.store_override,WordHashCommonBackendStagingErasure.store_override]
  rfl

theorem refresh_scratch {width : Nat} (current : WordHashFlatControl.Frame width) (destination : Bool)
    (heads lives : Word width) (packet : Packet width) (physical : WordHashPhysicalStack.State width) :
    scratch (WordHashPhysicalBank.refresh current destination heads lives packet physical)=packet := by
  change (WordHashFlatABI.view (WordHashPhysicalBank.refresh current destination heads lives packet physical).store).packet=_
  rw [refresh_store]
  exact WordHashInteriorPorts.packet_preserved current destination ⟨physical.store.heap,heads,lives⟩ packet

theorem refresh_key {width : Nat} (current : WordHashFlatControl.Frame width) (destination : Bool)
    (heads lives : Word width) (physical : WordHashPhysicalStack.State width) :
    key (WordHashPhysicalBank.refresh current destination heads lives (scratch physical) physical)=key physical := by
  have hp:=congrArg WordHashLookupPacket.Packet.value
    (refresh_scratch current destination heads lives (scratch physical) physical)
  exact hp

theorem retained_put_core {width : Nat} (base : Word width) (destination : Bool) (saved word : Word width)
    (physical : WordHashPhysicalControl.State width) :
    (WordHashCommonBackendRetainedPut.reference base destination saved word physical).core=
      WordHashPhysicalControl.put base.val saved (WordHashCommonBackendControlInit.frame physical.core) destination
        (value physical (headCounter destination)) (value physical (liveCounter destination))
        (scratch physical.core) (key physical.core) word physical.core := by
  simp only [WordHashCommonBackendRetainedPut.reference,WordHashCommonBackendRetainedPut.callReference,
    WordHashCommonBackendRetainedRefresh.restored,WordHashCommonBackendControlRefresh.reference,
    WordHashCommonBackendCounterResult.reference_core,WordHashCommonBackendControlLimit.restored_limit,
    restored_frame,restored_scratch,restored_key,refresh_scratch,refresh_key,put_write]
  rfl

theorem retained_unlink_core {width : Nat} (base : Word width) (destination : Bool) (saved : Word width)
    (physical : WordHashPhysicalControl.State width) :
    (WordHashCommonBackendRetainedUnlink.reference base destination saved physical).core=
      WordHashPhysicalErase.unlink base.val saved (WordHashCommonBackendControlInit.frame physical.core) destination
        (value physical (headCounter destination)) (value physical (liveCounter destination))
        (scratch physical.core) (key physical.core) physical.core := by
  simp only [WordHashCommonBackendRetainedUnlink.reference,WordHashCommonBackendRetainedUnlink.callReference,
    WordHashCommonBackendRetainedRefresh.restored,WordHashCommonBackendControlRefresh.reference,
    WordHashCommonBackendCounterResult.reference_core,WordHashCommonBackendControlLimit.restored_limit,
    restored_frame,restored_scratch,restored_key,refresh_scratch,refresh_key,unlink_write]
  rfl

end DynamicLexBFS.WordHashCommonBackendRetainedBinding
