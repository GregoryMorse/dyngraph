module
public import WordHashCommonBackendRepresentation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendWrites
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonLayout (width past)
open WordHashCommonBackendMachine (State Field put)
open WordHashCommonBackendRepresentation (Rep Cache field StoreRep)
open WordHashCommonRAM (data)

def referencePut {dataWidth : Nat} (reference : WordHashStackPrimitive.Machine dataWidth) (destination : Field)
    (value : Word dataWidth) : WordHashStackPrimitive.Machine dataWidth :=
  match destination with
  | .sp => {reference with core:={reference.core with sp:=value}}
  | .saved destination => {reference with core:={reference.core with saved:=WordHashInteriorUnlinkCost.savedPut reference.core.saved destination value}}
  | .cursor => {reference with core:={reference.core with cursor:=value}}
  | .address => {reference with address:=value}
  | .value => {reference with value:=value}

theorem field_put {dataWidth : Nat} (reference : WordHashStackPrimitive.Machine dataWidth) (destination target : Field)
    (value : Word dataWidth) : field (referencePut reference destination value) target=
      if target=destination then value else field reference target := by
  cases destination <;> cases target <;> simp [referencePut,field]
  all_goals first | rfl | (rename_i left right;cases left <;> cases right <;> rfl)

theorem put_rep {dataWidth : Nat} (state : State dataWidth) (reference : WordHashStackPrimitive.Machine dataWidth)
    (h : Rep dataWidth state reference) (destination : Field) (value : Word dataWidth) :
    Rep dataWidth (put state destination (data (layout dataWidth budget) value)) (referencePut reference destination value) := by
  constructor
  · cases destination <;> exact h.memory
  · intro target
    by_cases same : target=destination
    · subst target
      have hr : field (referencePut reference destination value) destination=value := by
        simpa only [ite_true] using field_put reference destination destination value
      exact (WordHashCommonBackendMachine.put_same state destination _).trans
        (congrArg (data (layout dataWidth budget)) hr).symm
    · have hr : field (referencePut reference destination value) target=field reference target := by
        simpa only [ite_eq_right same] using field_put reference destination target value
      exact (WordHashCommonBackendMachine.put_other state destination target _ same).trans
        ((h.fields target).trans (congrArg (data (layout dataWidth budget)) hr).symm)

theorem transport_rep {dataWidth : Nat} {before after : State dataWidth} {reference : WordHashStackPrimitive.Machine dataWidth}
    (h : Rep dataWidth before reference) (memory : after.machine.core.memory=before.machine.core.memory)
    (extra : after.extra=before.extra) : Rep dataWidth after reference := by
  constructor
  · rw [memory];exact h.memory
  · intro destination;rw [extra];exact h.fields destination

theorem private_result {dataWidth : Nat} (before after : State dataWidth) (reference : WordHashStackPrimitive.Machine dataWidth)
    (h : Rep dataWidth before reference) (destination : Field) (value : Word dataWidth)
    (memory : after.machine.core.memory=before.machine.core.memory)
    (extra : after.extra=(put before destination (data (layout dataWidth budget) value)).extra) :
    Rep dataWidth after (referencePut reference destination value) :=
  transport_rep (put_rep before reference h destination value) memory extra

theorem heap_result {dataWidth : Nat} (before after : State dataWidth) (reference : WordHashStackPrimitive.Machine dataWidth)
    (h : Rep dataWidth before reference) (address value : Word dataWidth)
    (memory : after.machine.core.memory=WordHashCommonRAM.write before.machine.core.memory
      (data (layout dataWidth budget) address) (data (layout dataWidth budget) value))
    (extra : after.extra=before.extra) :
    Rep dataWidth after {reference with core:={reference.core with store:={reference.core.store with
      heap:=WordHashPhysicalStack.write reference.core.store.heap address value}}} := by
  constructor
  · rw [memory]
    exact WordHashCommonBackendRepresentation.store_write_heap h.memory address value
  · intro destination;rw [extra];exact h.fields destination

theorem register_result {dataWidth : Nat} (before after : State dataWidth) (reference : WordHashStackPrimitive.Machine dataWidth)
    (h : Rep dataWidth before reference) (location : WordHashCallerIR.Location) (value : Word dataWidth)
    (memory : after.machine.core.memory=WordHashCommonRAM.write before.machine.core.memory
      (WordHashCommonLayout.registerAddress (layout dataWidth budget) location) (data (layout dataWidth budget) value))
    (extra : after.extra=before.extra) :
    Rep dataWidth after {reference with core:={reference.core with store:=WordHashFlatCaller.write reference.core.store location value}} := by
  constructor
  · rw [memory]
    exact WordHashCommonBackendRepresentation.store_write_register h.memory location value
  · intro destination;rw [extra];exact h.fields destination

theorem image_transport (dataWidth : Nat) (before after : WordHashCommonRAM.Memory (layout dataWidth budget))
    (same : ∀ address : Word (width (layout dataWidth budget)),past (layout dataWidth budget)≤address.val → after address=before address)
    (pc : Nat) (ops : List WordHashCommonLoaderPlan.Op) (room : pc+ops.length≤WordHashCommonPlanCatalogue.capacity)
    (loaded : WordHashCommonROMInstall.ImageLoaded dataWidth budget before pc ops) :
    WordHashCommonROMInstall.ImageLoaded dataWidth budget after pc ops := by
  induction ops generalizing pc with
  | nil => trivial
  | cons op rest ih =>
    simp only [List.length_cons] at room
    constructor
    · intro index hi
      rw [same _ (WordHashCommonROMReadOnly.code_extra dataWidth pc index (by omega) hi)]
      exact loaded.1 index hi
    · exact ih (pc+1) (by omega) loaded.2

theorem cache_transport {dataWidth : Nat} (before after : State dataWidth) (h : Cache dataWidth before)
    (base : after.machine.base=before.machine.base) (mask : after.machine.mask=before.machine.mask)
    (same : ∀ address : Word (width (layout dataWidth budget)),past (layout dataWidth budget)≤address.val →
      after.machine.core.memory address=before.machine.core.memory address) : Cache dataWidth after := by
  refine ⟨base.trans h.1,mask.trans h.2.1,?_,?_⟩
  · exact WordHashCommonROMDirectoryLifetime.loaded_transport dataWidth before.machine.core.memory after.machine.core.memory
      (fun slot hs=>same _ (WordHashCommonROMDirectoryIndex.slot_extra dataWidth slot hs)) h.2.2.1
  · exact image_transport dataWidth before.machine.core.memory after.machine.core.memory same 0 _
      (by rw [Nat.zero_add];have hn:=WordHashCommonROMInstall.nativeCode_length;omega) h.2.2.2

theorem cache_memory {dataWidth : Nat} (before after : State dataWidth) (h : Cache dataWidth before)
    (base : after.machine.base=before.machine.base) (mask : after.machine.mask=before.machine.mask)
    (same : after.machine.core.memory=before.machine.core.memory) : Cache dataWidth after :=
  cache_transport before after h base mask (by intro address _;rw [same])

theorem cache_write {dataWidth : Nat} (before after : State dataWidth) (h : Cache dataWidth before)
    (base : after.machine.base=before.machine.base) (mask : after.machine.mask=before.machine.mask)
    (target value : Word (width (layout dataWidth budget))) (inside : target.val<past (layout dataWidth budget))
    (same : after.machine.core.memory=WordHashCommonRAM.write before.machine.core.memory target value) : Cache dataWidth after := by
  apply cache_transport before after h base mask
  intro address extra
  rw [same]
  apply WordHashCommonRAM.write_other (layout:=layout dataWidth budget)
  intro equal
  have he:=congrArg (fun value : Word (width (layout dataWidth budget))=>value.val) equal
  omega

end DynamicLexBFS.WordHashCommonBackendWrites
