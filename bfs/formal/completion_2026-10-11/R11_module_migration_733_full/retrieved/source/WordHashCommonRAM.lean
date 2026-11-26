module
public import WordHashCommonLayout

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonRAM
open WordHashLookupPacket (Word word word_value)
open WordHashCommonLayout (Layout width codeAddress registerAddress scratchAddress controlAddress Within Region)

abbrev Memory (layout : Layout) := Word (width layout) → Word (width layout)
abbrev Typed (layout : Layout) := WordHashWideMachine.Machine layout.dataWidth layout.slots layout.addressWidth

def data (layout : Layout) (value : Word layout.dataWidth) : Word (width layout) :=
  WordHashCommonWord.embed (WordHashCommonLayout.data_width layout) value
def control (layout : Layout) (value : Word layout.addressWidth) : Word (width layout) :=
  WordHashCommonWord.embed (WordHashCommonLayout.control_width layout) value
def scratch (layout : Layout) (index : Nat) : Word (width layout) :=
  scratchAddress layout (WordHashExpressionRegisters.slot layout.slots index)

def write {layout : Layout} (memory : Memory layout) (address value : Word (width layout)) : Memory layout :=
  fun target=>if target=address then value else memory target

theorem write_same {layout : Layout} (memory : Memory layout) (address value : Word (width layout)) :
    write memory address value address=value := by simp only [write,ite_true]

theorem write_other {layout : Layout} (memory : Memory layout) (address value target : Word (width layout))
    (different : target≠address) : write memory address value target=memory target := by simp only [write,different,ite_false]

theorem data_within (layout : Layout) (value : Word layout.dataWidth) : Within layout .heap (data layout value) := by
  dsimp only [Within,WordHashCommonLayout.interval,WordHashCommonLayout.heapEnd,data,WordHashCommonWord.embed]
  exact ⟨Nat.zero_le _,value.isLt⟩

theorem region_ne (layout : Layout) {left right : Region} (different : left≠right)
    (a b : Word (width layout)) (ha : Within layout left a) (hb : Within layout right b) : a≠b := by
  intro same
  subst b
  exact WordHashCommonLayout.separated layout left right different a ha hb

theorem data_injective (layout : Layout) {left right : Word layout.dataWidth} (same : data layout left=data layout right) : left=right :=
  WordHashCommonWord.embed_injective _ same

theorem scratch_injective (layout : Layout) {left right : Fin (layout.slots+1)}
    (same : scratchAddress layout left=scratchAddress layout right) : left=right := by
  have h:=congrArg (fun value : Word (width layout)=>value.val) same
  rw [WordHashCommonLayout.scratch_value,WordHashCommonLayout.scratch_value] at h
  exact Fin.ext (by omega)

-- This relates actual common-word cells to the typed state. It supplies no
-- semantic step or desired cost as a structure field.
structure Rep (layout : Layout) (memory : Memory layout) (state : Typed layout) : Prop where
  heap : ∀ address,memory (data layout address)=data layout (state.core.store.heap address)
  registers : ∀ location,memory (registerAddress layout location)=data layout (state.core.store.registers location)
  scratch : ∀ index,memory (scratchAddress layout index)=data layout (state.core.scratch index)
  pc : memory (controlAddress layout 0)=control layout state.pc

theorem read_scratch {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state) (index : Nat) :
    memory (scratch layout index)=data layout (WordHashExpressionRegisters.read state.core.scratch index) := h.scratch _

theorem write_pc {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (next : Word layout.addressWidth) :
    Rep layout (write memory (controlAddress layout 0) (control layout next)) {state with pc:=next} := by
  constructor
  · intro address
    rw [write_other _ _ _ _ (region_ne layout (by decide) _ _ (data_within _ _)
      (WordHashCommonLayout.control_within _ _ (by decide)))]
    exact h.heap _
  · intro location
    rw [write_other _ _ _ _ (region_ne layout (by decide) _ _ (WordHashCommonLayout.register_within _ _)
      (WordHashCommonLayout.control_within _ _ (by decide)))]
    exact h.registers _
  · intro index
    rw [write_other _ _ _ _ (region_ne layout (by decide) _ _ (WordHashCommonLayout.scratch_within _ _)
      (WordHashCommonLayout.control_within _ _ (by decide)))]
    exact h.scratch _
  · exact write_same _ _ _

theorem write_register {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (location : WordHashCallerIR.Location) (value : Word layout.dataWidth) :
    Rep layout (write memory (registerAddress layout location) (data layout value))
      {state with core:={state.core with store:=WordHashFlatCaller.write state.core.store location value}} := by
  constructor
  · intro address
    rw [write_other _ _ _ _ (region_ne layout (by decide) _ _ (data_within _ _) (WordHashCommonLayout.register_within _ _))]
    exact h.heap _
  · intro target
    by_cases same : target=location
    · subst target
      simp only [write_same,WordHashFlatCaller.write,WordHashCallerLayout.write,ite_true]
    · have hn : registerAddress layout target≠registerAddress layout location := by
        intro he;exact same (WordHashCommonLayout.register_address_injective layout he)
      rw [write_other _ _ _ _ hn]
      simp only [WordHashFlatCaller.write,WordHashCallerLayout.write,same,ite_false]
      exact h.registers _
  · intro index
    rw [write_other _ _ _ _ (region_ne layout (by decide) _ _ (WordHashCommonLayout.scratch_within _ _)
      (WordHashCommonLayout.register_within _ _))]
    exact h.scratch _
  · rw [write_other _ _ _ _ (region_ne layout (by decide) _ _ (WordHashCommonLayout.control_within _ _ (by decide))
      (WordHashCommonLayout.register_within _ _))]
    exact h.pc

theorem write_scratch {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (index : Nat) (value : Word layout.dataWidth) :
    Rep layout (write memory (scratch layout index) (data layout value))
      {state with core:={state.core with scratch:=WordHashExpressionRegisters.write state.core.scratch index value}} := by
  unfold scratch
  constructor
  · intro address
    rw [write_other _ _ _ _ (region_ne layout (by decide) _ _ (data_within _ _) (WordHashCommonLayout.scratch_within _ _))]
    exact h.heap _
  · intro location
    rw [write_other _ _ _ _ (region_ne layout (by decide) _ _ (WordHashCommonLayout.register_within _ _)
      (WordHashCommonLayout.scratch_within _ _))]
    exact h.registers _
  · intro target
    by_cases same : target=WordHashExpressionRegisters.slot layout.slots index
    · subst target
      simp only [write_same,WordHashExpressionRegisters.write,ite_true]
    · have hn : scratchAddress layout target≠scratchAddress layout (WordHashExpressionRegisters.slot layout.slots index) := by intro he;exact same (scratch_injective layout he)
      rw [write_other _ _ _ _ hn]
      simp only [WordHashExpressionRegisters.write,same,ite_false]
      exact h.scratch _
  · rw [write_other _ _ _ _ (region_ne layout (by decide) _ _ (WordHashCommonLayout.control_within _ _ (by decide))
      (WordHashCommonLayout.scratch_within _ _))]
    exact h.pc

theorem write_heap {layout : Layout} {memory : Memory layout} {state : Typed layout} (h : Rep layout memory state)
    (address value : Word layout.dataWidth) :
    Rep layout (write memory (data layout address) (data layout value))
      {state with core:={state.core with store:={state.core.store with heap:=WordHashHeapSlices.write state.core.store.heap address value}}} := by
  constructor
  · intro target
    by_cases same : target=address
    · subst target
      simp only [write_same,WordHashHeapSlices.write,ite_true]
    · have hn : data layout target≠data layout address := by intro he;exact same (data_injective layout he)
      rw [write_other _ _ _ _ hn]
      simp only [WordHashHeapSlices.write,same,ite_false]
      exact h.heap _
  · intro location
    rw [write_other _ _ _ _ (region_ne layout (by decide) _ _ (WordHashCommonLayout.register_within _ _) (data_within _ _))]
    exact h.registers _
  · intro index
    rw [write_other _ _ _ _ (region_ne layout (by decide) _ _ (WordHashCommonLayout.scratch_within _ _) (data_within _ _))]
    exact h.scratch _
  · rw [write_other _ _ _ _ (region_ne layout (by decide) _ _ (WordHashCommonLayout.control_within _ _ (by decide)) (data_within _ _))]
    exact h.pc

end DynamicLexBFS.WordHashCommonRAM
