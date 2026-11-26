module

public import LNF.PythonMemoryNew
public import LNF.Reducible.SourceSetResize

public section

/-! Ordinary array/mask/embedded-allocation provenance, with word bounds
derived from the literal PyMem_NEW guard and a type footprint >=8 bytes.
This is not the installed ABI/malloc/alias/refcount realization. Successful
allocation is a primitive return, never a supplied whole mutation outcome. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

structure SourceSetArrayState (V : Type u) where
  entries : List (PythonSetProbeEntry V)
  tableBits : Nat
  embedded : Bool

@[expose] def sourceSetArrayBirth : SourceSetArrayState V := ⟨List.replicate 8 .empty, 3, true⟩

@[expose] def sourceSetArrayWriteState (state : SourceSetArrayState V) (entries : List (PythonSetProbeEntry V)) : SourceSetArrayState V :=
  { state with entries := entries }

@[expose] def sourceSetArrayResizeState (minimum : Nat) (entries : List (PythonSetProbeEntry V)) : SourceSetArrayState V :=
  ⟨entries, sourceSetResizeBits minimum, decide ((pythonSetAllocationSize minimum).1 = 8)⟩

@[expose] def SourceSetArrayAllocationValid (elementBytes : Nat) (state : SourceSetArrayState V) : Prop :=
  state.entries.length = 2 ^ state.tableBits ∧
    (state.embedded = true → state.entries.length = 8) ∧
    (state.embedded = false → PythonMemoryNewGuard elementBytes state.entries.length)

@[expose] def SourceSetArrayValid (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (state : SourceSetArrayState V) : Prop :=
  SourceSetArrayAllocationValid elementBytes state ∧ PythonSetMetadataValid (sourceSetProbeMetadata state.entries) ∧
    SourceSetProbeInvariant state.entries state.tableBits hash hashWord objectValue

omit [DecidableEq V] in
theorem sourceSetArrayAllocationValid_size (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (state : SourceSetArrayState V) (allocation : SourceSetArrayAllocationValid elementBytes state) : state.entries.length < 2 ^ 60 := by
  cases embedded : state.embedded with
  | true => rw [allocation.2.1 embedded]; decide
  | false => exact pythonMemoryNewGuard_count elementBytes state.entries.length pointerBytes (allocation.2.2 embedded)

omit [DecidableEq V] in
theorem sourceSetArrayAllocationValid_bits (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (state : SourceSetArrayState V) (allocation : SourceSetArrayAllocationValid elementBytes state) : state.tableBits ≤ 59 := by
  have size := sourceSetArrayAllocationValid_size elementBytes pointerBytes state allocation
  rw [allocation.1] at size
  by_cases fits : state.tableBits ≤ 59
  · exact fits
  · have lower : 2 ^ 60 ≤ 2 ^ state.tableBits := Nat.pow_le_pow_of_le (by decide) (by omega)
    omega

omit [DecidableEq V] in
theorem sourceSetArrayAllocationValid_write (elementBytes : Nat) (state : SourceSetArrayState V)
    (allocation : SourceSetArrayAllocationValid elementBytes state) (entries : List (PythonSetProbeEntry V))
    (length : entries.length = state.entries.length) : SourceSetArrayAllocationValid elementBytes (sourceSetArrayWriteState state entries) := by
  exact ⟨length.trans allocation.1, fun embedded => length.trans (allocation.2.1 embedded),
    fun embedded => by change PythonMemoryNewGuard elementBytes entries.length; rw [length]; exact allocation.2.2 embedded⟩

omit [DecidableEq V] in
theorem sourceSetArrayAllocationValid_guard (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (state : SourceSetArrayState V) (allocation : SourceSetArrayAllocationValid elementBytes state)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.entries)) :
    SourceSetProbeAddWordGuard state.entries ↔
      ((sourceSetProbeMetadata state.entries).filled + 1) * 5 < (state.entries.length - 1) * 3 := by
  have bits := sourceSetArrayAllocationValid_bits elementBytes pointerBytes state allocation
  have products := sourceSetProbeAddWordGuard_fits state.entries state.tableBits (by omega) allocation.1 metadata
  exact sourceSetProbeAddWordGuard_decode state.entries products.1 products.2

omit [DecidableEq V] in
theorem sourceSetArrayAllocationValid_increment (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (state : SourceSetArrayState V) (allocation : SourceSetArrayAllocationValid elementBytes state)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.entries)) :
    (sourceSetProbeMetadata state.entries).used + 1 < 2 ^ 63 ∧ (sourceSetProbeMetadata state.entries).filled + 1 < 2 ^ 63 := by
  have size := sourceSetArrayAllocationValid_size elementBytes pointerBytes state allocation
  have below := metadata.2.1
  change (sourceSetProbeMetadata state.entries).filled < state.entries.length at below
  have used := metadata.1
  have wider : 2 ^ 60 < 2 ^ 63 := by decide
  constructor <;> omega

omit [DecidableEq V] in
theorem sourceSetArrayAllocationValid_add_minimum (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (state : SourceSetArrayState V) (allocation : SourceSetArrayAllocationValid elementBytes state)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.entries)) :
    pythonSetAddMinimum ((sourceSetProbeMetadata state.entries).used + 1) < 2 ^ 63 := by
  have size := sourceSetArrayAllocationValid_size elementBytes pointerBytes state allocation
  have filled := metadata.2.1
  change (sourceSetProbeMetadata state.entries).filled < state.entries.length at filled
  have used := metadata.1
  have product := (pythonSetAddMinimum_bounds ((sourceSetProbeMetadata state.entries).used + 1)).2
  have word : 2 ^ 60 * 4 < 2 ^ 63 := by decide
  omega

omit [DecidableEq V] in
theorem sourceSetArrayAllocationValid_resize (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (malloc : Nat → Option Nat) (hashWord : Int → Nat) (state : SourceSetArrayState V)
    (allocation : SourceSetArrayAllocationValid elementBytes state) (minimum : Nat)
    {entries : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetResizeRun minimum state.embedded hashWord state.entries entries scans slots rounds)
    (returned : (pythonSetAllocationSize minimum).1 = 8 ∨
      ∃ address, pythonMemoryNew64 malloc elementBytes (pythonSetAllocationSize minimum).1 = some address) :
    SourceSetArrayAllocationValid elementBytes (sourceSetArrayResizeState minimum entries) := by
  have length := sourceSetResizeRun_capacity minimum state.embedded hashWord run allocation.2.1
  refine ⟨length.trans (pythonSetAllocationSize_power minimum), ?_, ?_⟩
  · intro embedded
    have small : (pythonSetAllocationSize minimum).1 = 8 := by
      simpa only [sourceSetArrayResizeState, decide_eq_true_eq] using embedded
    exact length.trans small
  · intro embedded
    have large : (pythonSetAllocationSize minimum).1 ≠ 8 := by
      simpa only [sourceSetArrayResizeState, decide_eq_false_iff_not] using embedded
    change PythonMemoryNewGuard elementBytes entries.length
    rw [length]
    rcases returned with small | ⟨address, allocated⟩
    · exact False.elim (large small)
    · exact (pythonMemoryNew64_success malloc elementBytes _ address (by omega) allocated).1

omit [DecidableEq V] in
theorem sourceSetArrayValid_birth (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) :
    SourceSetArrayValid elementBytes hash hashWord objectValue (sourceSetArrayBirth (V := V)) := by
  refine ⟨⟨by change 8 = 2 ^ 3; decide, fun _ => rfl, ?_⟩, ?_, sourceSetProbeInvariant_blank 8 3 hash hashWord objectValue⟩
  · intro impossible
    cases impossible
  · change PythonSetMetadataValid (sourceSetProbeMetadata (List.replicate 8 (.empty : PythonSetProbeEntry V)))
    rw [sourceSetProbeMetadata_blank]
    exact ⟨by decide, by decide, by decide⟩

end LNF.Reducible
