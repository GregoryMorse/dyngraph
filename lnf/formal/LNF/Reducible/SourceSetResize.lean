module

public import LNF.Reducible.SourceSetRehash

public section

/-! The source resize coordinator, at the computed doubling-loop size:
the eight-slot embedded/no-dummy branch returns unchanged; every other
successful rebuild clears a fresh array and re-inserts every active old
slot. Space, final metadata and probe costs are derived internally. This
array/control model does not certify actual malloc, small-copy pointer
aliasing, refcount/GC/ENOMEM, signed-byte arithmetic or installed binaries. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def sourceSetResizeBits (minimum : Nat) : Nat := 3 + (pythonSetAllocationSize minimum).2

@[expose] def sourceSetResizeBlank (minimum : Nat) : List (PythonSetProbeEntry V) :=
  List.replicate (pythonSetAllocationSize minimum).1 .empty

theorem sourceSetResizeBits_signed (minimum : Nat) (signed : minimum < 2 ^ 63) : sourceSetResizeBits minimum ≤ 63 := by
  have bound := (pythonSetSizeLoop_bounds minimum 8 (by decide)).2.2
  have small : (pythonSetAllocationSize minimum).1 < 2 ^ 64 := by
    change (pythonSetSizeLoop minimum 8 (by decide)).1 < 2 ^ 64
    have cap : max 8 (2 * minimum) < 2 ^ 64 := Nat.max_lt.mpr ⟨by decide, by omega⟩
    exact Nat.lt_of_le_of_lt bound cap
  have power := pythonSetAllocationSize_power minimum
  by_cases inside : sourceSetResizeBits minimum ≤ 63
  · exact inside
  · have lower : 2 ^ 64 ≤ 2 ^ sourceSetResizeBits minimum := Nat.pow_le_pow_of_le (by decide) (by omega)
    change 2 ^ 64 ≤ 2 ^ (3 + (pythonSetAllocationSize minimum).2) at lower
    rw [← power] at lower
    omega

inductive SourceSetResizeRun (minimum : Nat) (embedded : Bool) (hashWord : Int → Nat)
    (entries : List (PythonSetProbeEntry V)) : List (PythonSetProbeEntry V) → Nat → Nat → Nat → Prop where
  | unchanged : (pythonSetAllocationSize minimum).1 = 8 → embedded = true →
      (sourceSetProbeMetadata entries).filled = (sourceSetProbeMetadata entries).used →
      SourceSetResizeRun minimum embedded hashWord entries entries 0 0 0
  | rebuild {result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat} :
      ¬ ((pythonSetAllocationSize minimum).1 = 8 ∧ embedded = true ∧
        (sourceSetProbeMetadata entries).filled = (sourceSetProbeMetadata entries).used) →
      SourceSetRehashRun (sourceSetResizeBits minimum) hashWord entries (sourceSetResizeBlank minimum) result scans slots rounds →
      SourceSetResizeRun minimum embedded hashWord entries result scans slots rounds

theorem sourceSetResizeRun_exists (minimum : Nat) (signed : minimum < 2 ^ 63) (embedded : Bool)
    (hashWord : Int → Nat) (word : ∀ cached, hashWord cached < 2 ^ 64) (entries : List (PythonSetProbeEntry V))
    (request : (sourceSetProbeMetadata entries).used ≤ minimum) :
    ∃ result scans slots rounds, SourceSetResizeRun minimum embedded hashWord entries result scans slots rounds := by
  by_cases unchanged : (pythonSetAllocationSize minimum).1 = 8 ∧ embedded = true ∧
      (sourceSetProbeMetadata entries).filled = (sourceSetProbeMetadata entries).used
  · exact ⟨entries, 0, 0, 0, .unchanged unchanged.1 unchanged.2.1 unchanged.2.2⟩
  · have fits := sourceSetResizeBits_signed minimum signed
    have capacity : (sourceSetResizeBlank minimum (V := V)).length = 2 ^ sourceSetResizeBits minimum := by
      simp only [sourceSetResizeBlank, List.length_replicate]
      exact pythonSetAllocationSize_power minimum
    have space : (sourceSetProbeKeys (sourceSetResizeBlank minimum (V := V))).length + (sourceSetProbeKeys entries).length <
        (sourceSetResizeBlank minimum (V := V)).length := by
      simp only [sourceSetResizeBlank, sourceSetProbeKeys_blank, List.length_nil, Nat.zero_add, List.length_replicate]
      exact Nat.lt_of_le_of_lt request (pythonSetAllocationSize_bounds minimum).1
    obtain ⟨result, scans, slots, rounds, rehash⟩ := sourceSetRehashRun_exists (sourceSetResizeBits minimum) (by omega) hashWord word
      entries (sourceSetResizeBlank minimum) capacity (sourceSetProbeNoDummies_blank _) space
    exact ⟨result, scans, slots, rounds, .rebuild unchanged rehash⟩

omit [DecidableEq V] in
theorem sourceSetResizeRun_keys (minimum : Nat) (embedded : Bool) (hashWord : Int → Nat)
    {entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetResizeRun minimum embedded hashWord entries result scans slots rounds) :
    (sourceSetProbeKeys result).Perm (sourceSetProbeKeys entries) := by
  cases run with
  | unchanged => exact List.Perm.refl _
  | rebuild guard rehash =>
    have keys := sourceSetRehashRun_keys _ _ rehash (by simp only [sourceSetResizeBlank, List.length_replicate]; exact pythonSetAllocationSize_power minimum)
    simpa only [sourceSetResizeBlank, sourceSetProbeKeys_blank, List.nil_append] using keys

omit [DecidableEq V] in
theorem sourceSetResizeRun_capacity (minimum : Nat) (embedded : Bool) (hashWord : Int → Nat)
    {entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetResizeRun minimum embedded hashWord entries result scans slots rounds)
    (layout : embedded = true → entries.length = 8) : result.length = (pythonSetAllocationSize minimum).1 := by
  cases run with
  | unchanged size small counts => exact (layout small).trans size.symm
  | rebuild guard rehash =>
    simpa only [sourceSetResizeBlank, List.length_replicate] using sourceSetRehashRun_length _ _ rehash

omit [DecidableEq V] in
theorem sourceSetResizeRun_no_dummies (minimum : Nat) (embedded : Bool) (hashWord : Int → Nat)
    {entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetResizeRun minimum embedded hashWord entries result scans slots rounds) : SourceSetProbeNoDummies result := by
  cases run with
  | unchanged size small counts => exact (sourceSetProbeNoDummies_counts entries).mpr counts
  | rebuild guard rehash => exact sourceSetRehashRun_no_dummies _ _ rehash (sourceSetProbeNoDummies_blank _)

omit [DecidableEq V] in
theorem sourceSetResizeRun_metadata (minimum : Nat) (embedded : Bool) (hashWord : Int → Nat)
    {entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetResizeRun minimum embedded hashWord entries result scans slots rounds)
    (layout : embedded = true → entries.length = 8) :
    sourceSetProbeMetadata result = ⟨(pythonSetAllocationSize minimum).1, (sourceSetProbeMetadata entries).used, (sourceSetProbeMetadata entries).used⟩ := by
  have capacity := sourceSetResizeRun_capacity minimum embedded hashWord run layout
  have used := (sourceSetResizeRun_keys minimum embedded hashWord run).length_eq
  have filled := (sourceSetProbeNoDummies_counts result).mp (sourceSetResizeRun_no_dummies minimum embedded hashWord run)
  change pythonSetFilledSlots (result.map sourceSetProbeSlot) = (sourceSetProbeKeys result).length at filled
  simp only [sourceSetProbeMetadata, capacity, filled, used]

theorem sourceSetResizeRun_invariant (minimum : Nat) (embedded : Bool) (hashWord : Int → Nat)
    {entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetResizeRun minimum embedded hashWord entries result scans slots rounds)
    (oldBits : Nat) (capacity : entries.length = 2 ^ oldBits) (layout : embedded = true → entries.length = 8)
    (hash : V → Int) (objectValue : Nat → V) (invariant : SourceSetProbeInvariant entries oldBits hash hashWord objectValue) :
    SourceSetProbeInvariant result (sourceSetResizeBits minimum) hash hashWord objectValue := by
  cases run with
  | unchanged size small counts =>
    have newCapacity := (layout small).trans size.symm
    have powers := capacity.symm.trans (newCapacity.trans (pythonSetAllocationSize_power minimum))
    have bits : oldBits = sourceSetResizeBits minimum := (Nat.pow_right_inj (by decide : 1 < 2)).mp powers
    simpa only [bits] using invariant
  | rebuild guard rehash =>
    apply sourceSetRehashRun_invariant _ _ rehash hash objectValue
    · simp only [sourceSetResizeBlank, List.length_replicate]
      exact pythonSetAllocationSize_power minimum
    · exact sourceSetProbeInvariant_blank _ _ hash hashWord objectValue
    · exact invariant.1
    · simpa only [sourceSetResizeBlank, sourceSetProbeKeys_blank, List.nil_append] using invariant.2.2

theorem sourceSetResizeRun_cost (minimum : Nat) (signed : minimum < 2 ^ 63) (embedded : Bool)
    (hashWord : Int → Nat) (word : ∀ cached, hashWord cached < 2 ^ 64)
    {entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetResizeRun minimum embedded hashWord entries result scans slots rounds)
    (request : (sourceSetProbeMetadata entries).used ≤ minimum) :
    scans ≤ entries.length ∧ rounds ≤ (sourceSetProbeMetadata entries).used * (13 + (pythonSetAllocationSize minimum).1) ∧
      slots ≤ (sourceSetProbeMetadata entries).used * (10 * (13 + (pythonSetAllocationSize minimum).1)) := by
  cases run with
  | unchanged => exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | rebuild guard rehash =>
    have fits := sourceSetResizeBits_signed minimum signed
    have capacity : (sourceSetResizeBlank minimum (V := V)).length = 2 ^ sourceSetResizeBits minimum := by
      simp only [sourceSetResizeBlank, List.length_replicate]
      exact pythonSetAllocationSize_power minimum
    have space : (sourceSetProbeKeys (sourceSetResizeBlank minimum (V := V))).length + (sourceSetProbeKeys entries).length <
        (sourceSetResizeBlank minimum (V := V)).length := by
      simp only [sourceSetResizeBlank, sourceSetProbeKeys_blank, List.length_nil, Nat.zero_add, List.length_replicate]
      exact Nat.lt_of_le_of_lt request (pythonSetAllocationSize_bounds minimum).1
    have cost := sourceSetRehashRun_cost _ (by omega) hashWord word rehash capacity (sourceSetProbeNoDummies_blank _) space
    exact ⟨Nat.le_of_eq (sourceSetRehashRun_scans _ _ rehash), by simpa only [sourceSetResizeBlank, List.length_replicate, sourceSetProbeMetadata] using cost⟩

omit [DecidableEq V] in
theorem sourceSetResizeRun_metadata_valid (minimum : Nat) (embedded : Bool) (hashWord : Int → Nat)
    {entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (run : SourceSetResizeRun minimum embedded hashWord entries result scans slots rounds)
    (layout : embedded = true → entries.length = 8) (request : (sourceSetProbeMetadata entries).used ≤ minimum) :
    PythonSetMetadataValid (sourceSetProbeMetadata result) := by
  rw [sourceSetResizeRun_metadata minimum embedded hashWord run layout]
  have allocation := pythonSetAllocationSize_bounds minimum
  exact ⟨Nat.le_refl _, Nat.lt_of_le_of_lt request allocation.1, allocation.2.1⟩

theorem sourceSetResizeRun_add_cost (embedded : Bool) (hashWord : Int → Nat)
    (word : ∀ cached, hashWord cached < 2 ^ 64)
    {entries result : List (PythonSetProbeEntry V)} {scans slots rounds : Nat}
    (signed : pythonSetAddMinimum (sourceSetProbeMetadata entries).used < 2 ^ 63)
    (run : SourceSetResizeRun (pythonSetAddMinimum (sourceSetProbeMetadata entries).used) embedded hashWord entries result scans slots rounds) :
    scans ≤ entries.length ∧ rounds ≤ (sourceSetProbeMetadata entries).used * (21 + 8 * (sourceSetProbeMetadata entries).used) ∧
      slots ≤ (sourceSetProbeMetadata entries).used * (210 + 80 * (sourceSetProbeMetadata entries).used) := by
  have costs := sourceSetResizeRun_cost _ signed embedded hashWord word run (pythonSetAddMinimum_bounds _).1
  have size := pythonSetAddAllocation_bound (sourceSetProbeMetadata entries).used
  exact ⟨costs.1, Nat.le_trans costs.2.1 (Nat.mul_le_mul_left _ (by omega)),
    Nat.le_trans costs.2.2 (Nat.mul_le_mul_left _ (by omega))⟩

end LNF.Reducible
