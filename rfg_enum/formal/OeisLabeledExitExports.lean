module
public import OeisLabeledExitFamilies
public import OeisLabeledExitEvaluation

@[expose] public section

/-! Exact offset-one A397655/A397967 exports. Node 1 is Fin zero;
node n is Fin(n-1). The zero scalar is the reviewed wrapper's bootstrap,
not a rooted object on the empty carrier. All tables share one base cache. -/
namespace ReducibleFlow.Formal

noncomputable def A397655EntryNumber : Nat → Nat
  | 0 => 1
  | n + 1 => finiteCardinality ⟨oeisExitCfgListing (finListing (n + 1))
      ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩⟩

noncomputable def A397967EntryNumber : Nat → Nat
  | 0 => 1
  | n + 1 => finiteCardinality ⟨oeisSourceSinkCfgListing (finListing (n + 1))
      ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩⟩

theorem a397655_literal_count (n : Nat) : A397655EntryNumber (n + 1) = RootedExitNumber (n + 1) := by
  change finiteCardinality ⟨oeisExitCfgListing (finListing (n + 1))
    ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩⟩ = _
  rw [oeis_exit_cfg_original_count (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩]
  cases n with
  | zero => rfl
  | succ n => exact oeis_rooted_exit_last_label_count n

theorem a397967_literal_count (n : Nat) : A397967EntryNumber (n + 1) = SourceSinkNumber (n + 1) := by
  change finiteCardinality ⟨oeisSourceSinkCfgListing (finListing (n + 1))
    ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩⟩ = _
  rw [oeis_source_sink_cfg_original_count (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩]
  cases n with
  | zero => rfl
  | succ n => exact oeis_source_sink_last_label_count n

def A397655Native (n : Nat) : Nat := (oeisLabeledExitR2 n n).toNat
def A397967Native (n : Nat) : Nat := (oeisLabeledExitS2 n n).toNat

theorem a397655_native_export (n : Nat) : A397655Native n = A397655EntryNumber n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [A397655Native, oeis_labeled_exit_r2_count (n + 1) (n + 1) (by omega) (Nat.le_refl _),
      Int.toNat_natCast, a397655_literal_count]

theorem a397967_native_export (n : Nat) : A397967Native n = A397967EntryNumber n := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [A397967Native, oeis_labeled_exit_s2_count (n + 1) (n + 1) (by omega) (Nat.le_refl _),
      Int.toNat_natCast, a397967_literal_count]

def A397655ReferenceNative (n : Nat) : Nat :=
  (oeisLabeledExitR2 (oeisLabeledReferenceCapacity n) n).toNat

def A397967ReferenceNative (n : Nat) : Nat :=
  (oeisLabeledExitS2 (oeisLabeledReferenceCapacity n) n).toNat

theorem a397655_reference_capacity_export (n : Nat) : A397655ReferenceNative n = A397655Native n := by
  rw [a397655_native_export]
  cases n with
  | zero => rfl
  | succ n =>
    rw [A397655ReferenceNative, oeis_labeled_exit_r2_count _ (n + 1) (by omega)
      (oeis_labeled_reference_capacity_bound _), Int.toNat_natCast, a397655_literal_count]

theorem a397967_reference_capacity_export (n : Nat) : A397967ReferenceNative n = A397967Native n := by
  rw [a397967_native_export]
  cases n with
  | zero => rfl
  | succ n =>
    rw [A397967ReferenceNative, oeis_labeled_exit_s2_count _ (n + 1) (by omega)
      (oeis_labeled_reference_capacity_bound _), Int.toNat_natCast, a397967_literal_count]

def A397655NativeTable (bound : Nat) : List Nat :=
  List.ofFn (fun i : Fin bound => (oeisLabeledExitR2 bound (i.val + 1)).toNat)

def A397967NativeTable (bound : Nat) : List Nat :=
  List.ofFn (fun i : Fin bound => (oeisLabeledExitS2 bound (i.val + 1)).toNat)

theorem a397655_native_table_length (bound : Nat) : (A397655NativeTable bound).length = bound := List.length_ofFn
theorem a397967_native_table_length (bound : Nat) : (A397967NativeTable bound).length = bound := List.length_ofFn

theorem a397655_native_table_getter (bound i : Nat) (column : i < bound) :
    (A397655NativeTable bound).getD i 0 = A397655EntryNumber (i + 1) := by
  rw [← List.getElem_eq_getD (h := by rw [a397655_native_table_length]; exact column)]
  simp only [A397655NativeTable, List.getElem_ofFn]
  rw [oeis_labeled_exit_r2_count bound (i + 1) (by omega) (by omega), Int.toNat_natCast,
    a397655_literal_count]

theorem a397967_native_table_getter (bound i : Nat) (column : i < bound) :
    (A397967NativeTable bound).getD i 0 = A397967EntryNumber (i + 1) := by
  rw [← List.getElem_eq_getD (h := by rw [a397967_native_table_length]; exact column)]
  simp only [A397967NativeTable, List.getElem_ofFn]
  rw [oeis_labeled_exit_s2_count bound (i + 1) (by omega) (by omega), Int.toNat_natCast,
    a397967_literal_count]

theorem a397655_reference_query (n : Nat) (positive : 0 < n) :
    (A397655NativeTable (oeisLabeledReferenceCapacity n)).getD (n - 1) 0 = A397655ReferenceNative n := by
  rw [a397655_native_table_getter _ (n - 1) (by have := oeis_labeled_reference_capacity_bound n; omega),
    a397655_reference_capacity_export, a397655_native_export, show n - 1 + 1 = n by omega]

theorem a397967_reference_query (n : Nat) (positive : 0 < n) :
    (A397967NativeTable (oeisLabeledReferenceCapacity n)).getD (n - 1) 0 = A397967ReferenceNative n := by
  rw [a397967_native_table_getter _ (n - 1) (by have := oeis_labeled_reference_capacity_bound n; omega),
    a397967_reference_capacity_export, a397967_native_export, show n - 1 + 1 = n by omega]

theorem a397655_complete_native_table (bound : Nat) :
    A397655NativeTable bound = List.ofFn (fun i : Fin bound => A397655EntryNumber (i.val + 1)) := by
  apply List.ext_getElem
  · rw [a397655_native_table_length, List.length_ofFn]
  · intro i first _
    have column : i < bound := by rw [a397655_native_table_length] at first; exact first
    rw [List.getElem_eq_getD 0, a397655_native_table_getter bound i column, List.getElem_ofFn]

theorem a397967_complete_native_table (bound : Nat) :
    A397967NativeTable bound = List.ofFn (fun i : Fin bound => A397967EntryNumber (i.val + 1)) := by
  apply List.ext_getElem
  · rw [a397967_native_table_length, List.length_ofFn]
  · intro i first _
    have column : i < bound := by rw [a397967_native_table_length] at first; exact first
    rw [List.getElem_eq_getD 0, a397967_native_table_getter bound i column, List.getElem_ofFn]

theorem a397655_empty_export : A397655Native 0 = 1 := rfl
theorem a397967_empty_export : A397967Native 0 = 1 := rfl

theorem a397655_offset_one : A397655Native 1 = 1 := by
  rw [a397655_native_export, a397655_literal_count 0, rooted_exit_number_one]

theorem a397967_offset_one : A397967Native 1 = 1 := by
  rw [a397967_native_export, a397967_literal_count 0, source_sink_number_one]

theorem a397967_two_vertex_boundary : A397967Native 2 = 1 := by
  rw [a397967_native_export, a397967_literal_count 1, source_sink_number_two]

end ReducibleFlow.Formal

