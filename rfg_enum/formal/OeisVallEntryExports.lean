module
public import OeisVallEntryFamilies

@[expose] public section

/-! Exact all-order queries, complete tables and offset-one entry views.
The public Vall scalar uses bound m-1 and the block scalar uses cell n of
the complete bound-n table. No root is supplied on the empty carrier. -/
namespace ReducibleFlow.Formal

theorem a400123_empty_literal : A400123EntryNumber 0 = 1 := by
  let empty : OeisEverywhereCfgFamily (Fin 0) :=
    ⟨fun _ _ => False, (fun v => Fin.elim0 v), (fun v => Fin.elim0 v), (fun v => Fin.elim0 v)⟩
  have left : ∀ graph : OeisEverywhereCfgFamily (Fin 0), empty = graph := by
    intro graph
    apply Subtype.ext
    funext v
    exact Fin.elim0 v
  change finiteCardinality ⟨oeisEverywhereCfgListing (finListing 0)⟩ = 1
  rw [cardinality_bijection _ ⟨unitListing⟩ (fun _ => ()) (fun _ => empty) left
    (fun value => by cases value; rfl)]
  exact cardinality_from_listing ⟨unitListing⟩ unitListing

def A400123Native : Nat → Nat
  | 0 => 1
  | n + 1 => (sesePolynomialVallCountTable n).getD n 0

def A400559Native (n : Nat) : Nat :=
  (sesePolynomialBlockCountTable n).getD n 0

theorem a400123_native_export (n : Nat) : A400123Native n = A400123EntryNumber n := by
  cases n with
  | zero => exact a400123_empty_literal.symm
  | succ n =>
    change (sesePolynomialVallCountTable n).getD n 0 = _
    rw [← List.getElem_eq_getD (h := by rw [sese_polynomial_vall_count_table_length]; omega),
      sese_polynomial_vall_count_table_getter n n (Nat.le_refl _), ← a400123_literal_count]

theorem a400559_native_export (n : Nat) : A400559Native n = A400559EntryNumber n := by
  unfold A400559Native
  rw [← List.getElem_eq_getD (h := by rw [sese_polynomial_block_count_table_length]; omega),
    sese_polynomial_block_count_table_getter n n (Nat.le_refl _), ← a400559_literal_count]

def A400559NativeTable (bound : Nat) : List Nat := sesePolynomialBlockCountTable bound

theorem a400559_native_table_length (bound : Nat) : (A400559NativeTable bound).length = bound + 1 :=
  sese_polynomial_block_count_table_length bound

theorem a400559_native_table_getter (bound n : Nat) (bounded : n ≤ bound) :
    (A400559NativeTable bound)[n]'(by rw [a400559_native_table_length]; omega) = A400559EntryNumber n :=
  (sese_polynomial_block_count_table_getter bound n bounded).trans (a400559_literal_count n).symm

theorem a400559_complete_native_table (bound : Nat) :
    A400559NativeTable bound = List.ofFn (fun i : Fin (bound + 1) => A400559EntryNumber i.val) := by
  apply List.ext_getElem
  · rw [a400559_native_table_length, List.length_ofFn]
  · intro n bounded _
    rw [a400559_native_table_getter bound n (by rw [a400559_native_table_length] at bounded; omega),
      List.getElem_ofFn]

theorem a400559_reference_query (n : Nat) :
    (A400559NativeTable n)[n]'(by rw [a400559_native_table_length]; omega) = A400559Native n := by
  rw [a400559_native_table_getter n n (Nat.le_refl _), a400559_native_export]

def A400123NativeTable (bound : Nat) : List Nat := (sesePolynomialVallCountTable (bound - 1)).take bound

theorem a400123_native_table_length (bound : Nat) : (A400123NativeTable bound).length = bound := by
  simp only [A400123NativeTable, List.length_take, sese_polynomial_vall_count_table_length]
  rw [Nat.min_eq_left (by omega)]

theorem a400123_native_table_getter (bound i : Nat) (bounded : i < bound) :
    (A400123NativeTable bound)[i]'(by rw [a400123_native_table_length]; exact bounded) =
      A400123EntryNumber (i + 1) := by
  simp only [A400123NativeTable, List.getElem_take]
  exact (sese_polynomial_vall_count_table_getter (bound - 1) i (by omega)).trans
    (a400123_literal_count (i + 1)).symm

theorem a400123_complete_native_table (bound : Nat) :
    A400123NativeTable bound = List.ofFn (fun i : Fin bound => A400123EntryNumber (i.val + 1)) := by
  apply List.ext_getElem
  · rw [a400123_native_table_length, List.length_ofFn]
  · intro i bounded _
    rw [a400123_native_table_getter bound i (by rw [a400123_native_table_length] at bounded; exact bounded),
      List.getElem_ofFn]

theorem a400123_reference_query (n : Nat) (positive : 0 < n) :
    (A400123NativeTable n)[n - 1]'(by rw [a400123_native_table_length]; omega) = A400123Native n := by
  rw [a400123_native_table_getter n (n - 1) (by omega), a400123_native_export]
  exact congrArg A400123EntryNumber (by omega)

def A400559PublishedTable (bound : Nat) : List Nat := (A400559NativeTable bound).drop 1

theorem a400559_published_table_length (bound : Nat) : (A400559PublishedTable bound).length = bound := by
  simp only [A400559PublishedTable, List.length_drop, a400559_native_table_length, Nat.add_sub_cancel]

theorem a400559_published_table_getter (bound i : Nat) (bounded : i < bound) :
    (A400559PublishedTable bound)[i]'(by rw [a400559_published_table_length]; exact bounded) =
      A400559EntryNumber (i + 1) := by
  simp only [A400559PublishedTable, List.getElem_drop]
  have same : 1 + i = i + 1 := by omega
  rw [a400559_native_table_getter bound (1 + i) (by omega), same]

theorem a400559_complete_published_table (bound : Nat) :
    A400559PublishedTable bound = List.ofFn (fun i : Fin bound => A400559EntryNumber (i.val + 1)) := by
  apply List.ext_getElem
  · rw [a400559_published_table_length, List.length_ofFn]
  · intro i bounded _
    rw [a400559_published_table_getter bound i (by rw [a400559_published_table_length] at bounded; exact bounded),
      List.getElem_ofFn]

theorem a400123_empty_export : A400123Native 0 = 1 := rfl

theorem a400559_empty_export : A400559Native 0 = 0 := by
  rw [a400559_native_export, a400559_literal_count]
  have empty := sese_block_series_zero
  change (SeseBlockNumber 0 : Int) = 0 at empty
  exact Int.ofNat_eq_zero.mp empty

theorem a400123_offset_one : A400123Native 1 = 1 := by
  decide +kernel

theorem a400559_offset_one : A400559Native 1 = 1 := by
  decide +kernel

theorem a400559_two_labels : A400559Native 2 = 4 := by
  decide +kernel

def oeisVallNativeQuery (name : String) (n : Nat) : Option Nat :=
  if name = "labeled_strong_all_valid_headers" then some (A400123Native n) else
    if name = "sese_all_valid_blocks" then some (A400559Native n) else none

theorem a400123_named_query (n : Nat) :
    oeisVallNativeQuery "labeled_strong_all_valid_headers" n = some (A400123EntryNumber n) := by
  simp only [oeisVallNativeQuery, ite_true, a400123_native_export]

theorem a400559_named_query (n : Nat) :
    oeisVallNativeQuery "sese_all_valid_blocks" n = some (A400559EntryNumber n) := by
  have different : "sese_all_valid_blocks" ≠ "labeled_strong_all_valid_headers" := by decide
  simp only [oeisVallNativeQuery, different, ite_false, ite_true, a400559_native_export]

end ReducibleFlow.Formal

