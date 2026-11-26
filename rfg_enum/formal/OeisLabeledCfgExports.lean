module
public import OeisLabeledCfgFamilies

@[expose] public section

/-! Published offset-one exports. Entry node 1 is Fin value zero and is
fixed throughout. Positive tables store sizes 1,...,K at indices 0,...,K-1,
matching the actual public getter n-1. The n=0 export value is the explicitly
supplied empty convention; no root is invented on Fin 0. -/
namespace ReducibleFlow.Formal

/-- Mathematical port of the public power-of-two cache-capacity loop.
The fuel bound is proved sufficient on arbitrary inputs. -/
def oeisLabeledCapacityAux : Nat → Nat → Nat → Nat
  | 0, _target, capacity => capacity
  | fuel + 1, target, capacity =>
      if capacity < target then oeisLabeledCapacityAux fuel target (2 * capacity) else capacity

theorem oeis_labeled_capacity_aux_sufficient (fuel target capacity : Nat)
    (positive : 1 ≤ capacity) (enough : target ≤ capacity + fuel) :
    target ≤ oeisLabeledCapacityAux fuel target capacity := by
  induction fuel generalizing capacity with
  | zero => exact enough
  | succ fuel ih =>
    change target ≤ if capacity < target then oeisLabeledCapacityAux fuel target (2 * capacity) else capacity
    by_cases advance : capacity < target
    · rw [ite_eq_left advance]
      exact ih (2 * capacity) (by omega) (by omega)
    · rw [ite_eq_right advance]
      omega

def oeisLabeledReferenceCapacity (n : Nat) : Nat := oeisLabeledCapacityAux n n 8

theorem oeis_labeled_reference_capacity_bound (n : Nat) : n ≤ oeisLabeledReferenceCapacity n :=
  oeis_labeled_capacity_aux_sufficient n n 8 (by omega) (by omega)

noncomputable def A398465EntryNumber : Nat → Nat
  | 0 => 1
  | n + 1 => finiteCardinality ⟨oeisRootedCfgListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩⟩

noncomputable def A394955EntryNumber : Nat → Nat
  | 0 => 1
  | n + 1 => finiteCardinality ⟨oeisSourceCfgListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩⟩

noncomputable def A397470EntryNumber : Nat → Nat
  | 0 => 1
  | n + 1 => finiteCardinality ⟨oeisStrongCfgListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩⟩

def A398465Native : Nat → Nat
  | 0 => 1
  | n + 1 => (labeledTableCache (n + 1) (.rooted (n + 1))).toNat

def A394955Native : Nat → Nat
  | 0 => 1
  | n + 1 => (labeledTableCache (n + 1) (.source (n + 1))).toNat

def A397470Native : Nat → Nat
  | 0 => 1
  | n + 1 => (labeledTableCache (n + 1) (.strong (n + 1))).toNat

theorem a398465_native_export (n : Nat) : A398465Native n = A398465EntryNumber n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (labeledTableCache (n + 1) (.rooted (n + 1))).toNat = A398465EntryNumber (n + 1)
    rw [labeled_table_cached_rooted_count (n + 1) n (Nat.le_refl _), Int.toNat_natCast]
    exact (oeis_rooted_cfg_original_count (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩).symm

theorem a394955_native_export (n : Nat) : A394955Native n = A394955EntryNumber n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (labeledTableCache (n + 1) (.source (n + 1))).toNat = A394955EntryNumber (n + 1)
    rw [labeled_table_cached_source_count (n + 1) n (Nat.le_refl _), Int.toNat_natCast]
    exact (oeis_source_cfg_original_count (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩).symm

theorem a397470_native_export (n : Nat) : A397470Native n = A397470EntryNumber n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (labeledTableCache (n + 1) (.strong (n + 1))).toNat = A397470EntryNumber (n + 1)
    rw [labeled_table_cached_strong_count (n + 1) (n + 1) (by omega) (Nat.le_refl _), Int.toNat_natCast]
    exact (oeis_strong_cfg_original_count (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩).symm

def A398465ReferenceNative : Nat → Nat
  | 0 => 1
  | n + 1 => (labeledTableCache (oeisLabeledReferenceCapacity (n + 1)) (.rooted (n + 1))).toNat

def A394955ReferenceNative : Nat → Nat
  | 0 => 1
  | n + 1 => (labeledTableCache (oeisLabeledReferenceCapacity (n + 1)) (.source (n + 1))).toNat

def A397470ReferenceNative : Nat → Nat
  | 0 => 1
  | n + 1 => (labeledTableCache (oeisLabeledReferenceCapacity (n + 1)) (.strong (n + 1))).toNat

theorem a398465_reference_capacity_export (n : Nat) : A398465ReferenceNative n = A398465Native n := by
  rw [a398465_native_export]
  cases n with
  | zero => rfl
  | succ n =>
    change (labeledTableCache (oeisLabeledReferenceCapacity (n + 1)) (.rooted (n + 1))).toNat = _
    rw [labeled_table_cached_rooted_count _ n (oeis_labeled_reference_capacity_bound _), Int.toNat_natCast]
    exact (oeis_rooted_cfg_original_count (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩).symm

theorem a394955_reference_capacity_export (n : Nat) : A394955ReferenceNative n = A394955Native n := by
  rw [a394955_native_export]
  cases n with
  | zero => rfl
  | succ n =>
    change (labeledTableCache (oeisLabeledReferenceCapacity (n + 1)) (.source (n + 1))).toNat = _
    rw [labeled_table_cached_source_count _ n (oeis_labeled_reference_capacity_bound _), Int.toNat_natCast]
    exact (oeis_source_cfg_original_count (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩).symm

theorem a397470_reference_capacity_export (n : Nat) : A397470ReferenceNative n = A397470Native n := by
  rw [a397470_native_export]
  cases n with
  | zero => rfl
  | succ n =>
    change (labeledTableCache (oeisLabeledReferenceCapacity (n + 1)) (.strong (n + 1))).toNat = _
    rw [labeled_table_cached_strong_count _ (n + 1)
      (by have bound := oeis_labeled_reference_capacity_bound (n + 1); omega)
      (oeis_labeled_reference_capacity_bound _), Int.toNat_natCast]
    exact (oeis_strong_cfg_original_count (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩).symm

def A398465NativeTable (K : Nat) : List Nat :=
  let cache := labeledTableCache K
  List.ofFn (fun i : Fin K => (cache (.rooted (i.val + 1))).toNat)

def A394955NativeTable (K : Nat) : List Nat :=
  let cache := labeledTableCache K
  List.ofFn (fun i : Fin K => (cache (.source (i.val + 1))).toNat)

def A397470NativeTable (K : Nat) : List Nat :=
  let cache := labeledTableCache K
  List.ofFn (fun i : Fin K => (cache (.strong (i.val + 1))).toNat)

theorem a398465_native_table_length (K : Nat) : (A398465NativeTable K).length = K := List.length_ofFn
theorem a394955_native_table_length (K : Nat) : (A394955NativeTable K).length = K := List.length_ofFn
theorem a397470_native_table_length (K : Nat) : (A397470NativeTable K).length = K := List.length_ofFn

theorem a398465_native_table_getter (K i : Nat) (bounded : i < K) :
    (A398465NativeTable K)[i]'(by rw [a398465_native_table_length]; exact bounded) =
      A398465EntryNumber (i + 1) := by
  simp only [A398465NativeTable, List.getElem_ofFn]
  rw [labeled_table_cached_rooted_count K i (by omega), Int.toNat_natCast]
  exact (oeis_rooted_cfg_original_count (finListing (i + 1)) ⟨0, Nat.zero_lt_succ i⟩).symm

theorem a394955_native_table_getter (K i : Nat) (bounded : i < K) :
    (A394955NativeTable K)[i]'(by rw [a394955_native_table_length]; exact bounded) =
      A394955EntryNumber (i + 1) := by
  simp only [A394955NativeTable, List.getElem_ofFn]
  rw [labeled_table_cached_source_count K i (by omega), Int.toNat_natCast]
  exact (oeis_source_cfg_original_count (finListing (i + 1)) ⟨0, Nat.zero_lt_succ i⟩).symm

theorem a397470_native_table_getter (K i : Nat) (bounded : i < K) :
    (A397470NativeTable K)[i]'(by rw [a397470_native_table_length]; exact bounded) =
      A397470EntryNumber (i + 1) := by
  simp only [A397470NativeTable, List.getElem_ofFn]
  rw [labeled_table_cached_strong_count K (i + 1) (by omega) (by omega), Int.toNat_natCast]
  exact (oeis_strong_cfg_original_count (finListing (i + 1)) ⟨0, Nat.zero_lt_succ i⟩).symm

theorem a398465_reference_query (n : Nat) (positive : 0 < n) :
    (A398465NativeTable n)[n - 1]'(by rw [a398465_native_table_length]; omega) = A398465Native n := by
  rw [a398465_native_table_getter n (n - 1) (by omega), ← a398465_native_export]
  exact congrArg A398465Native (by omega)

theorem a394955_reference_query (n : Nat) (positive : 0 < n) :
    (A394955NativeTable n)[n - 1]'(by rw [a394955_native_table_length]; omega) = A394955Native n := by
  rw [a394955_native_table_getter n (n - 1) (by omega), ← a394955_native_export]
  exact congrArg A394955Native (by omega)

theorem a397470_reference_query (n : Nat) (positive : 0 < n) :
    (A397470NativeTable n)[n - 1]'(by rw [a397470_native_table_length]; omega) = A397470Native n := by
  rw [a397470_native_table_getter n (n - 1) (by omega), ← a397470_native_export]
  exact congrArg A397470Native (by omega)

theorem a398465_complete_native_table (K : Nat) :
    A398465NativeTable K = List.ofFn (fun i : Fin K => A398465EntryNumber (i.val + 1)) := by
  apply List.ext_getElem
  · rw [a398465_native_table_length, List.length_ofFn]
  · intro i bound _
    have bounded : i < K := by rw [a398465_native_table_length] at bound; exact bound
    rw [a398465_native_table_getter K i bounded, List.getElem_ofFn]

theorem a394955_complete_native_table (K : Nat) :
    A394955NativeTable K = List.ofFn (fun i : Fin K => A394955EntryNumber (i.val + 1)) := by
  apply List.ext_getElem
  · rw [a394955_native_table_length, List.length_ofFn]
  · intro i bound _
    have bounded : i < K := by rw [a394955_native_table_length] at bound; exact bound
    rw [a394955_native_table_getter K i bounded, List.getElem_ofFn]

theorem a397470_complete_native_table (K : Nat) :
    A397470NativeTable K = List.ofFn (fun i : Fin K => A397470EntryNumber (i.val + 1)) := by
  apply List.ext_getElem
  · rw [a397470_native_table_length, List.length_ofFn]
  · intro i bound _
    have bounded : i < K := by rw [a397470_native_table_length] at bound; exact bound
    rw [a397470_native_table_getter K i bounded, List.getElem_ofFn]

theorem a398465_a394955_entry_factor (n : Nat) :
    A398465Native (n + 1) = 2 ^ n * A394955Native (n + 1) := by
  rw [a398465_native_export, a394955_native_export]
  have factor := labeled_entry_edge_factor (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1))
  rw [← oeis_rooted_cfg_original_count, ← oeis_source_cfg_original_count] at factor
  simpa only [A398465EntryNumber, A394955EntryNumber, Nat.add_sub_cancel] using factor

theorem a398465_empty_export : A398465Native 0 = 1 := rfl
theorem a394955_empty_export : A394955Native 0 = 1 := rfl
theorem a397470_empty_export : A397470Native 0 = 1 := rfl

theorem a397470_offset_one : A397470Native 1 = 1 := by
  rw [a397470_native_export]
  change finiteCardinality ⟨oeisStrongCfgListing (finListing 1) ⟨0, by omega⟩⟩ = 1
  rw [oeis_strong_cfg_original_count (finListing 1) ⟨0, by omega⟩]
  exact strong_root_number_one

theorem a394955_offset_one : A394955Native 1 = 1 := by
  rw [a394955_native_export]
  let h : Fin 1 := ⟨0, by omega⟩
  let single : ∀ v : Fin 1, v = h := fun v => Fin.ext (by omega)
  let region := singletonStrongRootedGraph h single
  let core : SimpleCoreFamily (RootedSource h) :=
    ⟨region.val, region.property.2.1, ⟨region.property.1 h, region.property.2.2⟩,
      fun _ impossible => impossible⟩
  let literal := extractOeisSourceCfg core
  change finiteCardinality ⟨oeisSourceCfgListing (finListing 1) h⟩ = 1
  have inverse : ∀ graph : OeisSourceCfgFamily (Fin 1) h, literal = graph := by
    intro graph
    apply Subtype.ext
    funext a b
    apply propext
    change False ↔ graph.val a b
    refine ⟨False.elim, ?_⟩
    intro edge
    have same : b = a := (single b).trans (single a).symm
    exact graph.property.1 a (same ▸ edge)
  rw [cardinality_bijection _ ⟨unitListing⟩ (fun _ => ()) (fun _ => literal) inverse
    (fun value => by cases value; rfl)]
  exact cardinality_from_listing ⟨unitListing⟩ unitListing

theorem a398465_offset_one : A398465Native 1 = 1 := by
  have factor := a398465_a394955_entry_factor 0
  rw [a394955_offset_one] at factor
  exact factor

end ReducibleFlow.Formal

