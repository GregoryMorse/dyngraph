module
public import OeisSourceSinkOrbitBurnside

@[expose] public section

/-! The complete literal A399875 count, genuine G2 native query and all
positive-table/offset interfaces. Size one has coincident real endpoints. -/
namespace ReducibleFlow.Formal

noncomputable def A399875EntryNumber : Nat → Nat
  | 0 => 1
  | n + 1 => finiteCardinality ⟨oeisUnlabeledSourceSinkCfgListing (finListing (n + 1))
      ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩⟩

def A399875Native : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => oeisSourceSinkOrbitNumerator n / Factorial n

theorem a399875_native_export (n : Nat) : A399875Native n = A399875EntryNumber n := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => exact (oeis_source_sink_orbit_singleton (finListing 1) ⟨0, by omega⟩ (fun v => Fin.ext (by omega))).symm
    | succ n =>
      have away : (⟨n + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨0, by omega⟩ := by
        intro same
        have values := congrArg Fin.val same
        change n + 1 = 0 at values
        omega
      have count := oeis_source_sink_orbit_burnside (finListing (n + 2)) ⟨0, by omega⟩ ⟨n + 1, by omega⟩ away
      rw [fin_listing_length, Nat.add_sub_cancel] at count
      exact count.symm

theorem a399875_burnside_remainder_zero (n : Nat) : oeisSourceSinkOrbitNumerator n % Factorial n = 0 := by
  have away : (⟨n + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨0, by omega⟩ := by
    intro same
    have values := congrArg Fin.val same
    change n + 1 = 0 at values
    omega
  have count := oeis_source_sink_orbit_numerator_exact (finListing (n + 2)) ⟨0, by omega⟩ ⟨n + 1, by omega⟩ away
  rw [fin_listing_length, Nat.add_sub_cancel] at count
  apply Nat.mod_eq_zero_of_dvd
  exact ⟨_, count.trans (Nat.mul_comm _ _)⟩

def A399875NativeTable (bound : Nat) : List Nat := List.ofFn (fun i : Fin bound => A399875Native (i.val + 1))

theorem a399875_native_table_length (bound : Nat) : (A399875NativeTable bound).length = bound := List.length_ofFn

theorem a399875_complete_native_table (bound : Nat) :
    A399875NativeTable bound = List.ofFn (fun i : Fin bound => A399875EntryNumber (i.val + 1)) := by
  apply congrArg List.ofFn
  funext i
  exact a399875_native_export (i.val + 1)

theorem a399875_native_table_getter (bound n : Nat) (frame : n < bound) :
    (A399875NativeTable bound).getD n 0 = A399875EntryNumber (n + 1) := by
  rw [← List.getElem_eq_getD (h := by rw [a399875_native_table_length]; exact frame)]
  simp only [A399875NativeTable, List.getElem_ofFn]
  exact a399875_native_export (n + 1)

theorem a399875_reference_query (n : Nat) (positive : 0 < n) :
    (A399875NativeTable n).getD (n - 1) 0 = A399875Native n := by
  rw [a399875_native_table_getter n (n - 1) (by omega), a399875_native_export]
  exact congrArg A399875EntryNumber (by omega)

/-- The reviewed source wrapper uses single_sink=True, loops=False,
selecting S2 with two fixed vertices except the size-one coincidence. -/
def A399875CoreNativeQuery (n : Nat) : Nat := A399875Native n

theorem a399875_core_native_export (n : Nat) : A399875CoreNativeQuery n = A399875EntryNumber n := a399875_native_export n

def oeisSourceSinkOrbitNativeSequence (name : String) (bound : Nat) : Option (List Nat) :=
  if name = "unlabeled_reducible_ss_single_sink" then some (A399875NativeTable bound) else none

theorem a399875_literal_name (bound : Nat) :
    oeisSourceSinkOrbitNativeSequence "unlabeled_reducible_ss_single_sink" bound =
      some (List.ofFn (fun i : Fin bound => A399875EntryNumber (i.val + 1))) := by
  rw [oeisSourceSinkOrbitNativeSequence, ite_eq_left rfl, a399875_complete_native_table]

theorem a399875_empty_export : A399875Native 0 = 1 := rfl
theorem a399875_offset_one : A399875Native 1 = 1 := rfl
theorem a399875_two_vertex_boundary : A399875Native 2 = 1 := rfl

end ReducibleFlow.Formal

