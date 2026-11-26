module
public import OeisLoopySourceSinkBurnside

@[expose] public section

/-! The complete literal A400122 count, genuine G2/diagonal native query and all
positive-table/offset interfaces. Size one has coincident real endpoints. -/
namespace ReducibleFlow.Formal

noncomputable def A400122EntryNumber : Nat → Nat
  | 0 => 1
  | n + 1 => finiteCardinality ⟨oeisUnlabeledLoopySourceSinkCfgListing (finListing (n + 1))
      ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩⟩

def A400122Native : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => oeisLoopySourceSinkOrbitNumerator n / Factorial n

theorem a400122_native_export (n : Nat) : A400122Native n = A400122EntryNumber n := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => exact (oeis_loopy_source_sink_orbit_singleton (finListing 1) ⟨0, by omega⟩ (fun v => Fin.ext (by omega))).symm
    | succ n =>
      have away : (⟨n + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨0, by omega⟩ := by
        intro same
        have values := congrArg Fin.val same
        change n + 1 = 0 at values
        omega
      have count := oeis_loopy_source_sink_orbit_burnside (finListing (n + 2)) ⟨0, by omega⟩ ⟨n + 1, by omega⟩ away
      rw [fin_listing_length, Nat.add_sub_cancel] at count
      exact count.symm

theorem a400122_burnside_remainder_zero (n : Nat) : oeisLoopySourceSinkOrbitNumerator n % Factorial n = 0 := by
  have away : (⟨n + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨0, by omega⟩ := by
    intro same
    have values := congrArg Fin.val same
    change n + 1 = 0 at values
    omega
  have count := oeis_loopy_source_sink_orbit_numerator_exact (finListing (n + 2)) ⟨0, by omega⟩ ⟨n + 1, by omega⟩ away
  rw [fin_listing_length, Nat.add_sub_cancel] at count
  apply Nat.mod_eq_zero_of_dvd
  exact ⟨_, count.trans (Nat.mul_comm _ _)⟩

def A400122NativeTable (bound : Nat) : List Nat := List.ofFn (fun i : Fin bound => A400122Native (i.val + 1))

theorem a400122_native_table_length (bound : Nat) : (A400122NativeTable bound).length = bound := List.length_ofFn

theorem a400122_complete_native_table (bound : Nat) :
    A400122NativeTable bound = List.ofFn (fun i : Fin bound => A400122EntryNumber (i.val + 1)) := by
  apply congrArg List.ofFn
  funext i
  exact a400122_native_export (i.val + 1)

theorem a400122_native_table_getter (bound n : Nat) (frame : n < bound) :
    (A400122NativeTable bound).getD n 0 = A400122EntryNumber (n + 1) := by
  rw [← List.getElem_eq_getD (h := by rw [a400122_native_table_length]; exact frame)]
  simp only [A400122NativeTable, List.getElem_ofFn]
  exact a400122_native_export (n + 1)

theorem a400122_reference_query (n : Nat) (positive : 0 < n) :
    (A400122NativeTable n).getD (n - 1) 0 = A400122Native n := by
  rw [a400122_native_table_getter n (n - 1) (by omega), a400122_native_export]
  exact congrArg A400122EntryNumber (by omega)

/-- The reviewed source wrapper uses single_sink=True, loops=True,
selecting S2 with two fixed vertices except the size-one coincidence.
Only non-endpoint cycles contribute optional diagonals. -/
def A400122CoreNativeQuery (n : Nat) : Nat := A400122Native n

theorem a400122_core_native_export (n : Nat) : A400122CoreNativeQuery n = A400122EntryNumber n := a400122_native_export n

def oeisLoopySourceSinkNativeSequence (name : String) (bound : Nat) : Option (List Nat) :=
  if name = "unlabeled_reducible_ss_single_sink_loops" then some (A400122NativeTable bound) else none

theorem a400122_literal_name (bound : Nat) :
    oeisLoopySourceSinkNativeSequence "unlabeled_reducible_ss_single_sink_loops" bound =
      some (List.ofFn (fun i : Fin bound => A400122EntryNumber (i.val + 1))) := by
  rw [oeisLoopySourceSinkNativeSequence, ite_eq_left rfl, a400122_complete_native_table]

theorem a400122_empty_export : A400122Native 0 = 1 := rfl
theorem a400122_offset_one : A400122Native 1 = 1 := rfl
theorem a400122_two_vertex_boundary : A400122Native 2 = 1 := rfl

end ReducibleFlow.Formal

