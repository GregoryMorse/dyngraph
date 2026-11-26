module
public import OeisPointedExitOrbitBurnside

@[expose] public section

/-! Exact positive-size exports of the literal entry/exit-isomorphism families.
Size zero is the public bootstrap, not a graph with an invented entry. -/
namespace ReducibleFlow.Formal

noncomputable def oeisPointedExitOrbitEntryNumber (loops : Bool) : Nat → Nat
  | 0 => 1
  | n + 1 => finiteCardinality ⟨oeisUnlabeledPointedExitCfgListing (finListing (n + 1)) loops ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩⟩

def oeisPointedExitOrbitNative (loops : Bool) : Nat → Nat
  | 0 => 1
  | 1 => if loops then 2 else 1
  | n + 2 => oeisPointedExitOrbitNumerator loops n / Factorial n

theorem oeis_pointed_exit_orbit_native_export (loops : Bool) (n : Nat) :
    oeisPointedExitOrbitNative loops n = oeisPointedExitOrbitEntryNumber loops n := by
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero =>
      have same := oeis_pointed_exit_coincident_singleton_count (finListing 1) loops ⟨0, by omega⟩
        (fun v => Fin.ext (by omega))
      cases loops with
      | false => exact (a397968_native_export 1).trans same.symm
      | true => exact (a398796_native_export 1).trans same.symm
    | succ n =>
      have away : (⟨n + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨0, by omega⟩ := by
        intro same
        have values := congrArg Fin.val same
        change n + 1 = 0 at values
        omega
      have counted := oeis_pointed_exit_orbit_burnside (finListing (n + 2)) loops ⟨0, by omega⟩ ⟨n + 1, by omega⟩ away
      rw [fin_listing_length, Nat.add_sub_cancel] at counted
      exact counted.symm

theorem oeis_pointed_exit_orbit_remainder_zero (loops : Bool) (n : Nat) :
    oeisPointedExitOrbitNumerator loops n % Factorial n = 0 := by
  have away : (⟨n + 1, by omega⟩ : Fin (n + 2)) ≠ ⟨0, by omega⟩ := by
    intro same
    have values := congrArg Fin.val same
    change n + 1 = 0 at values
    omega
  have counted := oeis_pointed_exit_orbit_numerator_exact (finListing (n + 2)) loops ⟨0, by omega⟩ ⟨n + 1, by omega⟩ away
  rw [fin_listing_length, Nat.add_sub_cancel] at counted
  exact Nat.mod_eq_zero_of_dvd ⟨_, counted.trans (Nat.mul_comm _ _)⟩

noncomputable abbrev A398798EntryNumber := oeisPointedExitOrbitEntryNumber false
noncomputable abbrev A399674EntryNumber := oeisPointedExitOrbitEntryNumber true
abbrev A398798Native := oeisPointedExitOrbitNative false
abbrev A399674Native := oeisPointedExitOrbitNative true

theorem a398798_native_export (n : Nat) : A398798Native n = A398798EntryNumber n :=
  oeis_pointed_exit_orbit_native_export false n

theorem a399674_native_export (n : Nat) : A399674Native n = A399674EntryNumber n :=
  oeis_pointed_exit_orbit_native_export true n

def oeisPointedExitOrbitNativeTable (loops : Bool) (bound : Nat) : List Nat :=
  List.ofFn (fun i : Fin bound => oeisPointedExitOrbitNative loops (i.val + 1))

theorem oeis_pointed_exit_orbit_native_table_length (loops : Bool) (bound : Nat) :
    (oeisPointedExitOrbitNativeTable loops bound).length = bound := List.length_ofFn

theorem oeis_pointed_exit_orbit_complete_native_table (loops : Bool) (bound : Nat) :
    oeisPointedExitOrbitNativeTable loops bound = List.ofFn (fun i : Fin bound => oeisPointedExitOrbitEntryNumber loops (i.val + 1)) := by
  apply congrArg List.ofFn
  funext i
  exact oeis_pointed_exit_orbit_native_export loops (i.val + 1)

theorem oeis_pointed_exit_orbit_native_table_getter (loops : Bool) (bound n : Nat) (frame : n < bound) :
    (oeisPointedExitOrbitNativeTable loops bound).getD n 0 = oeisPointedExitOrbitEntryNumber loops (n + 1) := by
  rw [← List.getElem_eq_getD (h := by rw [oeis_pointed_exit_orbit_native_table_length]; exact frame)]
  simp only [oeisPointedExitOrbitNativeTable, List.getElem_ofFn]
  exact oeis_pointed_exit_orbit_native_export loops (n + 1)

abbrev A398798NativeTable := oeisPointedExitOrbitNativeTable false
abbrev A399674NativeTable := oeisPointedExitOrbitNativeTable true

theorem a398798_complete_native_table (bound : Nat) :
    A398798NativeTable bound = List.ofFn (fun i : Fin bound => A398798EntryNumber (i.val + 1)) :=
  oeis_pointed_exit_orbit_complete_native_table false bound

theorem a399674_complete_native_table (bound : Nat) :
    A399674NativeTable bound = List.ofFn (fun i : Fin bound => A399674EntryNumber (i.val + 1)) :=
  oeis_pointed_exit_orbit_complete_native_table true bound

theorem a398798_native_table_getter (bound n : Nat) (frame : n < bound) :
    (A398798NativeTable bound).getD n 0 = A398798EntryNumber (n + 1) :=
  oeis_pointed_exit_orbit_native_table_getter false bound n frame

theorem a399674_native_table_getter (bound n : Nat) (frame : n < bound) :
    (A399674NativeTable bound).getD n 0 = A399674EntryNumber (n + 1) :=
  oeis_pointed_exit_orbit_native_table_getter true bound n frame

theorem a398798_reference_query (n : Nat) (positive : 0 < n) :
    (A398798NativeTable n).getD (n - 1) 0 = A398798Native n := by
  rw [oeis_pointed_exit_orbit_native_table_getter false n (n - 1) (by omega), a398798_native_export]
  exact congrArg A398798EntryNumber (by omega)

theorem a399674_reference_query (n : Nat) (positive : 0 < n) :
    (A399674NativeTable n).getD (n - 1) 0 = A399674Native n := by
  rw [oeis_pointed_exit_orbit_native_table_getter true n (n - 1) (by omega), a399674_native_export]
  exact congrArg A399674EntryNumber (by omega)

/-- The reviewed core wrapper with single_sink=True selects R2. Both
endpoints are distinguished; their outgoing edges remain. At n>=2 the
loop factor includes both endpoints and every non-endpoint cycle. -/
def oeisPointedExitCoreNativeQuery (n : Nat) (loops : Bool := false) : Nat := oeisPointedExitOrbitNative loops n

theorem a398798_core_native_export (n : Nat) :
    oeisPointedExitCoreNativeQuery n = A398798EntryNumber n := a398798_native_export n

theorem a399674_core_native_export (n : Nat) :
    oeisPointedExitCoreNativeQuery n true = A399674EntryNumber n := a399674_native_export n

def oeisPointedExitOrbitNativeSequence (name : String) (bound : Nat) : Option (List Nat) :=
  if name = "unlabeled_reducible_cfgs_single_sink" then some (A398798NativeTable bound)
  else if name = "unlabeled_reducible_cfgs_single_sink_loops" then some (A399674NativeTable bound) else none

theorem a398798_literal_name (bound : Nat) :
    oeisPointedExitOrbitNativeSequence "unlabeled_reducible_cfgs_single_sink" bound =
      some (List.ofFn (fun i : Fin bound => A398798EntryNumber (i.val + 1))) := by
  rw [oeisPointedExitOrbitNativeSequence, ite_eq_left rfl, a398798_complete_native_table]

theorem a399674_literal_name (bound : Nat) :
    oeisPointedExitOrbitNativeSequence "unlabeled_reducible_cfgs_single_sink_loops" bound =
      some (List.ofFn (fun i : Fin bound => A399674EntryNumber (i.val + 1))) := by
  rw [oeisPointedExitOrbitNativeSequence, ite_eq_right (by decide), ite_eq_left rfl, a399674_complete_native_table]

theorem a398798_empty_export : A398798Native 0 = 1 := rfl
theorem a399674_empty_export : A399674Native 0 = 1 := rfl

theorem a398798_offset_one : A398798Native 1 = 1 := rfl
theorem a399674_offset_one : A399674Native 1 = 2 := rfl

theorem a398798_two_vertex_boundary : A398798Native 2 = 2 := rfl
theorem a399674_two_vertex_boundary : A399674Native 2 = 8 := rfl

end ReducibleFlow.Formal

