module
public import OeisRootedOrbitBurnside

@[expose] public section

/-! Exact positive-size exports of the literal rooted-isomorphism families.
Size zero is the public bootstrap, not a graph with an invented entry. -/
namespace ReducibleFlow.Formal

noncomputable def oeisRootedOrbitEntryNumber (loops : Bool) : Nat → Nat
  | 0 => 1
  | n + 1 => finiteCardinality ⟨oeisUnlabeledRootedCfgListing (finListing (n + 1)) loops ⟨0, Nat.zero_lt_succ n⟩⟩

theorem oeis_rooted_orbit_native_export (loops : Bool) (n : Nat) :
    oeisRootedOrbitNative loops n = oeisRootedOrbitEntryNumber loops n := by
  cases n with
  | zero => rfl
  | succ n =>
    have counted := oeis_rooted_orbit_burnside (finListing (n + 1)) loops ⟨0, Nat.zero_lt_succ n⟩
    rw [fin_listing_length, Nat.add_sub_cancel] at counted
    exact counted.symm

theorem oeis_rooted_orbit_remainder_zero (loops : Bool) (n : Nat) :
    oeisRootedOrbitNumerator loops n % Factorial n = 0 := by
  have divisible := oeis_rooted_orbit_divisibility (finListing (n + 1)) loops ⟨0, Nat.zero_lt_succ n⟩
  rw [fin_listing_length, Nat.add_sub_cancel] at divisible
  exact Nat.mod_eq_zero_of_dvd divisible

noncomputable abbrev A397968EntryNumber := oeisRootedOrbitEntryNumber false
noncomputable abbrev A398796EntryNumber := oeisRootedOrbitEntryNumber true
abbrev A397968Native := oeisRootedOrbitNative false
abbrev A398796Native := oeisRootedOrbitNative true

theorem a397968_native_export (n : Nat) : A397968Native n = A397968EntryNumber n :=
  oeis_rooted_orbit_native_export false n

theorem a398796_native_export (n : Nat) : A398796Native n = A398796EntryNumber n :=
  oeis_rooted_orbit_native_export true n

def oeisRootedOrbitNativeTable (loops : Bool) (bound : Nat) : List Nat :=
  List.ofFn (fun i : Fin bound => oeisRootedOrbitNative loops (i.val + 1))

theorem oeis_rooted_orbit_native_table_length (loops : Bool) (bound : Nat) :
    (oeisRootedOrbitNativeTable loops bound).length = bound := List.length_ofFn

theorem oeis_rooted_orbit_complete_native_table (loops : Bool) (bound : Nat) :
    oeisRootedOrbitNativeTable loops bound = List.ofFn (fun i : Fin bound => oeisRootedOrbitEntryNumber loops (i.val + 1)) := by
  apply congrArg List.ofFn
  funext i
  exact oeis_rooted_orbit_native_export loops (i.val + 1)

theorem oeis_rooted_orbit_native_table_getter (loops : Bool) (bound n : Nat) (frame : n < bound) :
    (oeisRootedOrbitNativeTable loops bound).getD n 0 = oeisRootedOrbitEntryNumber loops (n + 1) := by
  rw [← List.getElem_eq_getD (h := by rw [oeis_rooted_orbit_native_table_length]; exact frame)]
  simp only [oeisRootedOrbitNativeTable, List.getElem_ofFn]
  exact oeis_rooted_orbit_native_export loops (n + 1)

abbrev A397968NativeTable := oeisRootedOrbitNativeTable false
abbrev A398796NativeTable := oeisRootedOrbitNativeTable true

theorem a397968_complete_native_table (bound : Nat) :
    A397968NativeTable bound = List.ofFn (fun i : Fin bound => A397968EntryNumber (i.val + 1)) :=
  oeis_rooted_orbit_complete_native_table false bound

theorem a398796_complete_native_table (bound : Nat) :
    A398796NativeTable bound = List.ofFn (fun i : Fin bound => A398796EntryNumber (i.val + 1)) :=
  oeis_rooted_orbit_complete_native_table true bound

theorem a397968_reference_query (n : Nat) (positive : 0 < n) :
    (A397968NativeTable n).getD (n - 1) 0 = A397968Native n := by
  rw [oeis_rooted_orbit_native_table_getter false n (n - 1) (by omega), a397968_native_export]
  exact congrArg A397968EntryNumber (by omega)

theorem a398796_reference_query (n : Nat) (positive : 0 < n) :
    (A398796NativeTable n).getD (n - 1) 0 = A398796Native n := by
  rw [oeis_rooted_orbit_native_table_getter true n (n - 1) (by omega), a398796_native_export]
  exact congrArg A398796EntryNumber (by omega)

/-- The reviewed core wrapper with single_sink=False selects R. Its loop
flag retains the entry's diagonal choice as well as every non-entry cycle. -/
def oeisRootedCfgCoreNativeQuery (n : Nat) (loops : Bool := false) : Nat := oeisRootedOrbitNative loops n

theorem a397968_core_native_export (n : Nat) :
    oeisRootedCfgCoreNativeQuery n = A397968EntryNumber n := a397968_native_export n

theorem a398796_core_native_export (n : Nat) :
    oeisRootedCfgCoreNativeQuery n true = A398796EntryNumber n := a398796_native_export n

def oeisRootedOrbitNativeSequence (name : String) (bound : Nat) : Option (List Nat) :=
  if name = "unlabeled_reducible_cfgs" then some (A397968NativeTable bound)
  else if name = "unlabeled_reducible_cfgs_loops" then some (A398796NativeTable bound) else none

theorem a397968_literal_name (bound : Nat) :
    oeisRootedOrbitNativeSequence "unlabeled_reducible_cfgs" bound =
      some (List.ofFn (fun i : Fin bound => A397968EntryNumber (i.val + 1))) := by
  rw [oeisRootedOrbitNativeSequence, ite_eq_left rfl, a397968_complete_native_table]

theorem a398796_literal_name (bound : Nat) :
    oeisRootedOrbitNativeSequence "unlabeled_reducible_cfgs_loops" bound =
      some (List.ofFn (fun i : Fin bound => A398796EntryNumber (i.val + 1))) := by
  rw [oeisRootedOrbitNativeSequence, ite_eq_right (by decide), ite_eq_left rfl, a398796_complete_native_table]

theorem a397968_empty_export : A397968Native 0 = 1 := rfl
theorem a398796_empty_export : A398796Native 0 = 1 := rfl

theorem a397968_offset_one : A397968Native 1 = 1 := rfl
theorem a398796_offset_one : A398796Native 1 = 2 := rfl

end ReducibleFlow.Formal

