module
public import OeisSourceStrongOrbitBurnside

@[expose] public section

/-! Every-size S/W scalar, positive table, getter, catalogue and offset
interfaces for the literal source/plain and strong/pointed families. -/
namespace ReducibleFlow.Formal

noncomputable def oeisSourceStrongOrbitEntryNumber (strong : Bool) : Nat → Nat
  | 0 => 1
  | n + 1 => if strong then
      finiteCardinality ⟨oeisUnlabeledStrongCfgListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩⟩
    else finiteCardinality ⟨oeisUnlabeledSourceCfgListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩⟩

theorem oeis_source_strong_orbit_native_export (strong : Bool) (n : Nat) :
    oeisSourceStrongOrbitNative strong n = oeisSourceStrongOrbitEntryNumber strong n := by
  cases n with
  | zero => rfl
  | succ n =>
    have counted := oeis_source_strong_orbit_burnside (finListing (n + 1)) strong ⟨0, Nat.zero_lt_succ n⟩
    rw [fin_listing_length, Nat.add_sub_cancel] at counted
    cases strong with
    | false => exact counted.symm.trans (oeis_source_orbit_original_count _ _).symm
    | true => exact counted.symm.trans (oeis_strong_orbit_original_count _ _).symm

noncomputable abbrev A399036EntryNumber := oeisSourceStrongOrbitEntryNumber false
noncomputable abbrev A399037EntryNumber := oeisSourceStrongOrbitEntryNumber true
abbrev A399036Native := oeisSourceStrongOrbitNative false
abbrev A399037Native := oeisSourceStrongOrbitNative true

theorem a399036_native_export (n : Nat) : A399036Native n = A399036EntryNumber n :=
  oeis_source_strong_orbit_native_export false n

theorem a399037_native_export (n : Nat) : A399037Native n = A399037EntryNumber n :=
  oeis_source_strong_orbit_native_export true n

def oeisSourceStrongOrbitNativeTable (strong : Bool) (bound : Nat) : List Nat :=
  List.ofFn (fun i : Fin bound => oeisSourceStrongOrbitNative strong (i.val + 1))

theorem oeis_source_strong_orbit_native_table_length (strong : Bool) (bound : Nat) :
    (oeisSourceStrongOrbitNativeTable strong bound).length = bound := List.length_ofFn

theorem oeis_source_strong_orbit_complete_native_table (strong : Bool) (bound : Nat) :
    oeisSourceStrongOrbitNativeTable strong bound =
      List.ofFn (fun i : Fin bound => oeisSourceStrongOrbitEntryNumber strong (i.val + 1)) := by
  apply congrArg List.ofFn
  funext i
  exact oeis_source_strong_orbit_native_export strong (i.val + 1)

theorem oeis_source_strong_orbit_native_table_getter (strong : Bool) (bound n : Nat) (frame : n < bound) :
    (oeisSourceStrongOrbitNativeTable strong bound).getD n 0 = oeisSourceStrongOrbitEntryNumber strong (n + 1) := by
  rw [← List.getElem_eq_getD (h := by rw [oeis_source_strong_orbit_native_table_length]; exact frame)]
  simp only [oeisSourceStrongOrbitNativeTable, List.getElem_ofFn]
  exact oeis_source_strong_orbit_native_export strong (n + 1)

abbrev A399036NativeTable := oeisSourceStrongOrbitNativeTable false
abbrev A399037NativeTable := oeisSourceStrongOrbitNativeTable true

theorem a399036_complete_native_table (bound : Nat) :
    A399036NativeTable bound = List.ofFn (fun i : Fin bound => A399036EntryNumber (i.val + 1)) :=
  oeis_source_strong_orbit_complete_native_table false bound

theorem a399037_complete_native_table (bound : Nat) :
    A399037NativeTable bound = List.ofFn (fun i : Fin bound => A399037EntryNumber (i.val + 1)) :=
  oeis_source_strong_orbit_complete_native_table true bound

theorem a399036_reference_query (n : Nat) (positive : 0 < n) :
    (A399036NativeTable n).getD (n - 1) 0 = A399036Native n := by
  rw [oeis_source_strong_orbit_native_table_getter false n (n - 1) (by omega), a399036_native_export]
  exact congrArg A399036EntryNumber (by omega)

theorem a399037_reference_query (n : Nat) (positive : 0 < n) :
    (A399037NativeTable n).getD (n - 1) 0 = A399037Native n := by
  rw [oeis_source_strong_orbit_native_table_getter true n (n - 1) (by omega), a399037_native_export]
  exact congrArg A399037EntryNumber (by omega)

/-- Both reviewed wrappers use loops=False. The source wrapper additionally
uses single_sink=False. Thus they select S and W, each with one fixed vertex. -/
def oeisSourceStrongCoreNativeQuery (n : Nat) (strong : Bool) : Nat := oeisSourceStrongOrbitNative strong n

theorem a399036_core_native_export (n : Nat) :
    oeisSourceStrongCoreNativeQuery n false = A399036EntryNumber n := a399036_native_export n

theorem a399037_core_native_export (n : Nat) :
    oeisSourceStrongCoreNativeQuery n true = A399037EntryNumber n := a399037_native_export n

def oeisSourceStrongOrbitNativeSequence (name : String) (bound : Nat) : Option (List Nat) :=
  if name = "unlabeled_reducible_single_source" then some (A399036NativeTable bound)
  else if name = "unlabeled_reducible_strong" then some (A399037NativeTable bound) else none

theorem a399036_literal_name (bound : Nat) :
    oeisSourceStrongOrbitNativeSequence "unlabeled_reducible_single_source" bound =
      some (List.ofFn (fun i : Fin bound => A399036EntryNumber (i.val + 1))) := by
  rw [oeisSourceStrongOrbitNativeSequence, ite_eq_left rfl, a399036_complete_native_table]

theorem a399037_literal_name (bound : Nat) :
    oeisSourceStrongOrbitNativeSequence "unlabeled_reducible_strong" bound =
      some (List.ofFn (fun i : Fin bound => A399037EntryNumber (i.val + 1))) := by
  rw [oeisSourceStrongOrbitNativeSequence, ite_eq_right (by decide), ite_eq_left rfl, a399037_complete_native_table]

theorem a399036_empty_export : A399036Native 0 = 1 := rfl
theorem a399037_empty_export : A399037Native 0 = 1 := rfl
theorem a399036_offset_one : A399036Native 1 = 1 := rfl
theorem a399037_offset_one : A399037Native 1 = 1 := rfl

end ReducibleFlow.Formal

