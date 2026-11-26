module
public import GeneralEntryExitNative

@[expose] public section

/-! Exact A396136 scalar/query/name/table/offset exports for the literal
fixed-entry/fixed-exit family, including its coincident singleton. -/
namespace ReducibleFlow.Formal

def A396136NativeTable (bound : Nat) : List Nat := List.ofFn (fun i : Fin bound => A396136Native (i.val + 1))

theorem a396136_native_table_length (bound : Nat) : (A396136NativeTable bound).length = bound := List.length_ofFn

theorem a396136_complete_native_table (bound : Nat) :
    A396136NativeTable bound = List.ofFn (fun i : Fin bound => A396136EntryNumber (i.val + 1)) := by
  apply congrArg List.ofFn
  funext i
  exact a396136_native_export (i.val + 1)

theorem a396136_native_table_getter (bound n : Nat) (frame : n < bound) :
    (A396136NativeTable bound).getD n 0 = A396136EntryNumber (n + 1) := by
  rw [← List.getElem_eq_getD (h := by rw [a396136_native_table_length]; exact frame)]
  simp only [A396136NativeTable, List.getElem_ofFn]
  exact a396136_native_export (n + 1)

theorem a396136_reference_query (n : Nat) (positive : 0 < n) :
    (A396136NativeTable n).getD (n - 1) 0 = A396136Native n := by
  rw [a396136_native_table_getter n (n - 1) (by omega), a396136_native_export]
  exact congrArg A396136EntryNumber (by omega)

/-- The reviewed count_labeled_cfgs wrapper with single_sink=True and
default dag=False/loops=False selects exactly _sssink. -/
def A396136CoreNativeQuery (n : Nat) : Nat := A396136Native n

theorem a396136_core_native_export (n : Nat) : A396136CoreNativeQuery n = A396136EntryNumber n := a396136_native_export n

def oeisGeneralEntryExitNativeSequence (name : String) (bound : Nat) : Option (List Nat) :=
  if name = "labeled_cfgs_single_sink" then some (A396136NativeTable bound) else none

theorem a396136_literal_name (bound : Nat) :
    oeisGeneralEntryExitNativeSequence "labeled_cfgs_single_sink" bound =
      some (List.ofFn (fun i : Fin bound => A396136EntryNumber (i.val + 1))) := by
  rw [oeisGeneralEntryExitNativeSequence, ite_eq_left rfl, a396136_complete_native_table]

theorem a396136_empty_export : A396136Native 0 = 1 := rfl
theorem a396136_offset_one : A396136Native 1 = 1 := rfl
theorem a396136_two_vertex_boundary : A396136Native 2 = 2 := rfl

end ReducibleFlow.Formal

