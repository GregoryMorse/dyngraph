module
public import GeneralRootReachableNative

@[expose] public section

/-! Exact A396110 positive table, scalar query, name and offset exports. -/
namespace ReducibleFlow.Formal

def A396110NativeTable (bound : Nat) : List Nat := List.ofFn (fun i : Fin bound => A396110Native (i.val + 1))

theorem a396110_native_table_length (bound : Nat) : (A396110NativeTable bound).length = bound := List.length_ofFn

theorem a396110_complete_native_table (bound : Nat) :
    A396110NativeTable bound = List.ofFn (fun i : Fin bound => A396110EntryNumber (i.val + 1)) := by
  apply congrArg List.ofFn
  funext i
  exact a396110_native_export (i.val + 1)

theorem a396110_native_table_getter (bound n : Nat) (frame : n < bound) :
    (A396110NativeTable bound).getD n 0 = A396110EntryNumber (n + 1) := by
  rw [← List.getElem_eq_getD (h := by rw [a396110_native_table_length]; exact frame)]
  simp only [A396110NativeTable, List.getElem_ofFn]
  exact a396110_native_export (n + 1)

theorem a396110_reference_query (n : Nat) (positive : 0 < n) :
    (A396110NativeTable n).getD (n - 1) 0 = A396110Native n := by
  rw [a396110_native_table_getter n (n - 1) (by omega), a396110_native_export]
  exact congrArg A396110EntryNumber (by omega)

/-- The exact reviewed count_labeled_cfgs wrapper has default
single_sink=False, dag=False and loops=False, selecting _itilda directly. -/
def A396110CoreNativeQuery (n : Nat) : Nat := A396110Native n

theorem a396110_core_native_export (n : Nat) : A396110CoreNativeQuery n = A396110EntryNumber n := a396110_native_export n

def oeisGeneralRootedNativeSequence (name : String) (bound : Nat) : Option (List Nat) :=
  if name = "labeled_cfgs" then some (A396110NativeTable bound) else none

theorem a396110_literal_name (bound : Nat) :
    oeisGeneralRootedNativeSequence "labeled_cfgs" bound =
      some (List.ofFn (fun i : Fin bound => A396110EntryNumber (i.val + 1))) := by
  rw [oeisGeneralRootedNativeSequence, ite_eq_left rfl, a396110_complete_native_table]

theorem a396110_empty_export : A396110Native 0 = 1 := rfl
theorem a396110_offset_one : A396110Native 1 = 1 := rfl


end ReducibleFlow.Formal

