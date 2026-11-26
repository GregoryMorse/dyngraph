module
public import RobinsonStrongNative

@[expose] public section

/-! Exact prerequisite scalar, positive table, offset and manuscript
total-header exports. The actual _strong_labeled helper is now identified
with the full pre-existing total-strong cardinality at every order. -/
namespace ReducibleFlow.Formal

def A003030NativeTable (bound : Nat) : List Nat := List.ofFn (fun i : Fin bound => A003030Native (i.val + 1))

theorem a003030_native_table_length (bound : Nat) : (A003030NativeTable bound).length = bound := List.length_ofFn

theorem a003030_complete_native_table (bound : Nat) :
    A003030NativeTable bound = List.ofFn (fun i : Fin bound => StrongSimpleNumber (i.val + 1)) := by
  apply congrArg List.ofFn
  funext i
  exact a003030_native_export (i.val + 1)

theorem a003030_native_table_getter (bound n : Nat) (frame : n < bound) :
    (A003030NativeTable bound).getD n 0 = StrongSimpleNumber (n + 1) := by
  rw [← List.getElem_eq_getD (h := by rw [a003030_native_table_length]; exact frame)]
  simp only [A003030NativeTable, List.getElem_ofFn]
  exact a003030_native_export (n + 1)

theorem a003030_reference_query (n : Nat) (positive : 0 < n) :
    (A003030NativeTable n).getD (n - 1) 0 = A003030Native n := by
  rw [a003030_native_table_getter n (n - 1) (by omega), a003030_native_export]
  exact congrArg StrongSimpleNumber (by omega)

/-- The reviewed _strong_labeled(n) helper is the signed Robinson evaluator
followed by exact natural extraction; its base branches are both1. -/
def A003030CoreNativeQuery (n : Nat) : Nat := A003030Native n

theorem a003030_core_native_export (n : Nat) : A003030CoreNativeQuery n = StrongSimpleNumber n := a003030_native_export n

theorem a003030_header_distribution_total_native (n : Nat) :
    ((finListing (n + 1)).elements.map (fun j => HeaderDistribution n j.val)).sum = A003030CoreNativeQuery n := by
  rw [a003030_core_native_export]
  exact header_distribution_total_mass n

theorem a003030_empty_export : A003030Native 0 = 1 := rfl
theorem a003030_offset_one : A003030Native 1 = 1 := rfl
theorem a003030_two_vertex_boundary : A003030Native 2 = 1 := rfl

end ReducibleFlow.Formal

