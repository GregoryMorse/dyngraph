module
public import StandaloneValidHeaderFMMATable

@[expose] public section

/-! Literal written-key support of cone-degree and A dictionaries. Bounds are
proved from actual SSD rows and literal shape populations, not assumed from
native coefficients or checked on a finite prefix. -/
namespace ReducibleFlow.Formal

theorem standalone_valid_header_fmm_cone_degree_rows_support (m : Nat)
    (child : StandaloneEverywhereDAGTable) (childBounds : ∀ entry ∈ child, entry.1.1 < m)
    (table : FiniteWeightedTable Nat) (bounds : ∀ entry ∈ table, entry.1 ≤ m) :
    ∀ entry ∈ standaloneValidHeaderFMMConeDegreeRows m child table, entry.1 ≤ m := by
  induction child generalizing table with
  | nil => exact bounds
  | cons head rest ih =>
    have small := childBounds head List.mem_cons_self
    have later := fun entry member => childBounds entry (List.mem_cons.mpr (Or.inr member))
    have first := weighted_table_insert_preserves_key_property
      (head.1.1, head.2 * ((1 : Nat) <<< (m - head.1.2 - 1) : Int)) table (fun key => key ≤ m)
      (by omega) bounds
    have second := weighted_table_insert_preserves_key_property
      (head.1.1 + 1, head.2 * ((1 : Nat) <<< (m - head.1.2 - 1) : Int)) _ (fun key => key ≤ m)
      (by omega) first
    exact ih later _ second

theorem standalone_valid_header_fmm_cone_degree_query_support (m : Nat) (positive : 0 < m)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    ∀ entry ∈ (standaloneValidHeaderFMMConeDegreeQuery m state).1, entry.1 ≤ m := by
  by_cases one : m = 1
  · subst m
    intro entry member
    have same := List.mem_singleton.mp member
    subst entry
    exact Nat.le_refl _
  · simp only [standaloneValidHeaderFMMConeDegreeQuery, ite_eq_right one]
    exact standalone_valid_header_fmm_cone_degree_rows_support m _
      (fun entry member => (standalone_valid_header_fmm_ssd_nonsingleton_strict_bounds m (by omega) state valid entry member).1)
      [] (fun entry member => by cases member)

theorem standalone_valid_header_fmm_A_merge_support (n base : Nat) (child table : FiniteWeightedTable Nat)
    (childBounds : ∀ entry ∈ child, entry.1 < n) (bounds : ∀ entry ∈ table, entry.1 < n) :
    ∀ entry ∈ standaloneValidHeaderFMMAMerge base child table, entry.1 < n := by
  induction child generalizing table with
  | nil => exact bounds
  | cons head rest ih =>
    exact ih _ (fun entry member => childBounds entry (List.mem_cons.mpr (Or.inr member)))
      (weighted_table_insert_preserves_key_property (head.1, (base : Int) * head.2) table (fun key => key < n)
        (childBounds head List.mem_cons_self) bounds)

theorem standalone_valid_header_fmm_A_row_query_support (n : Nat) (shape : List (Nat × Nat) × Nat)
    (legal : FlatMarkedLiteralShape n shape.1 shape.2) (table : FiniteWeightedTable Nat)
    (bounds : ∀ entry ∈ table, entry.1 < n) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    ∀ entry ∈ (standaloneValidHeaderFMMARowQuery n shape table state).1, entry.1 < n := by
  rcases shape with ⟨kg, c⟩
  cases kg with
  | nil => exact False.elim (legal.1 rfl)
  | cons pair rest =>
    rcases pair with ⟨k, g⟩
    have positive := legal.2.1
    have population := legal.2.2
    simp only [List.map_cons, List.sum_cons] at population
    have coneBound : 1 + k < n := by omega
    have core := standalone_everywhere_flat_strong_query_models c positive state.dag valid.1
    have coreState : StandaloneValidHeaderFMMSSDCacheModels
        ⟨(standaloneEverywhereFlatStrongQuery c state.dag).2, state.ssd⟩ := ⟨core.2, valid.2⟩
    have shell := standalone_valid_header_fmm_shell_query_models ((k, g) :: rest) c 0 true _ coreState
    have cone := standalone_valid_header_fmm_cone_degree_query_support (1 + k) (by omega)
      (standaloneValidHeaderFMMShellQuery ((k, g) :: rest) c 0 true
        ⟨(standaloneEverywhereFlatStrongQuery c state.dag).2, state.ssd⟩).2 shell.2
    exact standalone_valid_header_fmm_A_merge_support n _ _ table
      (fun entry member => Nat.lt_of_le_of_lt (cone entry member) coneBound) bounds

theorem standalone_valid_header_fmm_A_rows_query_support (n : Nat) (shapes : List (List (Nat × Nat) × Nat))
    (legal : ∀ shape ∈ shapes, FlatMarkedLiteralShape n shape.1 shape.2)
    (table : FiniteWeightedTable Nat) (bounds : ∀ entry ∈ table, entry.1 < n)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    ∀ entry ∈ (standaloneValidHeaderFMMARowsQuery n shapes table state).1, entry.1 < n := by
  induction shapes generalizing table state with
  | nil => exact bounds
  | cons shape rest ih =>
    have row := standalone_valid_header_fmm_A_row_query_models n shape (legal shape List.mem_cons_self) table state valid 0
    have rowBounds := standalone_valid_header_fmm_A_row_query_support n shape
      (legal shape List.mem_cons_self) table bounds state valid
    exact ih (fun next member => legal next (List.mem_cons.mpr (Or.inr member))) _ rowBounds _ row.2

theorem standalone_valid_header_fmm_A_query_support (s : Nat) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    ∀ entry ∈ (standaloneValidHeaderFMMAQuery s state).1, entry.1 < s + 2 :=
  standalone_valid_header_fmm_A_rows_query_support (s + 2) (flatMarkedShapes (s + 2))
    (fun shape member => (flat_marked_shapes_mem_iff _ _ _).mp member) []
    (fun entry member => by cases member) state valid

end ReducibleFlow.Formal

