module
public import StandaloneValidHeaderFMMFactors
public import StandaloneValidHeaderFMMShellLoop

@[expose] public section

/-! Actual source-ordered SSD/DAG queries inside _fmm_shellprod. Pool rejection
and the skip-first-cone branch occur before queries, and the early-zero branch
occurs after the written cone/Y calls. Every projected cache history is retained. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderFMMShellFactorQuery (c : Nat) (delta : Int) (skipcone0 : Bool)
    (sufg : Nat) (cell : (Nat × Nat) × Nat) (state : StandaloneValidHeaderFMMSSDState) :
    Nat × StandaloneValidHeaderFMMSSDState :=
  let p := (c : Int) + (sufg : Int) + delta
  if p < 0 then (0, state) else
    let cone := if skipcone0 = true ∧ cell.2 = 0 then (1, state) else
      standaloneValidHeaderFMMConeQuery (1 + cell.1.1) state
    let y := standaloneValidHeaderFMMYQuery cell.1.2 p.toNat cone.2
    (cone.1.toNat * y.1.toNat * (((1 : Nat) <<< p.toNat) - (if cell.1.2 = 0 then 1 else 0)), y.2)

theorem standalone_valid_header_fmm_shell_factor_query_models (c : Nat) (delta : Int) (skipcone0 : Bool)
    (sufg : Nat) (cell : (Nat × Nat) × Nat) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (standaloneValidHeaderFMMShellFactorQuery c delta skipcone0 sufg cell state).1 =
      standaloneValidHeaderFMMShellFactor c delta skipcone0 sufg cell ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMShellFactorQuery c delta skipcone0 sufg cell state).2 := by
  by_cases negative : (c : Int) + (sufg : Int) + delta < 0
  · simp only [standaloneValidHeaderFMMShellFactorQuery, standaloneValidHeaderFMMShellFactor,
      ite_eq_left negative]
    exact ⟨True.intro, valid⟩
  · by_cases skip : skipcone0 = true ∧ cell.2 = 0
    · have y := standalone_valid_header_fmm_y_query_models cell.1.2
        ((c : Int) + (sufg : Int) + delta).toNat state valid
      simp only [standaloneValidHeaderFMMShellFactorQuery, standaloneValidHeaderFMMShellFactor,
        ite_eq_right negative, ite_eq_left skip]
      constructor
      · rw [y.1, Int.toNat_natCast]
        rfl
      · exact y.2
    · have cone := standalone_valid_header_fmm_cone_query_models (1 + cell.1.1) (by omega) state valid
      have y := standalone_valid_header_fmm_y_query_models cell.1.2
        ((c : Int) + (sufg : Int) + delta).toNat
        (standaloneValidHeaderFMMConeQuery (1 + cell.1.1) state).2 cone.2
      simp only [standaloneValidHeaderFMMShellFactorQuery, standaloneValidHeaderFMMShellFactor,
        ite_eq_right negative, ite_eq_right skip]
      constructor
      · rw [y.1, Int.toNat_natCast, cone.1]
      · exact y.2

def standaloneValidHeaderFMMShellLoopQuery : List ((Nat × Nat) × Nat) → Nat → Int → Bool →
    Nat → Nat → StandaloneValidHeaderFMMSSDState → Nat × StandaloneValidHeaderFMMSSDState
  | [], _, _, _, _, w, state => (w, state)
  | cell :: rest, c, delta, skipcone0, sufg, w, state =>
      let p := (c : Int) + (sufg : Int) + delta
      if p < 0 then (0, state) else
        let factor := standaloneValidHeaderFMMShellFactorQuery c delta skipcone0 sufg cell state
        let next := w * factor.1
        if next = 0 then (0, factor.2) else
          standaloneValidHeaderFMMShellLoopQuery rest c delta skipcone0 (sufg + cell.1.2) next factor.2

theorem standalone_valid_header_fmm_shell_loop_query_models (cells : List ((Nat × Nat) × Nat))
    (c : Nat) (delta : Int) (skipcone0 : Bool) (sufg w : Nat)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (standaloneValidHeaderFMMShellLoopQuery cells c delta skipcone0 sufg w state).1 =
      standaloneValidHeaderFMMShellLoop cells c delta skipcone0 sufg w ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMShellLoopQuery cells c delta skipcone0 sufg w state).2 := by
  induction cells generalizing sufg w state with
  | nil => exact ⟨rfl, valid⟩
  | cons cell rest ih =>
    by_cases negative : (c : Int) + (sufg : Int) + delta < 0
    · simp only [standaloneValidHeaderFMMShellLoopQuery, standaloneValidHeaderFMMShellLoop,
        ite_eq_left negative]
      exact ⟨True.intro, valid⟩
    · have factor := standalone_valid_header_fmm_shell_factor_query_models c delta skipcone0 sufg cell state valid
      simp only [standaloneValidHeaderFMMShellLoopQuery, standaloneValidHeaderFMMShellLoop,
        ite_eq_right negative]
      by_cases zero : w * (standaloneValidHeaderFMMShellFactorQuery c delta skipcone0 sufg cell state).1 = 0
      · have nativeZero : w * standaloneValidHeaderFMMShellFactor c delta skipcone0 sufg cell = 0 := by
          rw [← factor.1]; exact zero
        simp only [ite_eq_left zero, ite_eq_left nativeZero]
        exact ⟨True.intro, factor.2⟩
      · have nativeNonzero : ¬ w * standaloneValidHeaderFMMShellFactor c delta skipcone0 sufg cell = 0 := by
          rw [← factor.1]; exact zero
        simp only [ite_eq_right zero, ite_eq_right nativeNonzero]
        have later := ih (sufg + cell.1.2)
          (w * (standaloneValidHeaderFMMShellFactorQuery c delta skipcone0 sufg cell state).1)
          (standaloneValidHeaderFMMShellFactorQuery c delta skipcone0 sufg cell state).2 factor.2
        exact ⟨later.1.trans (by rw [factor.1]), later.2⟩

def standaloneValidHeaderFMMShellQuery (kg : List (Nat × Nat)) (c : Nat) (delta : Int)
    (skipcone0 : Bool) (state : StandaloneValidHeaderFMMSSDState) :
    Nat × StandaloneValidHeaderFMMSSDState :=
  standaloneValidHeaderFMMShellLoopQuery kg.zipIdx.reverse c delta skipcone0 0 1 state

theorem standalone_valid_header_fmm_shell_query_models (kg : List (Nat × Nat)) (c : Nat) (delta : Int)
    (skipcone0 : Bool) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (standaloneValidHeaderFMMShellQuery kg c delta skipcone0 state).1 =
      standaloneValidHeaderFMMShellSource kg c delta skipcone0 ∧
    StandaloneValidHeaderFMMSSDCacheModels (standaloneValidHeaderFMMShellQuery kg c delta skipcone0 state).2 :=
  standalone_valid_header_fmm_shell_loop_query_models kg.zipIdx.reverse c delta skipcone0 0 1 state valid

theorem standalone_valid_header_fmm_shell_query_native (kg : List (Nat × Nat)) (c : Nat)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    FlatStrongNumber c * (standaloneValidHeaderFMMShellQuery kg c 0 false state).1 =
      flatMarkedRecursiveNativeProduct kg c := by
  rw [(standalone_valid_header_fmm_shell_query_models kg c 0 false state valid).1]
  exact standalone_valid_header_fmm_shell_source_native kg c

def standaloneValidHeaderFMMMarkedRowQuery (n : Nat) (shape : List (Nat × Nat) × Nat)
    (state : StandaloneValidHeaderFMMSSDState) : Nat × StandaloneValidHeaderFMMSSDState :=
  let labels := (flatMarkedLabelsNative (n - 2) (flatMarkedLabelGroups shape.1 shape.2)).getD 0
  let core := standaloneEverywhereFlatStrongQuery shape.2 state.dag
  let shells := standaloneValidHeaderFMMShellQuery shape.1 shape.2 0 false ⟨core.2, state.ssd⟩
  (labels * core.1.toNat * shells.1, shells.2)

theorem standalone_valid_header_fmm_marked_row_query_models (n : Nat)
    (shape : List (Nat × Nat) × Nat) (legal : FlatMarkedLiteralShape n shape.1 shape.2)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (standaloneValidHeaderFMMMarkedRowQuery n shape state).1 =
      numericSequentialMultinomial (n - 2) (flatMarkedLabelGroups shape.1 shape.2) *
        flatMarkedRecursiveNativeProduct shape.1 shape.2 ∧
    StandaloneValidHeaderFMMSSDCacheModels (standaloneValidHeaderFMMMarkedRowQuery n shape state).2 := by
  have core := standalone_everywhere_flat_strong_query_models shape.2 legal.2.1 state.dag valid.1
  have coreState : StandaloneValidHeaderFMMSSDCacheModels
      ⟨(standaloneEverywhereFlatStrongQuery shape.2 state.dag).2, state.ssd⟩ := ⟨core.2, valid.2⟩
  have shell := standalone_valid_header_fmm_shell_query_models shape.1 shape.2 0 false _ coreState
  have labels : flatMarkedLabelsNative (n - 2) (flatMarkedLabelGroups shape.1 shape.2) =
      some (numericSequentialMultinomial (n - 2) (flatMarkedLabelGroups shape.1 shape.2)) := by
    unfold flatMarkedLabelsNative
    rw [flat_marked_labels_loop_exact _ _ _ (flat_marked_label_groups_budget _ _ _ legal), Nat.one_mul]
  unfold standaloneValidHeaderFMMMarkedRowQuery
  dsimp only
  constructor
  · rw [labels, core.1, Int.toNat_natCast, shell.1]
    simp only [Option.getD_some, Nat.mul_assoc, standalone_valid_header_fmm_shell_source_native]
  · exact shell.2

def standaloneValidHeaderFMMMarkedRowsQuery (n : Nat) : List (List (Nat × Nat) × Nat) → Nat →
    StandaloneValidHeaderFMMSSDState → Nat × StandaloneValidHeaderFMMSSDState
  | [], total, state => (total, state)
  | shape :: rest, total, state =>
      let row := standaloneValidHeaderFMMMarkedRowQuery n shape state
      standaloneValidHeaderFMMMarkedRowsQuery n rest (total + row.1) row.2

theorem standalone_valid_header_fmm_marked_rows_query_models (n : Nat)
    (shapes : List (List (Nat × Nat) × Nat))
    (legal : ∀ shape ∈ shapes, FlatMarkedLiteralShape n shape.1 shape.2)
    (total : Nat) (state : StandaloneValidHeaderFMMSSDState)
    (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (standaloneValidHeaderFMMMarkedRowsQuery n shapes total state).1 = total +
      (shapes.map (fun shape => numericSequentialMultinomial (n - 2) (flatMarkedLabelGroups shape.1 shape.2) *
        flatMarkedRecursiveNativeProduct shape.1 shape.2)).sum ∧
    StandaloneValidHeaderFMMSSDCacheModels (standaloneValidHeaderFMMMarkedRowsQuery n shapes total state).2 := by
  induction shapes generalizing total state with
  | nil => exact ⟨(Nat.add_zero _).symm, valid⟩
  | cons shape rest ih =>
    have row := standalone_valid_header_fmm_marked_row_query_models n shape
      (legal shape List.mem_cons_self) state valid
    have later := ih (fun next member => legal next (List.mem_cons.mpr (Or.inr member)))
      (total + (standaloneValidHeaderFMMMarkedRowQuery n shape state).1)
      (standaloneValidHeaderFMMMarkedRowQuery n shape state).2 row.2
    constructor
    · change (standaloneValidHeaderFMMMarkedRowsQuery n rest
        (total + (standaloneValidHeaderFMMMarkedRowQuery n shape state).1)
        (standaloneValidHeaderFMMMarkedRowQuery n shape state).2).1 = _
      rw [later.1, row.1]
      simp only [List.map_cons, List.sum_cons, Nat.add_assoc]
    · exact later.2

def standaloneValidHeaderFMMMarkedQuery (n : Nat) (state : StandaloneValidHeaderFMMSSDState) :
    Nat × StandaloneValidHeaderFMMSSDState :=
  standaloneValidHeaderFMMMarkedRowsQuery n (flatMarkedShapes n) 0 state

theorem standalone_valid_header_fmm_marked_query_models (n : Nat)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (standaloneValidHeaderFMMMarkedQuery n state).1 = flatMarkedWholeShapeNative n ∧
    StandaloneValidHeaderFMMSSDCacheModels (standaloneValidHeaderFMMMarkedQuery n state).2 := by
  have rows := standalone_valid_header_fmm_marked_rows_query_models n (flatMarkedShapes n)
    (fun shape member => (flat_marked_shapes_mem_iff n shape.1 shape.2).mp member) 0 state valid
  exact ⟨by simpa only [Nat.zero_add, standaloneValidHeaderFMMMarkedQuery, flatMarkedWholeShapeNative] using rows.1, rows.2⟩

theorem standalone_valid_header_fmm_marked_query_WHOLE_original_count {V : Type u}
    (vertices : FiniteListing V) {h x : V} (different : x ≠ h)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (standaloneValidHeaderFMMMarkedQuery vertices.elements.length state).1 =
      finiteCardinality ⟨flatMarkedWholeValidGraphListing vertices h x⟩ := by
  rw [(standalone_valid_header_fmm_marked_query_models _ state valid).1]
  exact (flat_marked_WHOLE_original_native_shape_sum vertices different).symm

theorem standalone_valid_header_fmm_marked_query_zero (state : StandaloneValidHeaderFMMSSDState) :
    standaloneValidHeaderFMMMarkedQuery 0 state = (0, state) := by
  simp [standaloneValidHeaderFMMMarkedQuery, flatMarkedShapes, flatMarkedShapeTails, standaloneValidHeaderFMMMarkedRowsQuery]

theorem standalone_valid_header_fmm_marked_query_one (state : StandaloneValidHeaderFMMSSDState) :
    standaloneValidHeaderFMMMarkedQuery 1 state = (0, state) := by
  simp [standaloneValidHeaderFMMMarkedQuery, flatMarkedShapes, flatMarkedShapeTails, standaloneValidHeaderFMMMarkedRowsQuery]

end ReducibleFlow.Formal

