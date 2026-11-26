module
public import StandaloneValidHeaderFMMExclusionProduct

@[expose] public section

/-! The literal c=2 entry exclusion is retained. Its actual shell program
vanishes for every nonempty shape because the innermost shooter pool is
empty or negative; this is a whole-family argument, not a prefix test. -/
namespace ReducibleFlow.Formal
universe u

theorem flat_marked_positive_limbo_empty_pool (gamma : Nat) (positive : 0 < gamma) :
    flatMarkedLimboNative gamma 0 = 0 := by
  have empty : ∀ data : FlatMarkedLimboData (Fin gamma) (Fin 0), False := by
    intro data
    obtain ⟨source, atSource, _⟩ := dag_source_reaches (finListing gamma)
      data.1.property (⟨0, positive⟩ : Fin gamma)
    obtain ⟨row, _⟩ := data.2.2.property source atSource
    exact Nat.not_lt_zero row.val row.isLt
  have counted := flat_marked_limbo_general_native_count (finListing gamma) (finListing 0)
  simp only [fin_listing_length] at counted
  exact counted.symm.trans (cardinality_empty _ empty)

theorem flat_marked_empty_pool_shell_native (coneSize gamma : Nat) :
    flatMarkedFixedCoreShellNative coneSize gamma 0 = 0 := by
  classical
  by_cases empty : gamma = 0
  · simp [flatMarkedFixedCoreShellNative, empty]
  · have positive : 0 < gamma := by omega
    simp [flatMarkedFixedCoreShellNative, flat_marked_positive_limbo_empty_pool gamma positive]

theorem standalone_valid_header_fmm_zero_pool_source_factor (c sufg : Nat) (delta : Int)
    (skip : Bool) (cell : (Nat × Nat) × Nat)
    (zeroPool : (c : Int) + (sufg : Int) + delta = 0) :
    standaloneValidHeaderFMMShellFactor c delta skip sufg cell = 0 := by
  unfold standaloneValidHeaderFMMShellFactor
  rw [zeroPool]
  simp only [Int.lt_irrefl, ite_false, Int.toNat_zero]
  classical
  by_cases empty : cell.1.2 = 0
  · simp [empty]
  · have positive : 0 < cell.1.2 := by omega
    rw [flat_marked_positive_limbo_empty_pool cell.1.2 positive]
    simp

theorem standalone_valid_header_fmm_nonpositive_initial_pool_zero
    (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (c : Nat) (delta : Int)
    (skip : Bool) (nonpositive : (c : Int) + delta ≤ 0) :
    standaloneValidHeaderFMMShellSource kg c delta skip = 0 := by
  have cellsNonempty : kg.zipIdx.reverse ≠ [] := by
    intro empty
    have zipped := List.reverse_eq_nil_iff.mp empty
    have same := congrArg (List.map Prod.fst) zipped
    rw [List.zipIdx_map_fst] at same
    exact nonempty same
  unfold standaloneValidHeaderFMMShellSource
  cases cells : kg.zipIdx.reverse with
  | nil => exact False.elim (cellsNonempty cells)
  | cons cell rest =>
    classical
    by_cases negative : (c : Int) + delta < 0
    · simp only [standaloneValidHeaderFMMShellLoop, Int.natCast_zero, Int.add_zero,
        ite_eq_left negative]
    · have zeroPool : (c : Int) + (0 : Nat) + delta = 0 := by omega
      have factor := standalone_valid_header_fmm_zero_pool_source_factor c 0 delta skip cell zeroPool
      simp only [standaloneValidHeaderFMMShellLoop, Int.natCast_zero, Int.add_zero,
        ite_eq_right negative, factor, Nat.mul_zero, ite_true]

theorem standalone_valid_header_fmm_c2_entry_exclusion_zero
    (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (j : Nat) (skip : Bool) :
    standaloneValidHeaderFMMShellSource kg 2 (-2 - (j : Int)) skip = 0 := by
  exact standalone_valid_header_fmm_nonpositive_initial_pool_zero kg nonempty 2
    (-2 - (j : Int)) skip (by omega)

theorem standalone_valid_header_fmm_c2_entry_exclusion_query_zero
    (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (j : Nat) (skip : Bool)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (standaloneValidHeaderFMMShellQuery kg 2 (-2 - (j : Int)) skip state).1 = 0 ∧
      StandaloneValidHeaderFMMSSDCacheModels
        (standaloneValidHeaderFMMShellQuery kg 2 (-2 - (j : Int)) skip state).2 := by
  have query := standalone_valid_header_fmm_shell_query_models kg 2 (-2 - (j : Int)) skip state valid
  rw [standalone_valid_header_fmm_c2_entry_exclusion_zero kg nonempty j skip] at query
  exact query

theorem flat_marked_WHOLE_full_terminal_exclusion_empty
    (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop)
    (terminalLabels : ∀ v, forbidden v → FlatMarkedTerminalFrameLabel kg allocation.tag v)
    (allTerminal : selectionSize vertices.elements forbidden = c)
    (terminal : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).Terminal) :
    finiteCardinality ⟨subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation)
      (fun code => (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).terminal code = terminal ∧
        (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).avoids code)⟩ = 0 := by
  rw [← standalone_valid_header_fmm_excluded_source_WHOLE_terminal_count kg c positive vertices h allocation
    forbidden terminalLabels terminal, allTerminal]
  exact standalone_valid_header_fmm_nonpositive_initial_pool_zero kg nonempty c (-(c : Int)) false (by omega)

theorem flat_marked_actual_code_full_terminal_rows_not_all_off
    (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop)
    (terminalLabels : ∀ v, forbidden v → FlatMarkedTerminalFrameLabel kg allocation.tag v)
    (allTerminal : selectionSize vertices.elements forbidden = c)
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) :
    ¬ (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).avoids code := by
  intro allOff
  let frame := flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden
  let listing := subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation)
    (fun item => frame.terminal item = frame.terminal code ∧ frame.avoids item)
  have nonzero := finite_listing_positive listing
    (⟨code, rfl, allOff⟩ : {item // frame.terminal item = frame.terminal code ∧ frame.avoids item})
  have zero := flat_marked_WHOLE_full_terminal_exclusion_empty kg nonempty c positive vertices h allocation
    forbidden terminalLabels allTerminal (frame.terminal code)
  rw [cardinality_from_listing ⟨listing⟩ listing] at zero
  omega

end ReducibleFlow.Formal

