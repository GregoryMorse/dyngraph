module
public import FlatMarkedRecursiveRowAvoidance
public import StandaloneValidHeaderFMMShellQueries

@[expose] public section

/-! Actual signed/reverse shell execution for terminal-label exclusions.
The pool budget is derived from the physical allocation, never assumed from
source correctness. Fixed-terminal WHOLE fibers bind the cached source query. -/
namespace ReducibleFlow.Formal
universe u

theorem flat_marked_terminal_forbidden_budget (kg : List (Nat × Nat)) (c : Nat)
    (positive : 0 < c) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop)
    (terminal : ∀ v, forbidden v → FlatMarkedTerminalFrameLabel kg allocation.tag v) :
    selectionSize vertices.elements forbidden ≤ c := by
  induction kg generalizing V with
  | nil =>
    have size := flat_marked_terminal_allocation_population vertices h c positive allocation
    have split := selection_size_complement vertices.elements forbidden
    omega
  | cons pair rest ih =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    change FlatMarkedRootAllocation vertices h (1 :: k :: g :: remaining) at allocation
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
    have childTerminal : ∀ p, forbidden p.val → FlatMarkedTerminalFrameLabel rest tailAllocation.tag p := by
      intro p bad
      change (allocation.tag p.val).map (fun n => n - 3) = none ∨
        (allocation.tag p.val).map (fun n => n - 3) = some (3 * rest.length)
      rcases terminal p.val bad with empty | last
      · rw [empty]; exact Or.inl rfl
      · rw [last]; right
        simp only [List.length_cons, Nat.mul_add, Nat.mul_one, Option.map_some]
        rfl
    have bound := ih cores entry tailAllocation (fun p => forbidden p.val) childTerminal
    rw [flat_marked_terminal_forbidden_child_count vertices allocation.tag rest forbidden terminal] at bound
    exact bound

theorem standalone_valid_header_fmm_excluded_signed_pool (c excluded sufg : Nat)
    (bounded : excluded ≤ c) :
    ¬ (c : Int) + (sufg : Int) + -(excluded : Int) < 0 ∧
      ((c : Int) + (sufg : Int) + -(excluded : Int)).toNat = c + sufg - excluded := by
  omega

theorem standalone_valid_header_fmm_excluded_shell_factor (c excluded sufg : Nat)
    (bounded : excluded ≤ c) (skip : Bool) (cell : (Nat × Nat) × Nat) :
    standaloneValidHeaderFMMShellFactor c (-(excluded : Int)) skip sufg cell =
      standaloneValidHeaderFMMShellFactor (c - excluded) 0 skip sufg cell := by
  have coordinates : (c : Int) + (sufg : Int) + -(excluded : Int) =
      ((c - excluded : Nat) : Int) + (sufg : Int) + 0 := by omega
  unfold standaloneValidHeaderFMMShellFactor
  rw [coordinates]

theorem standalone_valid_header_fmm_excluded_shell_product
    (cells : List ((Nat × Nat) × Nat)) (c excluded : Nat) (bounded : excluded ≤ c)
    (skip : Bool) (sufg : Nat) :
    standaloneValidHeaderFMMShellProduct cells c (-(excluded : Int)) skip sufg =
      standaloneValidHeaderFMMShellProduct cells (c - excluded) 0 skip sufg := by
  induction cells generalizing sufg with
  | nil => rfl
  | cons cell rest ih =>
    rw [standaloneValidHeaderFMMShellProduct, standaloneValidHeaderFMMShellProduct,
      standalone_valid_header_fmm_excluded_shell_factor c excluded sufg bounded skip cell, ih]

theorem standalone_valid_header_fmm_excluded_reverse_native (kg : List (Nat × Nat))
    (c excluded : Nat) (bounded : excluded ≤ c) :
    standaloneValidHeaderFMMUnrefinedProduct kg.reverse (c - excluded) 0 =
      flatMarkedRecursiveAvoidanceNative kg c excluded := by
  induction kg with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨k, g⟩
    rw [List.reverse_cons, standalone_valid_header_fmm_unrefined_append]
    simp only [standaloneValidHeaderFMMUnrefinedProduct, List.map_reverse, List.sum_reverse,
      Nat.zero_add, Nat.mul_one, flatMarkedRecursiveAvoidanceNative]
    have budget : c - excluded + (rest.map Prod.snd).sum = c + (rest.map Prod.snd).sum - excluded := by
      omega
    rw [budget, ih]

theorem standalone_valid_header_fmm_excluded_source_native (kg : List (Nat × Nat))
    (c excluded : Nat) (bounded : excluded ≤ c) :
    standaloneValidHeaderFMMShellSource kg c (-(excluded : Int)) false =
      flatMarkedRecursiveAvoidanceNative kg c excluded := by
  unfold standaloneValidHeaderFMMShellSource
  rw [standalone_valid_header_fmm_shell_loop_exact, Nat.one_mul,
    standalone_valid_header_fmm_excluded_shell_product _ c excluded bounded false 0,
    standalone_valid_header_fmm_shell_product_unshifted, List.map_reverse, List.zipIdx_map_fst]
  exact standalone_valid_header_fmm_excluded_reverse_native kg c excluded bounded

theorem standalone_valid_header_fmm_excluded_source_WHOLE_terminal_count
    (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop)
    (terminalLabels : ∀ v, forbidden v → FlatMarkedTerminalFrameLabel kg allocation.tag v)
    (terminal : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).Terminal) :
    standaloneValidHeaderFMMShellSource kg c (-(selectionSize vertices.elements forbidden : Int)) false =
    finiteCardinality ⟨subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation)
      (fun code => (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).terminal code = terminal ∧
        (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).avoids code)⟩ := by
  rw [standalone_valid_header_fmm_excluded_source_native kg c _
    (flat_marked_terminal_forbidden_budget kg c positive vertices h allocation forbidden terminalLabels),
    flat_marked_recursive_row_avoidance_WHOLE_terminal_fiber kg c positive vertices h allocation
      forbidden terminalLabels terminal]

theorem standalone_valid_header_fmm_excluded_query_WHOLE_terminal_count
    (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (forbidden : V → Prop)
    (terminalLabels : ∀ v, forbidden v → FlatMarkedTerminalFrameLabel kg allocation.tag v)
    (terminal : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).Terminal)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (standaloneValidHeaderFMMShellQuery kg c (-(selectionSize vertices.elements forbidden : Int)) false state).1 =
    finiteCardinality ⟨subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation)
      (fun code => (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).terminal code = terminal ∧
        (flatMarkedRecursiveRowAvoidance kg c vertices h allocation forbidden).avoids code)⟩ ∧
    StandaloneValidHeaderFMMSSDCacheModels
      (standaloneValidHeaderFMMShellQuery kg c (-(selectionSize vertices.elements forbidden : Int)) false state).2 := by
  have queried := standalone_valid_header_fmm_shell_query_models kg c
    (-(selectionSize vertices.elements forbidden : Int)) false state valid
  rw [standalone_valid_header_fmm_excluded_source_WHOLE_terminal_count kg c positive vertices h allocation
    forbidden terminalLabels terminal] at queried
  exact queried

theorem standalone_valid_header_fmm_return_selected_query_WHOLE_terminal_count
    (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (E : V → V → Prop) (r : V) (sink : Sink E r) (selected : FlatMarkedOnlyRBits E r)
    (returnTerminal : FlatMarkedTerminalFrameLabel kg allocation.tag r)
    (selectedTerminal : ∀ a, selected a → FlatMarkedTerminalFrameLabel kg allocation.tag a.val)
    (terminal : (flatMarkedRecursiveRowAvoidance kg c vertices h allocation
      (FlatMarkedReturnSelectedForbidden E r selected)).Terminal)
    (state : StandaloneValidHeaderFMMSSDState) (valid : StandaloneValidHeaderFMMSSDCacheModels state) :
    (standaloneValidHeaderFMMShellQuery kg c
      (-1 - (selectionSize (subtypeListing vertices (OnlyOutputNeighbor E r)).elements selected : Int)) false state).1 =
    finiteCardinality ⟨subtypeListing (flatMarkedRecursiveCodeListing kg c vertices h allocation)
      (fun code => (flatMarkedRecursiveRowAvoidance kg c vertices h allocation
          (FlatMarkedReturnSelectedForbidden E r selected)).terminal code = terminal ∧
        (flatMarkedRecursiveRowAvoidance kg c vertices h allocation
          (FlatMarkedReturnSelectedForbidden E r selected)).avoids code)⟩ ∧
    StandaloneValidHeaderFMMSSDCacheModels (standaloneValidHeaderFMMShellQuery kg c
      (-1 - (selectionSize (subtypeListing vertices (OnlyOutputNeighbor E r)).elements selected : Int)) false state).2 := by
  have terminalLabels : ∀ v, FlatMarkedReturnSelectedForbidden E r selected v →
      FlatMarkedTerminalFrameLabel kg allocation.tag v := by
    rintro v (same | ⟨a, same, picked⟩)
    · exact same.symm ▸ returnTerminal
    · exact same ▸ selectedTerminal a picked
  have queried := standalone_valid_header_fmm_excluded_query_WHOLE_terminal_count kg c positive
    vertices h allocation (FlatMarkedReturnSelectedForbidden E r selected) terminalLabels terminal state valid
  rw [flat_marked_return_selected_forbidden_size vertices E r sink selected] at queried
  have coordinates : -((1 + selectionSize (subtypeListing vertices (OnlyOutputNeighbor E r)).elements selected : Nat) : Int) =
      -1 - (selectionSize (subtypeListing vertices (OnlyOutputNeighbor E r)).elements selected : Int) := by omega
  rw [coordinates] at queried
  exact queried

end ReducibleFlow.Formal

