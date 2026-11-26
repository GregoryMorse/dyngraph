module
public import FlatMarkedLastConeShellProduct
public import StandaloneEverywhereFlatStrong

@[expose] public section

/-! All terminal FlatStrong cores are counted, including the singleton core.
Actual native FlatStrong and P2 observations supply the two graph factors. -/
namespace ReducibleFlow.Formal
universe u
open Classical
variable {C L P : Type u}

abbrev FlatMarkedLastConeAllCoreShell (C L P : Type u) (portal r : C) (entry : P) :=
  (core : FlatStrongGraph P entry) × FlatMarkedLastConeSavedShell C L P portal r entry core

noncomputable def flatMarkedLastConeAllCoreShellListing
    (cones : FiniteListing C) (limbos : FiniteListing L) (cores : FiniteListing P)
    (portal r : C) (entry : P) : FiniteListing (FlatMarkedLastConeAllCoreShell C L P portal r entry) :=
  sigmaListing (flatStrongGraphListing cores entry)
    (fun core => flatMarkedLastConeSavedShellListing cones limbos cores (portal := portal) (r := r) core)

public theorem lastAllCoreConstantSum {A : Type u} (items : List A) (value : Int) :
    (items.map (fun _ => value)).sum = (items.length : Int) * value := by
  induction items with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Int.natCast_zero,Int.zero_mul]
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,ih,Int.add_mul,Int.one_mul]
    exact Int.add_comm _ _

theorem standalone_valid_header_fmm_P2_ALL_terminal_core_shell_WHOLE_product
    {Other : Type} (cones : FiniteListing C) (limbos : FiniteListing L) (cores : FiniteListing P)
    (portal r : C) (entry : P) (different : portal ≠ r) (k : Nat) (size : cones.elements.length = k + 2)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : Nat → Int) :
    ((flatMarkedLastConeAllCoreShellListing cones limbos cores portal r entry).elements.map (fun code =>
      observe (graphInDegree (sumListing cones (sumListing limbos cores))
        (flatMarkedShellRelation code.2.val.val) (.inl r)))).sum =
      (FlatStrongNumber cores.elements.length : Int) *
        (flatMarkedLimboNative limbos.elements.length cores.elements.length *
          (2 ^ cores.elements.length - (if limbos.elements.length = 0 then 1 else 0)) : Nat) *
        weightedTableObservation (standaloneValidHeaderFMMP2Query (k + 2) cache).1 observe := by
  let graphs := flatStrongGraphListing cores entry
  let shells := fun core : FlatStrongGraph P entry => flatMarkedLastConeSavedShellListing cones limbos cores (portal := portal) (r := r) core
  let weight := fun code : FlatMarkedLastConeAllCoreShell C L P portal r entry =>
    observe (graphInDegree (sumListing cones (sumListing limbos cores)) (flatMarkedShellRelation code.2.val.val) (.inl r))
  let coefficient := (flatMarkedLimboNative limbos.elements.length cores.elements.length *
    (2 ^ cores.elements.length - (if limbos.elements.length = 0 then 1 else 0)) : Nat) *
      weightedTableObservation (standaloneValidHeaderFMMP2Query (k + 2) cache).1 observe
  have nested := weighted_sigma_sum_integer graphs shells weight
  have each := List.map_congr_left (l := graphs.elements)
    (f := fun core => ((shells core).elements.map (fun shell => weight ⟨core,shell⟩)).sum)
    (g := fun _ => coefficient) (fun core _ =>
      standalone_valid_header_fmm_P2_fixed_terminal_shell_WHOLE_product_models cones limbos cores different core k size cache valid observe)
  have cardinality : graphs.elements.length = FlatStrongNumber cores.elements.length :=
    (cardinality_from_listing ⟨graphs⟩ graphs).symm.trans (flat_marked_physical_flat_strong_native_count cores entry)
  exact nested.trans (by rw [each,lastAllCoreConstantSum,cardinality]; exact Int.mul_assoc _ _ _ |>.symm)

theorem standalone_valid_header_fmm_P2_ALL_terminal_core_actual_native_queries
    {Other : Type} (cones : FiniteListing C) (limbos : FiniteListing L) (cores : FiniteListing P)
    (portal r : C) (entry : P) (different : portal ≠ r) (k : Nat) (size : cones.elements.length = k + 2)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (state : StandaloneEverywhereDAGState) (stateValid : StandaloneEverywhereDAGCacheModels state) (observe : Nat → Int) :
    ((flatMarkedLastConeAllCoreShellListing cones limbos cores portal r entry).elements.map (fun code =>
      observe (graphInDegree (sumListing cones (sumListing limbos cores))
        (flatMarkedShellRelation code.2.val.val) (.inl r)))).sum =
      (standaloneEverywhereFlatStrongQuery cores.elements.length state).1 *
        (flatMarkedLimboNative limbos.elements.length cores.elements.length *
          (2 ^ cores.elements.length - (if limbos.elements.length = 0 then 1 else 0)) : Nat) *
        weightedTableObservation (standaloneValidHeaderFMMP2Query (k + 2) cache).1 observe ∧
    StandaloneEverywhereDAGCacheModels (standaloneEverywhereFlatStrongQuery cores.elements.length state).2 ∧
    StandaloneValidHeaderFMMSMCacheModels (standaloneValidHeaderFMMP2Query (k + 2) cache).2 := by
  have flat := standalone_everywhere_flat_strong_query_models cores.elements.length (finite_listing_positive cores entry) state stateValid
  have p2 := standalone_valid_header_fmm_P2_actual_sm3_query_native_observation (k + 2) (by omega) cache valid observe
  rw [flat.1]
  exact ⟨standalone_valid_header_fmm_P2_ALL_terminal_core_shell_WHOLE_product cones limbos cores portal r entry different k size cache valid observe,
    flat.2,p2.2⟩

theorem flat_marked_last_cone_ALL_core_shell_whole_graph_injective
    (first second : FlatMarkedLastConeAllCoreShell C L P portal r entry)
    (same : flatMarkedShellRelation first.2.val.val = flatMarkedShellRelation second.2.val.val) : first = second := by
  have shells := flat_marked_shell_assembly_injective first.2.val.val second.2.val.val same
  have coreSame : first.1 = second.1 :=
    first.2.val.property.symm.trans ((congrArg FlatMarkedShellData.core shells).trans second.2.val.property)
  rcases first with ⟨coreA,shellA⟩
  rcases second with ⟨coreB,shellB⟩
  dsimp only at coreSame shells
  cases coreSame
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext shells)))

end ReducibleFlow.Formal

