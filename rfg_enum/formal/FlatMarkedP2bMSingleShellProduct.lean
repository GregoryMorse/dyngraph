module
public import FlatMarkedP2bMPhysicalTransport
public import FlatMarkedLastConeAllCoreProduct
public import FlatMarkedShellPortalDegree

@[expose] public section

/-! Complete refined singleton last-shell product on arbitrary physical
labels, including ALL terminal cores. Physical FULL T,g,Q are reduced only
at the explicit source interface. -/
namespace ReducibleFlow.Formal
universe u
open Classical
variable {C L P : Type u}

noncomputable def flatMarkedP2bMShellFullKey
    (cones : FiniteListing C) (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal r : C} {entry : P} (data : FlatMarkedShellData C L P portal entry entry) :
    StandaloneValidHeaderFMMP2bMKey :=
  (selectionSize (sumListing cones (sumListing limbos cores)).elements
      (fun v => flatMarkedShellRelation data (.inl portal) v),
    bitValue (decide (flatMarkedShellRelation data (.inl portal) (.inl r))),
    graphInDegree (sumListing cones (sumListing limbos cores)) (flatMarkedShellRelation data) (.inl r))

noncomputable def flatMarkedP2bMShellSourceKey
    (cones : FiniteListing C) (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal r : C} {entry : P} (data : FlatMarkedShellData C L P portal entry entry) :
    StandaloneValidHeaderFMMP2bMKey :=
  flatMarkedP2bMReduceFullKey (flatMarkedP2bMShellFullKey (r := r) cones limbos cores data)

theorem flat_marked_P2bM_single_shell_ALL_physical_FULL_coordinates
    (cones : FiniteListing C) (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal r : C} {entry : P} (different : portal ≠ r)
    (data : FlatMarkedShellData C L P portal entry entry)
    (saved : Sink data.cone.fst.val.val r ∧ ∀ a, OnlyOutputNeighbor data.cone.fst.val.val r a → data.cone.snd.val a) :
    flatMarkedP2bMShellFullKey (r := r) cones limbos cores data =
      flatMarkedP2bMConeFullKey cones portal r ⟨data.cone,saved⟩ := by
  unfold flatMarkedP2bMShellFullKey flatMarkedP2bMConeFullKey
  apply Prod.ext
  · exact flat_marked_shell_actual_portal_degree cones limbos cores data
  · apply Prod.ext
    · rfl
    · exact flat_marked_last_cone_return_FULL_indegree cones limbos cores data different

public theorem singletonMConstantSum {A : Type u} (items : List A) (value : Int) :
    (items.map (fun _ => value)).sum = (items.length : Int)*value := by
  induction items with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Int.natCast_zero,Int.zero_mul]
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,ih,Int.add_mul,Int.one_mul]
    exact Int.add_comm _ _

theorem standalone_valid_header_fmm_P2bM_fixed_terminal_shell_WHOLE_product_models
    {Other : Type} (cones : FiniteListing C) (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal r : C} {entry : P} (different : portal ≠ r) (core : FlatStrongGraph P entry)
    (k : Nat) (size : cones.elements.length = k+2)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    ((flatMarkedLastConeSavedShellListing cones limbos cores (portal := portal) (r := r) core).elements.map
      (fun shell => observe (flatMarkedP2bMShellSourceKey (r := r) cones limbos cores shell.val.val))).sum =
      (flatMarkedLimboNative limbos.elements.length cores.elements.length *
        (2 ^ cores.elements.length - (if limbos.elements.length = 0 then 1 else 0)) : Nat) *
        weightedTableObservation (standaloneValidHeaderFMMP2bMQuery (k+2) cache).1 observe := by
  let pool := subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex core.val entry) entry p)
  let saved := flatMarkedP2SavedConePhysicalListing cones portal r
  let rest := productListing (flatMarkedLimboListing limbos pool) (flatMarkedPortalBitsListing (L := L) pool)
  let shells := flatMarkedLastConeSavedShellListing cones limbos cores (portal := portal) (r := r) core
  let labels := flatMarkedLastConeSavedFactorLabels cones limbos cores different core
  let coneWeight := fun cone : FlatMarkedP2SavedConeOn C portal r => observe (flatMarkedP2bMConeSourceKey cones portal r cone)
  have moved := weighted_sum_relabel_integer (productListing saved rest) shells labels
    (fun factor => coneWeight factor.1)
    (fun shell => observe (flatMarkedP2bMShellSourceKey (r := r) cones limbos cores shell.val.val)) (fun factor => by
      have full := flat_marked_P2bM_single_shell_ALL_physical_FULL_coordinates cones limbos cores different
        (labels.forward factor).val.val ⟨factor.1.property.1,factor.1.property.2⟩
      exact congrArg observe (congrArg flatMarkedP2bMReduceFullKey full).symm)
  have nested := weighted_product_sum_integer saved rest (fun factor => coneWeight factor.1)
  have restCount : rest.elements.length = flatMarkedLimboNative limbos.elements.length cores.elements.length *
      (2 ^ cores.elements.length - (if limbos.elements.length = 0 then 1 else 0)) := by
    rw [← cardinality_from_listing ⟨rest⟩ rest,
      cardinality_product ⟨flatMarkedLimboListing limbos pool⟩ ⟨flatMarkedPortalBitsListing (L := L) pool⟩,
      flat_marked_limbo_general_native_count,flat_marked_portal_bits_size_count,
      flat_marked_terminal_core_pool_size cores core]
  have product : ((productListing saved rest).elements.map (fun factor => coneWeight factor.1)).sum =
      (rest.elements.length : Int)*(saved.elements.map coneWeight).sum := by
    rw [nested]
    have inner := List.map_congr_left (l := saved.elements)
      (f := fun cone => (rest.elements.map (fun _ => coneWeight cone)).sum)
      (g := fun cone => (rest.elements.length : Int)*coneWeight cone)
      (fun cone _ => singletonMConstantSum rest.elements (coneWeight cone))
    rw [inner,sum_map_mul_left_integer]
  have native := (standalone_valid_header_fmm_P2bM_query_WHOLE_arbitrary_physical_cone_count
    cones portal r (Ne.symm different) k size cache valid observe).1
  exact moved.symm.trans (product.trans (by rw [restCount,← native]))

theorem standalone_valid_header_fmm_P2bM_ALL_terminal_core_shell_WHOLE_product
    {Other : Type} (cones : FiniteListing C) (limbos : FiniteListing L) (cores : FiniteListing P)
    (portal r : C) (entry : P) (different : portal ≠ r) (k : Nat) (size : cones.elements.length = k+2)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (valid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : StandaloneValidHeaderFMMP2bMKey → Int) :
    ((flatMarkedLastConeAllCoreShellListing cones limbos cores portal r entry).elements.map (fun code =>
      observe (flatMarkedP2bMShellSourceKey (r := r) cones limbos cores code.2.val.val))).sum =
      (FlatStrongNumber cores.elements.length : Int) *
        (flatMarkedLimboNative limbos.elements.length cores.elements.length *
          (2 ^ cores.elements.length - (if limbos.elements.length = 0 then 1 else 0)) : Nat) *
        weightedTableObservation (standaloneValidHeaderFMMP2bMQuery (k+2) cache).1 observe := by
  let graphs := flatStrongGraphListing cores entry
  let shells := fun core : FlatStrongGraph P entry => flatMarkedLastConeSavedShellListing cones limbos cores (portal := portal) (r := r) core
  let weight := fun code : FlatMarkedLastConeAllCoreShell C L P portal r entry =>
    observe (flatMarkedP2bMShellSourceKey (r := r) cones limbos cores code.2.val.val)
  let coefficient := (flatMarkedLimboNative limbos.elements.length cores.elements.length *
    (2 ^ cores.elements.length - (if limbos.elements.length = 0 then 1 else 0)) : Nat) *
      weightedTableObservation (standaloneValidHeaderFMMP2bMQuery (k+2) cache).1 observe
  have nested := weighted_sigma_sum_integer graphs shells weight
  have each := List.map_congr_left (l := graphs.elements)
    (f := fun core => ((shells core).elements.map (fun shell => weight ⟨core,shell⟩)).sum)
    (g := fun _ => coefficient) (fun core _ =>
      standalone_valid_header_fmm_P2bM_fixed_terminal_shell_WHOLE_product_models cones limbos cores different core k size cache valid observe)
  have cardinality : graphs.elements.length = FlatStrongNumber cores.elements.length :=
    (cardinality_from_listing ⟨graphs⟩ graphs).symm.trans (flat_marked_physical_flat_strong_native_count cores entry)
  exact nested.trans (by rw [each,singletonMConstantSum,cardinality]; exact Int.mul_assoc _ _ _ |>.symm)

end ReducibleFlow.Formal

