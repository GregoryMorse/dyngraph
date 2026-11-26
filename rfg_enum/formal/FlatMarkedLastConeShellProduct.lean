module
public import FlatMarkedP2PhysicalTransport
public import FlatMarkedShellPoolRecurrence
public import AnchorMassVectorAssembly

@[expose] public section

/-! Whole fixed-terminal-core last-shell saved-return product. Independent
P2 cone, limbo and conditional portal bits recover the actual shell BOTH ways. -/
namespace ReducibleFlow.Formal
universe u
open Classical
variable {C L P : Type u}

theorem flatMarkedLastConeTerminalValid (cores : FiniteListing P) {entry : P} (core : FlatStrongGraph P entry) :
    T1T2Collapse core.val entry :=
  (finite_collapse_iff_hu cores.elements cores.complete (core.property.1 entry)).mpr
    (flat_root_hu core.property.2.1)

abbrev FlatMarkedLastConeSavedShell (C L P : Type u) (portal r : C) (entry : P) (core : FlatStrongGraph P entry) :=
  {shell : FlatMarkedFixedCoreShell C L P portal entry entry core //
    Sink shell.val.cone.fst.val.val r ∧ Strong (inducedRelation (flatMarkedShellRelation shell.val) (fun v => v ≠ .inl r))}

abbrev FlatMarkedLastConeSavedFactors (C L P : Type u) (portal r : C) (entry : P) (core : FlatStrongGraph P entry) :=
  FlatMarkedP2SavedConeOn C portal r ×
    (FlatMarkedLimboData L (FlatMarkedCorePool core entry) × FlatMarkedPortalBits L (FlatMarkedCorePool core entry))

noncomputable def flatMarkedLastConeSavedFactorLabels
    (cones : FiniteListing C) (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal r : C} {entry : P} (different : portal ≠ r) (core : FlatStrongGraph P entry) :
    LabelIso (FlatMarkedLastConeSavedFactors C L P portal r entry core)
      (FlatMarkedLastConeSavedShell C L P portal r entry core) := by
  let valid := flatMarkedLastConeTerminalValid cores core
  let base : LabelIso (FlatMarkedShellFactorCode C L (FlatMarkedCorePool core entry) portal)
      (FlatMarkedFixedCoreShell C L P portal entry entry core) :=
    ⟨flatMarkedFactorToFixedShell core valid,flatMarkedFixedShellToFactor core,
      flat_marked_factor_fixed_shell_factor core valid,flat_marked_fixed_shell_factor_fixed_shell core valid⟩
  let allowed := fun factor : FlatMarkedShellFactorCode C L (FlatMarkedCorePool core entry) portal =>
    Sink factor.1.fst.val.val r ∧ ∀ a, OnlyOutputNeighbor factor.1.fst.val.val r a → factor.1.snd.val a
  let shellAllowed := fun shell : FlatMarkedFixedCoreShell C L P portal entry entry core =>
    Sink shell.val.cone.fst.val.val r ∧ Strong (inducedRelation (flatMarkedShellRelation shell.val) (fun v => v ≠ .inl r))
  let restricted := markedSubtypeLabels base allowed shellAllowed (fun factor => by
    constructor
    · rintro ⟨sink,strong⟩
      exact ⟨sink,(flat_marked_last_cone_return_remaining_Strong_iff_forced_shooters cones limbos cores
        (base.forward factor).val different sink).mp strong⟩
    · rintro ⟨sink,shots⟩
      exact ⟨sink,(flat_marked_last_cone_return_remaining_Strong_iff_forced_shooters cones limbos cores
        (base.forward factor).val different sink).mpr shots⟩)
  let grouped : LabelIso (FlatMarkedLastConeSavedFactors C L P portal r entry core)
      {factor : FlatMarkedShellFactorCode C L (FlatMarkedCorePool core entry) portal // allowed factor} :=
    ⟨fun factor => ⟨(factor.1.val,factor.2),factor.1.property⟩,
      fun factor => (⟨factor.val.1,factor.property⟩,factor.val.2),fun _ => rfl,fun _ => rfl⟩
  exact grouped.trans restricted

noncomputable def flatMarkedLastConeSavedFactorListing
    (cones : FiniteListing C) (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal r : C} {entry : P} (core : FlatStrongGraph P entry) :
    FiniteListing (FlatMarkedLastConeSavedFactors C L P portal r entry core) :=
  productListing (flatMarkedP2SavedConePhysicalListing cones portal r)
    (productListing (flatMarkedLimboListing limbos (subtypeListing cores
      (fun p => p = entry ∨ ¬ Reach (deleteVertex core.val entry) entry p)))
      (flatMarkedPortalBitsListing (subtypeListing cores
        (fun p => p = entry ∨ ¬ Reach (deleteVertex core.val entry) entry p))))

noncomputable def flatMarkedLastConeSavedShellListing
    (cones : FiniteListing C) (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal r : C} {entry : P} (core : FlatStrongGraph P entry) :
    FiniteListing (FlatMarkedLastConeSavedShell C L P portal r entry core) :=
  subtypeListing (flatMarkedFixedCoreShellListing cones limbos cores core (flatMarkedLastConeTerminalValid cores core)) _

public theorem lastShellConstantIntSum {A : Type u} (items : List A) (value : Int) :
    (items.map (fun _ => value)).sum = (items.length : Int) * value := by
  induction items with
  | nil => simp only [List.map_nil,List.sum_nil,List.length_nil,Int.natCast_zero,Int.zero_mul]
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,ih,Int.add_mul,Int.one_mul]
    exact Int.add_comm _ _

theorem standalone_valid_header_fmm_P2_fixed_terminal_shell_WHOLE_product_models
    {Other : Type} (cones : FiniteListing C) (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal r : C} {entry : P} (different : portal ≠ r) (core : FlatStrongGraph P entry)
    (k : Nat) (size : cones.elements.length = k + 2)
    (cache : StandaloneValidHeaderFMMSMSharedCache Other) (cacheValid : StandaloneValidHeaderFMMSMCacheModels cache)
    (observe : Nat → Int) :
    ((flatMarkedLastConeSavedShellListing cones limbos cores (portal := portal) (r := r) core).elements.map
      (fun shell => observe (graphInDegree (sumListing cones (sumListing limbos cores))
        (flatMarkedShellRelation shell.val.val) (.inl r)))).sum =
      (flatMarkedLimboNative limbos.elements.length cores.elements.length *
        (2 ^ cores.elements.length - (if limbos.elements.length = 0 then 1 else 0)) : Nat) *
        weightedTableObservation (standaloneValidHeaderFMMP2Query (k + 2) cache).1 observe := by
  let pool := subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex core.val entry) entry p)
  let saved := flatMarkedP2SavedConePhysicalListing cones portal r
  let rest := productListing (flatMarkedLimboListing limbos pool) (flatMarkedPortalBitsListing (L := L) pool)
  let shells := flatMarkedLastConeSavedShellListing cones limbos cores (portal := portal) (r := r) core
  let labels := flatMarkedLastConeSavedFactorLabels cones limbos cores different core
  let coneWeight := fun cone : FlatMarkedP2SavedConeOn C portal r => observe (graphInDegree cones cone.val.fst.val.val r)
  have moved := weighted_sum_relabel_integer (productListing saved rest) shells labels
    (fun factor => coneWeight factor.1)
    (fun shell => observe (graphInDegree (sumListing cones (sumListing limbos cores))
      (flatMarkedShellRelation shell.val.val) (.inl r))) (fun factor =>
        congrArg observe (flat_marked_last_cone_return_FULL_indegree cones limbos cores (labels.forward factor).val.val different).symm)
  have nested := weighted_product_sum_integer saved rest (fun factor => coneWeight factor.1)
  have restCount : rest.elements.length = flatMarkedLimboNative limbos.elements.length cores.elements.length *
      (2 ^ cores.elements.length - (if limbos.elements.length = 0 then 1 else 0)) := by
    rw [← cardinality_from_listing ⟨rest⟩ rest,
      cardinality_product ⟨flatMarkedLimboListing limbos pool⟩ ⟨flatMarkedPortalBitsListing (L := L) pool⟩,
      flat_marked_limbo_general_native_count,flat_marked_portal_bits_size_count,
      flat_marked_terminal_core_pool_size cores core]
  have product : ((productListing saved rest).elements.map (fun factor => coneWeight factor.1)).sum =
      (rest.elements.length : Int) * (saved.elements.map coneWeight).sum := by
    rw [nested]
    have inner := List.map_congr_left (l := saved.elements)
      (f := fun cone => (rest.elements.map (fun _ => coneWeight cone)).sum)
      (g := fun cone => (rest.elements.length : Int) * coneWeight cone)
      (fun cone _ => lastShellConstantIntSum rest.elements (coneWeight cone))
    rw [inner,sum_map_mul_left_integer]
  have native := (standalone_valid_header_fmm_P2_query_WHOLE_arbitrary_physical_cone_count
    cones portal r (Ne.symm different) k size cache cacheValid observe).1
  exact moved.symm.trans (product.trans (by rw [restCount,← native]))

theorem flat_marked_last_cone_saved_factor_whole_graph_injective
    (cones : FiniteListing C) (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal r : C} {entry : P} (different : portal ≠ r) (core : FlatStrongGraph P entry)
    (first second : FlatMarkedLastConeSavedFactors C L P portal r entry core)
    (same : flatMarkedShellRelation
        ((flatMarkedLastConeSavedFactorLabels cones limbos cores different core).forward first).val.val =
      flatMarkedShellRelation
        ((flatMarkedLastConeSavedFactorLabels cones limbos cores different core).forward second).val.val) : first = second := by
  let labels := flatMarkedLastConeSavedFactorLabels cones limbos cores different core
  have recovered : labels.forward first = labels.forward second :=
    Subtype.ext (Subtype.ext (flat_marked_shell_assembly_injective _ _ same))
  exact label_iso_injective labels recovered

end ReducibleFlow.Formal

