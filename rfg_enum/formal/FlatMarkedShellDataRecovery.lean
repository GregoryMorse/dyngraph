module
public import FlatMarkedShellExtraction

@[expose] public section

/-! Reverse physical component maps and EVERY independent shell data cell. -/
namespace ReducibleFlow.Formal
universe u
variable {C L P : Type u}

noncomputable def flatMarkedShellConeLabels (limbos : FiniteListing L)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus) :
    LabelIso C {v // DominatorCone (flatMarkedShellRelation data) (.inr (.inr entry)) (.inl portal) v} where
  forward c := ⟨.inl c, (flat_marked_shell_cone_region_recovery limbos data _).mpr ⟨c, rfl⟩⟩
  backward v := Classical.choose ((flat_marked_shell_cone_region_recovery limbos data v.val).mp v.property)
  left_inverse c := Sum.inl.inj (Classical.choose_spec
    ((flat_marked_shell_cone_region_recovery limbos data (.inl c)).mp
      ((flat_marked_shell_cone_region_recovery limbos data _).mpr ⟨c, rfl⟩))).symm
  right_inverse v := Subtype.ext (Classical.choose_spec
    ((flat_marked_shell_cone_region_recovery limbos data v.val).mp v.property)).symm

noncomputable def flatMarkedShellLimboLabels (limbos : FiniteListing L)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus) :
    LabelIso L {v // FlatMarkedLimboRegion (flatMarkedShellRelation data) (.inr (.inr entry)) (.inl portal) v} where
  forward l := ⟨.inr (.inl l), (flat_marked_shell_limbo_region_recovery limbos data _).mpr ⟨l, rfl⟩⟩
  backward v := Classical.choose ((flat_marked_shell_limbo_region_recovery limbos data v.val).mp v.property)
  left_inverse l := Sum.inl.inj (Sum.inr.inj (Classical.choose_spec
    ((flat_marked_shell_limbo_region_recovery limbos data (.inr (.inl l))).mp
      ((flat_marked_shell_limbo_region_recovery limbos data _).mpr ⟨l, rfl⟩))).symm)
  right_inverse v := Subtype.ext (Classical.choose_spec
    ((flat_marked_shell_limbo_region_recovery limbos data v.val).mp v.property)).symm

noncomputable def flatMarkedShellCoreLabels {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) :
    LabelIso P {v // DeletedSCC (flatMarkedShellRelation data) (.inl portal) (.inr (.inr entry)) v} where
  forward p := ⟨.inr (.inr p), (flat_marked_shell_core_region_recovery data _).mpr ⟨p, rfl⟩⟩
  backward v := Classical.choose ((flat_marked_shell_core_region_recovery data v.val).mp v.property)
  left_inverse p := Sum.inr.inj (Sum.inr.inj (Classical.choose_spec
    ((flat_marked_shell_core_region_recovery data (.inr (.inr p))).mp
      ((flat_marked_shell_core_region_recovery data _).mpr ⟨p, rfl⟩))).symm)
  right_inverse v := Subtype.ext (Classical.choose_spec
    ((flat_marked_shell_core_region_recovery data v.val).mp v.property)).symm

noncomputable def flatMarkedShellReextraction (cones : FiniteListing C)
    (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus) :=
  flatMarkedActualShellData (sumListing cones (sumListing limbos cores))
    (flat_marked_shell_assembly_strong cones limbos data)
    (flat_marked_shell_assembly_flat data) (flat_marked_shell_assembly_loopless data)
    (flat_marked_shell_actual_focus cones limbos data)
    (flat_marked_shell_next_focus_valid cones limbos cores data)

theorem flat_marked_shell_reextraction_all_cells (cones : FiniteListing C)
    (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus)
    :
    let recovered := flatMarkedShellReextraction cones limbos cores data
    let cone := flatMarkedShellConeLabels limbos data
    let limbo := flatMarkedShellLimboLabels limbos data
    let core := flatMarkedShellCoreLabels data
    (fun a b => recovered.cone.fst.val.val (cone.forward a) (cone.forward b)) = data.cone.fst.val.val ∧
    (fun a => recovered.cone.snd.val (cone.forward a)) = data.cone.snd.val ∧
    (fun l k => recovered.limbo.fst.val (limbo.forward l) (limbo.forward k)) = data.limbo.fst.val ∧
    (fun l => recovered.limbo.snd.fst.val (limbo.forward l)) = data.limbo.snd.fst.val ∧
    (fun p q => recovered.core.val (core.forward p) (core.forward q)) = data.core.val ∧
    (fun p => recovered.portalHits (core.forward p)) = data.portalHits ∧
    (fun p l => recovered.limbo.snd.snd.val (core.forward p) (limbo.forward l)) = data.limbo.snd.snd.val := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_, rfl⟩
  · funext a
    change (focus = focus ∧ data.cone.snd.val a) = data.cone.snd.val a
    exact propext ⟨And.right, fun hit => ⟨rfl, hit⟩⟩
  · funext l
    change (portal = portal ∧ data.limbo.snd.fst.val l) = data.limbo.snd.fst.val l
    exact propext ⟨And.right, fun hit => ⟨rfl, hit⟩⟩
  · funext p
    change (portal = portal ∧ data.portalHits p) = data.portalHits p
    exact propext ⟨And.right, fun hit => ⟨rfl, hit⟩⟩

theorem flat_marked_shell_assembly_injective {portal : C} {entry focus : P}
    (first second : FlatMarkedShellData C L P portal entry focus)
    (same : flatMarkedShellRelation first = flatMarkedShellRelation second) : first = second := by
  rcases first with ⟨⟨⟨⟨coneA, acyclicA⟩, sourceA⟩, ⟨shotA, coverA⟩⟩,
    ⟨⟨limboA, limboAcyclicA⟩, ⟨⟨limboShotA, limboCoverA⟩, ⟨matrixA, columnsA⟩⟩⟩,
    ⟨coreA, coreProofA⟩, validA, hitsA, portalSupportA, limboSupportA, portalCoverA⟩
  rcases second with ⟨⟨⟨⟨coneB, acyclicB⟩, sourceB⟩, ⟨shotB, coverB⟩⟩,
    ⟨⟨limboB, limboAcyclicB⟩, ⟨⟨limboShotB, limboCoverB⟩, ⟨matrixB, columnsB⟩⟩⟩,
    ⟨coreB, coreProofB⟩, validB, hitsB, portalSupportB, limboSupportB, portalCoverB⟩
  have coneEq : coneA = coneB := by
    funext a b
    exact congrArg (fun E => E (.inl a) (.inl b)) same
  have limboEq : limboA = limboB := by
    funext l k
    exact congrArg (fun E => E (.inr (.inl l)) (.inr (.inl k))) same
  have coreEq : coreA = coreB := by
    funext p q
    exact congrArg (fun E => E (.inr (.inr p)) (.inr (.inr q))) same
  have matrixEq : matrixA = matrixB := by
    funext p l
    exact congrArg (fun E => E (.inr (.inr p)) (.inr (.inl l))) same
  have shotEq : shotA = shotB := by
    funext c
    have cell := congrArg (fun E => E (.inl c) (.inr (.inr focus))) same
    change (focus = focus ∧ shotA c) = (focus = focus ∧ shotB c) at cell
    simpa only [eq_self, true_and] using cell
  have limboShotEq : limboShotA = limboShotB := by
    funext l
    have cell := congrArg (fun E => E (.inr (.inl l)) (.inl portal)) same
    change (portal = portal ∧ limboShotA l) = (portal = portal ∧ limboShotB l) at cell
    simpa only [eq_self, true_and] using cell
  have hitsEq : hitsA = hitsB := by
    funext p
    have cell := congrArg (fun E => E (.inr (.inr p)) (.inl portal)) same
    change (portal = portal ∧ hitsA p) = (portal = portal ∧ hitsB p) at cell
    simpa only [eq_self, true_and] using cell
  cases coneEq; cases limboEq; cases coreEq; cases matrixEq
  cases shotEq; cases limboShotEq; cases hitsEq
  rfl

end ReducibleFlow.Formal

