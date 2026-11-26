module
/- Exact representation bridges; no restriction on bin population sizes. -/
public import DenseRefinedStateModels
public import LayerRefinedProductionCacheValidity

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

/-- Erase list order and zero-bin storage, retaining every bin count. -/
def denseRefinedEncode {C : Type u} (cache : LayerRefinedProductionCacheData C) :
    DenseRefinedCache C where
  previousCones := cache.previousCones
  olderCones := cache.olderCones
  previousPhysical := cache.previousPhysical
  olderPhysical := layerRefinedProductionClassHistogram cache.olderPhysical
  unplacedPhysical := cache.unplacedPhysical
  returnStatus := cache.returnStatus

/-- A proof-side canonical sparse representative. Its alphabet bounds
degrees only, and all positive natural bin counts are copied verbatim. -/
def denseRefinedClasses (cap : Nat) (histogram : (Nat×Bool) → Nat) :
    LayerRefinedProductionClasses :=
  ((layerEscapeClassListing cap).elements.map (fun tag =>
    (layerEscapeTagBefore tag,histogram (layerEscapeTagBefore tag)))).filter (fun entry => entry.snd != 0)

theorem dense_refined_classes_positive cap histogram :
    LayerRefinedProductionClassesPositive (denseRefinedClasses cap histogram) :=
  layer_refined_production_drop_zero_positive _

theorem dense_refined_classes_unique cap histogram :
    LayerRefinedProductionClassesUnique (denseRefinedClasses cap histogram) := by
  apply List.Pairwise.filter
  apply List.Pairwise.map _ _ (layerEscapeClassListing cap).nodup
  intro first second different same
  exact different (layer_refined_escape_tag_injective first second same)

theorem dense_refined_classes_entry cap histogram entry
    (member : entry ∈ denseRefinedClasses cap histogram) :
    entry.snd=histogram entry.fst ∧ entry.fst.fst≤cap ∧ 0<entry.snd := by
  obtain ⟨tag,_,same⟩ := List.mem_map.mp (List.mem_filter.mp member).1
  have nonzero := (List.mem_filter.mp member).2
  subst entry
  refine ⟨rfl,Nat.le_of_lt_succ tag.fst.isLt,?_⟩
  have nonzero' : histogram (layerEscapeTagBefore tag)≠0 := by simpa using nonzero
  omega

theorem dense_refined_classes_histogram_any cap histogram :
    layerRefinedProductionClassHistogram (denseRefinedClasses cap histogram)=denseDegreeClip cap histogram := by
  change layerRefinedProductionClassHistogram (layerRefinedProductionDropZeroClasses
    ((layerEscapeClassListing cap).elements.map (fun tag =>
      (layerEscapeTagBefore tag,histogram (layerEscapeTagBefore tag)))))=denseDegreeClip cap histogram
  rw [layer_refined_production_drop_zero_histogram]
  funext output
  by_cases within : output.fst≤cap
  · rw [denseDegreeClip,ite_eq_left within]
    let chosen : LayerEscapeClass cap := (⟨output.fst,Nat.lt_succ_of_le within⟩,output.snd)
    have chosenOutput : layerEscapeTagBefore chosen=output := rfl
    unfold layerRefinedProductionClassHistogram
    rw [List.map_map]
    simp only [Function.comp_def]
    have terms : ∀ tag : LayerEscapeClass cap,
        (if layerEscapeTagBefore tag=output then histogram (layerEscapeTagBefore tag) else 0)=
          if tag=chosen then histogram output else 0 := by
      intro tag
      by_cases same : tag=chosen
      · rw [same,chosenOutput,ite_eq_left rfl,ite_eq_left rfl]
      · have different : layerEscapeTagBefore tag≠output := fun equal =>
          same (layer_refined_escape_tag_injective tag chosen (equal.trans chosenOutput.symm))
        rw [ite_eq_right different,ite_eq_right same]
    rw [funext terms]
    exact sum_map_single_weight (layerEscapeClassListing cap).nodup chosen
      ((layerEscapeClassListing cap).complete chosen) _
  · have outside : cap<output.fst := by omega
    rw [denseDegreeClip,ite_eq_right within]
    apply layer_refined_production_histogram_above_bound _ cap _ output outside
    intro entry member
    obtain ⟨tag,_,same⟩ := List.mem_map.mp member
    subst entry
    exact Nat.le_of_lt_succ tag.fst.isLt

theorem dense_degree_clip_supported cap histogram :
    DenseDegreeSupport cap (denseDegreeClip cap histogram) := by
  intro tag outside
  simp only [denseDegreeClip,ite_eq_right (Nat.not_le_of_gt outside)]

theorem dense_degree_clip_identity cap histogram (bounded : DenseDegreeSupport cap histogram) :
    denseDegreeClip cap histogram=histogram := by
  funext tag
  by_cases within : tag.fst≤cap
  · exact ite_eq_left within
  · exact (ite_eq_right within).trans (bounded tag (Nat.lt_of_not_ge within)).symm

theorem dense_degree_clip_composition first second histogram :
    denseDegreeClip first (denseDegreeClip second histogram)=denseDegreeClip (min first second) histogram := by
  funext tag
  simp only [denseDegreeClip,Nat.le_min]
  split <;> split <;> simp_all

/-- A large bin is legal under every degree cap. This boundary fact is
deliberately independent of any width/population comparison. -/
theorem dense_degree_support_unbounded_population cap population :
    DenseDegreeSupport cap (fun tag => if tag=(0,false) then population else 0) := by
  intro tag outside
  have different : tag≠(0,false) := by
    intro same
    subst tag
    simp at outside
  exact ite_eq_right different

theorem dense_refined_classes_histogram cap histogram (bounded : DenseDegreeSupport cap histogram) :
    layerRefinedProductionClassHistogram (denseRefinedClasses cap histogram)=histogram :=
  (dense_refined_classes_histogram_any cap histogram).trans (dense_degree_clip_identity cap histogram bounded)

/-- This exact identity includes out-of-support rows, not only valid states
or positive-weight emissions. Native list canonicalization is degree clipping. -/
theorem dense_refined_canonical_histogram cap classes :
    layerRefinedProductionClassHistogram (layerRefinedProductionCanonicalClasses cap classes)=
      denseDegreeClip cap (layerRefinedProductionClassHistogram classes) :=
  dense_refined_classes_histogram_any cap (layerRefinedProductionClassHistogram classes)

/-- Both native canonicalization stages collapse to one degree restriction
at the smaller cap; no positivity or valid-emission premise is required. -/
theorem dense_refined_double_canonical_histogram first second classes :
    layerRefinedProductionClassHistogram
        (layerRefinedProductionCanonicalClasses first (layerRefinedProductionCanonicalClasses second classes))=
      denseDegreeClip (min first second) (layerRefinedProductionClassHistogram classes) := by
  rw [dense_refined_canonical_histogram,dense_refined_canonical_histogram,dense_degree_clip_composition]

private theorem dense_native_sum (items : List Nat) :
    @List.sum Nat Nat.instAddCommMonoid.toAdd Nat.instAddCommMonoid.toZero items=
      @List.sum Nat instAddNat Zero.ofOfNat0 items := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.sum_cons,ih]

theorem dense_refined_plain_counts cap classes
    (bounded : LayerRefinedProductionClassesBounded classes cap) positive :
    densePlainCounts cap (layerRefinedProductionClassHistogram classes) positive=
      layerRefinedProductionPlainCounts classes positive := by
  unfold densePlainCounts layerRefinedProductionPlainCounts
  rw [listing_sum (layerEscapeClassListing cap)]
  rw [dense_native_sum]
  convert (layer_refined_production_class_weighted_histogram_sum cap classes bounded
    (fun tag => if (tag.fst != 0)=positive then 1 else 0)).symm using 1
  simp only [layerEscapeTagBefore]
  exact dense_native_sum _

theorem dense_refined_plain_encode {C : Type u} (width : Nat)
    (cache : LayerRefinedProductionCacheData C)
    (bounded : LayerRefinedProductionClassesBounded cache.olderPhysical width) :
    denseRefinedPlain width (denseRefinedEncode cache)=layerRefinedProductionCachePlain cache := by
  have counts : densePlainCounts width (layerRefinedProductionClassHistogram cache.olderPhysical)=
      layerRefinedProductionPlainCounts cache.olderPhysical :=
    funext (dense_refined_plain_counts width cache.olderPhysical bounded)
  cases cache
  simp only [denseRefinedPlain,denseRefinedEncode,layerRefinedProductionCachePlain] at counts ⊢
  rw [counts]

theorem dense_refined_encode_valid {C : Type u} (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus width cache) :
    DenseRefinedValid cones focus width (denseRefinedEncode cache) := by
  have bounded := layer_refined_production_classes_bound_mono _ _ width valid.degreeBound (Nat.sub_le _ _)
  have plain := dense_refined_plain_encode width cache bounded
  have remaining : denseRefinedRemaining cones width (denseRefinedEncode cache)=
      layerRefinedProductionCacheRemaining cones cache := by
    unfold denseRefinedRemaining layerRefinedProductionCacheRemaining
    rw [plain]
  constructor
  · rw [plain]
    exact valid.plain
  · intro tag positive shot
    obtain ⟨entry,member,same,mass⟩ :=
      (layer_refined_production_histogram_positive_iff cache.olderPhysical tag).mp positive
    exact valid.returnSupport entry member mass ((congrArg Prod.snd same).trans shot)
  · rw [remaining]
    exact valid.remainingBound
  · rw [remaining]
    exact layer_refined_production_histogram_above_bound cache.olderPhysical _ valid.degreeBound

/-- Canonical sparse realization used only by the native proof bridge.
There is no choice of an arbitrary graph or counting function. -/
def denseRefinedDecode {C : Type u} (width : Nat) (cache : DenseRefinedCache C) :
    LayerRefinedProductionCacheData C where
  previousCones := cache.previousCones
  olderCones := cache.olderCones
  previousPhysical := cache.previousPhysical
  olderPhysical := denseRefinedClasses width cache.olderPhysical
  unplacedPhysical := cache.unplacedPhysical
  returnStatus := cache.returnStatus

theorem dense_refined_encode_decode {C : Type u} (width : Nat) (cache : DenseRefinedCache C)
    (bounded : DenseDegreeSupport width cache.olderPhysical) :
    denseRefinedEncode (denseRefinedDecode width cache)=cache := by
  cases cache
  simp only [denseRefinedEncode,denseRefinedDecode]
  rw [dense_refined_classes_histogram width _ bounded]

theorem dense_refined_decode_encode_classes {C : Type u} (width : Nat)
    (cache : LayerRefinedProductionCacheData C) :
    (denseRefinedDecode width (denseRefinedEncode cache)).olderPhysical=
      layerRefinedProductionCanonicalClasses width cache.olderPhysical := rfl

theorem dense_refined_plain_decode {C : Type u} (width : Nat) (cache : DenseRefinedCache C)
    (bounded : DenseDegreeSupport width cache.olderPhysical) :
    layerRefinedProductionCachePlain (denseRefinedDecode width cache)=denseRefinedPlain width cache := by
  have counts := dense_refined_plain_encode width (denseRefinedDecode width cache) (by
    intro entry member
    exact (dense_refined_classes_entry width cache.olderPhysical entry member).2.1)
  rw [dense_refined_encode_decode width cache bounded] at counts
  exact counts.symm

theorem dense_refined_decode_valid {C : Type u} (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (cache : DenseRefinedCache C)
    (valid : DenseRefinedValid cones focus width cache) :
    LayerRefinedProductionCacheValid cones focus width (denseRefinedDecode width cache) := by
  have bounded : DenseDegreeSupport width cache.olderPhysical := by
    intro tag outside
    exact valid.degreeBound tag (lt_of_le_of_lt (Nat.sub_le _ _) outside)
  have plain := dense_refined_plain_decode width cache bounded
  have remaining : layerRefinedProductionCacheRemaining cones (denseRefinedDecode width cache)=
      denseRefinedRemaining cones width cache := by
    unfold layerRefinedProductionCacheRemaining denseRefinedRemaining
    rw [plain]
  constructor
  · rw [plain]
    exact valid.plain
  · exact dense_refined_classes_positive _ _
  · exact dense_refined_classes_unique _ _
  · intro entry member positive shot
    have value := (dense_refined_classes_entry width cache.olderPhysical entry member).1
    change cache.returnStatus=2
    apply valid.returnSupport entry.fst
    · rw [←value]
      exact positive
    · exact shot
  · rw [remaining]
    exact valid.remainingBound
  · rw [remaining]
    intro entry member
    have data := dense_refined_classes_entry width cache.olderPhysical entry member
    by_contra outside
    have zero := valid.degreeBound entry.fst (Nat.lt_of_not_ge outside)
    rw [←data.1] at zero
    omega

/-- Every direct valid histogram has a valid native realization, and every
valid native state maps to a direct valid histogram. Thus the new state
space is the exact representation quotient, not a restricted population. -/
theorem dense_refined_valid_realization {C : Type u} (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (cache : DenseRefinedCache C) :
    DenseRefinedValid cones focus width cache ↔
      ∃ native : LayerRefinedProductionCacheData C,
        LayerRefinedProductionCacheValid cones focus width native ∧ denseRefinedEncode native=cache := by
  constructor
  · intro valid
    refine ⟨denseRefinedDecode width cache,dense_refined_decode_valid cones focus width cache valid,?_⟩
    apply dense_refined_encode_decode
    intro tag outside
    exact valid.degreeBound tag (lt_of_le_of_lt (Nat.sub_le _ _) outside)
  · rintro ⟨native,valid,same⟩
    rw [←same]
    exact dense_refined_encode_valid cones focus width native valid

theorem dense_refined_next_encode {C : Type u} (cache : LayerRefinedProductionCacheData C)
    (chosen : C → Bool) fresh classes pickedReturn :
    denseRefinedEncode (layerRefinedProductionCacheNext cache chosen fresh classes pickedReturn)=
      denseRefinedNext (denseRefinedEncode cache) chosen fresh
        (layerRefinedProductionClassHistogram classes) pickedReturn := rfl

theorem dense_refined_root_encode (C : Type u) physical returnPresent :
    denseRefinedEncode (layerRefinedProductionRootCache C physical returnPresent)=
      denseRefinedRoot C physical returnPresent := rfl

end ReducibleFlow.Statement
