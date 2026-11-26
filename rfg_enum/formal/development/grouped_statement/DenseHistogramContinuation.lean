module
/- Recover the actual native child key under arbitrary continuations. -/
public import DenseHistogramTransferPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

theorem dense_refined_classes_clip cap histogram :
    denseRefinedClasses cap (denseDegreeClip cap histogram)=denseRefinedClasses cap histogram := by
  have rows :
      (layerEscapeClassListing cap).elements.map (fun tag =>
        (layerEscapeTagBefore tag,denseDegreeClip cap histogram (layerEscapeTagBefore tag)))=
      (layerEscapeClassListing cap).elements.map (fun tag =>
        (layerEscapeTagBefore tag,histogram (layerEscapeTagBefore tag))) := by
    apply congrArg (fun mapper => (layerEscapeClassListing cap).elements.map mapper)
    funext tag
    have within : (layerEscapeTagBefore tag).fst≤cap := Nat.le_of_lt_succ tag.fst.isLt
    simp only [denseDegreeClip,ite_eq_left within]
  exact congrArg (List.filter (fun entry => entry.snd != 0)) rows

/-- A canonical child key is recovered EXACTLY, not just up to histogram
or isomorphism. Consequently an arbitrary old lookup may inspect the
actual sparse child key without invalidating the representation transport. -/
theorem dense_canonical_key_recover cap (key : LayerRefinedProductionClassKey) :
    (denseRefinedClasses cap
        (layerRefinedProductionClassHistogram (layerRefinedProductionCanonicalClassKey cap key).fst),
      (layerRefinedProductionCanonicalClassKey cap key).snd)=
      layerRefinedProductionCanonicalClassKey cap key := by
  apply Prod.ext
  · change denseRefinedClasses cap
      (layerRefinedProductionClassHistogram (layerRefinedProductionCanonicalClasses cap key.fst))=
        layerRefinedProductionCanonicalClasses cap key.fst
    rw [dense_refined_canonical_histogram,dense_refined_classes_clip]
    rfl
  · rfl

/-- Both original degree restrictions and both physical cohorts, under
the unchanged native validity guard and an arbitrary full observation. -/
theorem dense_fixed_refined_histogram {C : Type u} (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus width cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (observe : DensePopulation → Int) :
    let cap := width-layerRefinedProductionCacheRemaining cones cache
    let jointCap := cap+max summary.previousTargets summary.olderTargets
    let childCap := layerRefinedProductionFixedChildCap cones width cache chosen fresh pickedReturn
    denseTwoCohortMass cap jointCap childCap summary.previousTargets summary.olderTargets
      summary.previousReturn summary.olderReturn cache.previousPhysical
      (layerRefinedProductionClassHistogram cache.olderPhysical) observe=
        populationFixedRefinedClassMass cones width cache chosen fresh pickedReturn summary
          (fun outcome => observe (layerRefinedProductionInterpretClassKey outcome)) := by
  dsimp only
  unfold populationFixedRefinedClassMass
  exact dense_two_cohort_mass_native _ _ _ _ _ _ _ _ _ valid.positive valid.unique valid.degreeBound observe

/-- Complete operator equality for arbitrary native sparse-key
continuations. Decoding is proof-side only: the histogram recurrence can
instead pass the direct histogram to its actual child cache. -/
theorem dense_fixed_refined_continuation {C : Type u} (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus width cache)
    (chosen : C → Bool) (fresh : Nat) (pickedReturn : Bool)
    (summary : LayerPlainRegimeSummary) (observe : LayerRefinedProductionClassKey → Int) :
    let cap := width-layerRefinedProductionCacheRemaining cones cache
    let jointCap := cap+max summary.previousTargets summary.olderTargets
    let childCap := layerRefinedProductionFixedChildCap cones width cache chosen fresh pickedReturn
    denseTwoCohortMass cap jointCap childCap summary.previousTargets summary.olderTargets
      summary.previousReturn summary.olderReturn cache.previousPhysical
      (layerRefinedProductionClassHistogram cache.olderPhysical)
      (fun output => observe (denseRefinedClasses childCap output.fst,output.snd))=
        populationFixedRefinedClassMass cones width cache chosen fresh pickedReturn summary observe := by
  dsimp only
  rw [dense_fixed_refined_histogram cones focus width cache valid]
  unfold populationFixedRefinedClassMass
  apply congrArg (populationRefinedClassMass summary.previousTargets summary.previousReturn _)
  funext first
  apply congrArg (populationRefinedClassMass summary.olderTargets summary.olderReturn _)
  funext second
  exact congrArg observe (dense_canonical_key_recover _ _)

end ReducibleFlow.Statement
