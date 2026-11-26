module
/- Converse transport for arbitrary native sparse-cache continuations. -/
public import DenseHistogramFuelPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

def denseBudgetDecode {C : Type u} (cones : FiniteListing C) (width : Nat) (cache : DenseRefinedCache C) :
    LayerRefinedProductionCacheData C :=
  denseRefinedDecode (width-denseRefinedRemaining cones width cache) cache

def denseNativeLift {C : Type u} (cones : FiniteListing C) (width : Nat) (lookup : RefinedRawLookup C) :
    DenseRefinedLookup C := fun cache => lookup (denseBudgetDecode cones width cache)

theorem dense_budget_remaining {C : Type u} (cones : FiniteListing C) width (cache : DenseRefinedCache C) :
    layerRefinedProductionCacheRemaining cones (denseBudgetDecode cones width cache)=
      denseRefinedRemaining cones width cache := rfl

theorem dense_budget_decode_valid {C : Type u} (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (cache : DenseRefinedCache C)
    (valid : DenseRefinedValid cones focus width cache) :
    LayerRefinedProductionCacheValid cones focus width (denseBudgetDecode cones width cache) := by
  let cap := width-denseRefinedRemaining cones width cache
  have encoded : denseRefinedEncode (denseBudgetDecode cones width cache)=cache :=
    dense_refined_encode_decode cap cache valid.degreeBound
  have bounded : LayerRefinedProductionClassesBounded
      (denseBudgetDecode cones width cache).olderPhysical width := by
    intro entry member
    exact Nat.le_trans (dense_refined_classes_entry cap cache.olderPhysical entry member).2.1 (Nat.sub_le _ _)
  have plain := dense_refined_plain_encode width (denseBudgetDecode cones width cache) bounded
  rw [encoded] at plain
  constructor
  · rw [←plain]
    exact valid.plain
  · exact dense_refined_classes_positive _ _
  · exact dense_refined_classes_unique _ _
  · intro entry member mass shot
    have count := (dense_refined_classes_entry cap cache.olderPhysical entry member).1
    change cache.returnStatus=2
    apply valid.returnSupport entry.fst
    · rw [←count]
      exact mass
    · exact shot
  · rw [dense_budget_remaining]
    exact valid.remainingBound
  · change LayerRefinedProductionClassesBounded (denseRefinedClasses cap cache.olderPhysical) cap
    intro entry member
    exact (dense_refined_classes_entry cap cache.olderPhysical entry member).2.1

theorem dense_refined_classes_zero cap : denseRefinedClasses cap (fun _ => 0)=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro entry member
  obtain ⟨tag,_,same⟩ := List.mem_map.mp member
  subst entry
  simp

/-- Budget decoding reproduces the actual fixed child cap independently
of the emitted histogram. It is not an arbitrary representative choice. -/
theorem dense_budget_next {C : Type u} (cones : FiniteListing C) width
    (cache : LayerRefinedProductionCacheData C) chosen fresh histogram pickedReturn :
    denseBudgetDecode cones width
        (denseRefinedNext (denseRefinedEncode cache) chosen fresh histogram pickedReturn)=
      layerRefinedProductionCacheNext cache chosen fresh
        (denseRefinedClasses (layerRefinedProductionFixedChildCap cones width cache chosen fresh pickedReturn)
          histogram) pickedReturn := rfl

theorem dense_refined_record_native_lift {C : Type u} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (width : Nat)
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus width cache)
    (record : LayerPlainProductionRecord cones focus (layerRefinedProductionCachePlain cache))
    (lookup : RefinedRawLookup C) key histogram :
    denseRefinedRecord cones focus width (denseRefinedEncode cache)
        record.val.fst.fst record.val.snd.val record.val.fst.snd
        (denseNativeLift cones width lookup) key histogram=
      populationSharedRefinedRecord cones focus width cache record lookup key histogram := by
  have bounded := layer_refined_production_classes_bound_mono _ _ width valid.degreeBound (Nat.sub_le _ _)
  have plain := dense_refined_plain_encode width cache bounded
  unfold denseRefinedRecord populationSharedRefinedRecord
  dsimp only
  rw [plain]
  split
  · unfold denseNativeLift
    simp only [dense_budget_next,dense_refined_classes_zero]
    rfl
  · apply congrArg (populationIncomingMass cones focus (layerRefinedProductionCachePlain cache)
      record.val.fst.fst record.val.snd.val record.val.fst.snd)
    funext summary
    unfold denseNativeLift
    simp only [dense_budget_next]
    let observe : LayerRefinedProductionClassKey → Int := fun outcome =>
      refinedRawObservation lookup key histogram
        (layerRefinedProductionClassTransition cache record.val.fst.fst record.val.snd.val record.val.fst.snd summary outcome)
    change denseTwoCohortMass
      (width-layerRefinedProductionCacheRemaining cones cache)
      (width-layerRefinedProductionCacheRemaining cones cache+max summary.previousTargets summary.olderTargets)
      (layerRefinedProductionFixedChildCap cones width cache record.val.fst.fst record.val.snd.val record.val.fst.snd)
      summary.previousTargets summary.olderTargets summary.previousReturn summary.olderReturn
      cache.previousPhysical (layerRefinedProductionClassHistogram cache.olderPhysical)
      (fun output => observe
        (denseRefinedClasses (layerRefinedProductionFixedChildCap cones width cache
          record.val.fst.fst record.val.snd.val record.val.fst.snd) output.fst,output.snd))=
        populationFixedRefinedClassMass cones width cache record.val.fst.fst record.val.snd.val record.val.fst.snd
          summary observe
    exact dense_fixed_refined_continuation cones focus width cache valid _ _ _ summary observe

/-- The histogram step faithfully transports ANY old callback, including
callbacks that inspect sparse-list order, because all emitted child keys
have the exact canonical representative recovered above. -/
theorem dense_refined_step_native_lift {C : Type u} [DecidableEq C]
    (cones : FiniteListing C) (focus : C → Option C) (width : Nat)
    (cache : LayerRefinedProductionCacheData C) (valid : LayerRefinedProductionCacheValid cones focus width cache)
    (lookup : RefinedRawLookup C) key histogram :
    denseRefinedStep cones focus width (denseRefinedEncode cache) (denseNativeLift cones width lookup) key histogram=
      populationSharedRefinedStep cones focus width cache lookup key histogram := by
  have bounded := layer_refined_production_classes_bound_mono _ _ width valid.degreeBound (Nat.sub_le _ _)
  have plain := dense_refined_plain_encode width cache bounded
  let mass (source : LayerPlainProductionCacheData C) : Int :=
    letI := scalar_records_finite cones focus source
    populationSum (fun record : LayerPlainProductionRecord cones focus source =>
      (cache.unplacedPhysical.choose record.val.snd.val : Int)*
        denseRefinedRecord cones focus width (denseRefinedEncode cache) record.val.fst.fst
          record.val.snd.val record.val.fst.snd (denseNativeLift cones width lookup) key histogram)
  change mass (denseRefinedPlain width (denseRefinedEncode cache))=_
  rw [plain]
  letI := scalar_records_finite cones focus (layerRefinedProductionCachePlain cache)
  unfold mass populationSharedRefinedStep
  apply congrArg populationSum
  funext record
  rw [native_binomial_eq_choose]
  exact congrArg (fun value : Int => (cache.unplacedPhysical.choose record.val.snd.val : Int)*value)
    (dense_refined_record_native_lift cones focus width cache valid record lookup key histogram)

end ReducibleFlow.Statement
