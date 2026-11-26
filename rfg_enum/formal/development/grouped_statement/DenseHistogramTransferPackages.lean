module
/- Full histogram/shot observations of native outgoing-class kernels. -/
public import DenseHistogramTransferModels
public import PopulationKernelLaws
public import PopulationTransferPackages
public import DenseRefinedStatePackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem dense_population_add_assoc first second third :
    densePopulationAdd (densePopulationAdd first second) third=
      densePopulationAdd first (densePopulationAdd second third) := by
  apply Prod.ext
  · funext tag
    exact Nat.add_assoc _ _ _
  · exact Nat.add_assoc _ _ _

theorem dense_population_add_comm first second :
    densePopulationAdd first second=densePopulationAdd second first := by
  apply Prod.ext
  · funext tag
    exact Nat.add_comm _ _
  · exact Nat.add_comm _ _

theorem dense_population_add_zero value : densePopulationAdd value densePopulationZero=value := by
  apply Prod.ext
  · funext tag
    exact Nat.add_zero _
  · exact Nat.add_zero _

theorem dense_population_zero_add value : densePopulationAdd densePopulationZero value=value := by
  rw [dense_population_add_comm,dense_population_add_zero]

theorem dense_degree_push_zero targets old eligible :
    denseDegreePush targets old eligible (fun _ => 0)=densePopulationZero := by
  apply Prod.ext
  · funext tag
    simp [denseDegreePush,densePopulationZero,populationSum]
  · simp [denseDegreePush,densePopulationZero,populationSum]

theorem dense_degree_mass_zero targets eligible old observe :
    denseDegreeMass targets eligible (old,0) observe=observe densePopulationZero := by
  unfold denseDegreeMass
  rw [population_kernel_zero,dense_degree_push_zero]

theorem dense_degree_mass_scale targets eligible entry (factor : Int) observe :
    denseDegreeMass targets eligible entry (fun value => factor*observe value)=
      factor*denseDegreeMass targets eligible entry observe :=
  population_kernel_scale _ _ _ _

theorem dense_degree_mass_swap targets eligible first second (observe : DensePopulation → DensePopulation → Int) :
    denseDegreeMass targets eligible first (fun left => denseDegreeMass targets eligible second (observe left))=
      denseDegreeMass targets eligible second (fun right => denseDegreeMass targets eligible first (fun left => observe left right)) :=
  population_kernel_swap _ _ _ _ _

theorem dense_class_fold_congr targets eligible classes first second
    (same : ∀ value, first value=second value) :
    denseClassFold targets eligible classes first=denseClassFold targets eligible classes second :=
  congrArg (denseClassFold targets eligible classes) (funext same)

/-- Swapping classes preserves the FULL joint histogram/shot distribution,
not just total mass or separate marginal distributions. -/
theorem dense_class_fold_perm targets eligible {first second : List ((Nat×Bool)×Nat)}
    (permuted : first.Perm second) (observe : DensePopulation → Int) :
    denseClassFold targets eligible first observe=denseClassFold targets eligible second observe := by
  induction permuted generalizing observe with
  | nil => rfl
  | cons entry permuted ih =>
    simp only [denseClassFold]
    apply congrArg (denseDegreeMass targets eligible entry)
    funext output
    exact ih _
  | swap first second rest =>
    simp only [denseClassFold]
    rw [dense_degree_mass_swap]
    apply congrArg (denseDegreeMass targets eligible first)
    funext left
    apply congrArg (denseDegreeMass targets eligible second)
    funext right
    apply dense_class_fold_congr
    intro tail
    apply congrArg observe
    rw [←dense_population_add_assoc,←dense_population_add_assoc]
    rw [dense_population_add_comm right left]
  | trans first second ihFirst ihSecond => exact (ihFirst observe).trans (ihSecond observe)

/-- Zero storage bins are semantically irrelevant even under arbitrary
joint continuation observations and arbitrary class order. -/
theorem dense_class_fold_drop_zero targets eligible classes observe :
    denseClassFold targets eligible (classes.filter (fun entry => entry.snd != 0)) observe=
      denseClassFold targets eligible classes observe := by
  induction classes generalizing observe with
  | nil => rfl
  | cons entry rest ih =>
    by_cases zero : entry.snd=0
    · have skipped : (entry.snd != 0)=false := by simp [zero]
      simp only [List.filter_cons,skipped,Bool.false_eq_true,ite_false]
      rw [denseClassFold]
      have split : entry=(entry.fst,0) := Prod.ext rfl zero
      rw [split,dense_degree_mass_zero]
      simpa only [dense_population_zero_add] using ih observe
    · simp only [List.filter_cons,show (entry.snd != 0)=true by simp [zero],denseClassFold]
      apply congrArg (denseDegreeMass targets eligible entry)
      funext output
      exact ih _

theorem dense_degree_push_native targets (old : Nat×Bool) eligible
    (counts : DenseDegreeCell targets old.snd eligible → Nat) :
    denseDegreePush targets old eligible counts=
      layerRefinedProductionInterpretClassKey
        (((layerRefinedProductionDegreeCellListing targets old.snd eligible).elements.map (fun cell =>
          (layerRefinedProductionDegreeCellClass old.fst old.snd cell,counts cell))),
         ((layerRefinedProductionDegreeCellListing targets old.snd eligible).elements.map
           (fun cell => bitValue cell.val.snd*counts cell)).sum) := by
  apply Prod.ext
  · funext tag
    unfold denseDegreePush layerRefinedProductionInterpretClassKey layerRefinedProductionClassHistogram
    simp only [List.map_map,Function.comp_def]
    convert population_nat_listing_sum (layerRefinedProductionDegreeCellListing targets old.snd eligible)
      (fun cell => if (old.fst+cell.val.fst.val,old.snd || cell.val.snd)=tag then counts cell else 0) using 1
    simp only [layerRefinedProductionDegreeCellClass]
    exact population_native_nat_list_sum _
  · unfold denseDegreePush layerRefinedProductionInterpretClassKey
    rw [population_nat_listing_sum (layerRefinedProductionDegreeCellListing targets old.snd eligible)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro cell _
    cases cell.val.snd <;> rfl

/-- Exact equality to the original outgoing-class operator for every input
list and every joint histogram/new-shot continuation. Repeated tags and
zero classes are included here; no validity or degree premise is needed. -/
theorem dense_class_fold_native targets eligible classes (observe : DensePopulation → Int) :
    denseClassFold targets eligible classes observe=
      populationRefinedClassMass targets eligible classes
        (fun outcome => observe (layerRefinedProductionInterpretClassKey outcome)) := by
  induction classes generalizing observe with
  | nil => rfl
  | cons entry rest ih =>
    simp only [denseClassFold,denseDegreeMass,populationRefinedClassMass,List.foldr_cons]
    apply congrArg (populationKernel entry.snd
      (fun cell : DenseDegreeCell targets entry.fst.snd eligible => targets.choose cell.val.fst.val))
    funext counts
    rw [ih]
    apply congrArg (populationRefinedClassMass targets eligible rest)
    funext tail
    rw [dense_degree_push_native]
    apply congrArg observe
    exact (layer_refined_production_join_interpretation _ tail).symm

/-- With unique tags, the histogram reads back the exact stored count. -/
theorem dense_histogram_unique_entry (classes : LayerRefinedProductionClasses)
    (unique : LayerRefinedProductionClassesUnique classes) entry (member : entry ∈ classes) :
    layerRefinedProductionClassHistogram classes entry.fst=entry.snd := by
  induction classes with
  | nil => cases member
  | cons head rest ih =>
    obtain ⟨cross,restUnique⟩ := List.pairwise_cons.mp unique
    rcases List.mem_cons.mp member with same | inside
    · subst entry
      have zero : layerRefinedProductionClassHistogram rest head.fst=0 := by
        by_contra nonzero
        obtain ⟨other,otherMember,tag,_⟩ :=
          (layer_refined_production_histogram_positive_iff rest head.fst).mp (Nat.pos_of_ne_zero nonzero)
        exact cross other otherMember tag.symm
      change (if head.fst=head.fst then head.snd else 0)+
        layerRefinedProductionClassHistogram rest head.fst=head.snd
      rw [ite_eq_left rfl,zero,Nat.add_zero]
    · change (if head.fst=entry.fst then head.snd else 0)+
        layerRefinedProductionClassHistogram rest entry.fst=entry.snd
      rw [ite_eq_right (cross entry inside),Nat.zero_add]
      exact ih restUnique inside

theorem dense_histogram_same_member {first second : LayerRefinedProductionClasses}
    (firstUnique : LayerRefinedProductionClassesUnique first)
    (secondUnique : LayerRefinedProductionClassesUnique second)
    (positive : LayerRefinedProductionClassesPositive first)
    (same : layerRefinedProductionClassHistogram first=layerRefinedProductionClassHistogram second)
    entry (member : entry ∈ first) : entry ∈ second := by
  have mass : 0<layerRefinedProductionClassHistogram second entry.fst := by
    rw [←same,dense_histogram_unique_entry first firstUnique entry member]
    exact positive entry member
  obtain ⟨other,inside,tag,_⟩ := (layer_refined_production_histogram_positive_iff second entry.fst).mp mass
  have count : other.snd=entry.snd := by
    calc
      other.snd=layerRefinedProductionClassHistogram second other.fst :=
        (dense_histogram_unique_entry second secondUnique other inside).symm
      _=layerRefinedProductionClassHistogram second entry.fst := congrArg _ tag
      _=layerRefinedProductionClassHistogram first entry.fst := (congrFun same _).symm
      _=entry.snd := dense_histogram_unique_entry first firstUnique entry member
  have equal : other=entry := Prod.ext tag count
  exact equal ▸ inside

/-- The only information lost by replacing a valid sparse class list by
its histogram is list order. This is the exact domain needed by the cache. -/
theorem dense_histogram_unique_perm {first second : LayerRefinedProductionClasses}
    (firstUnique : LayerRefinedProductionClassesUnique first)
    (secondUnique : LayerRefinedProductionClassesUnique second)
    (firstPositive : LayerRefinedProductionClassesPositive first)
    (secondPositive : LayerRefinedProductionClassesPositive second)
    (same : layerRefinedProductionClassHistogram first=layerRefinedProductionClassHistogram second) :
    first.Perm second := by
  have firstNodup : first.Nodup := firstUnique.imp (fun different equal => different (congrArg Prod.fst equal))
  have secondNodup : second.Nodup := secondUnique.imp (fun different equal => different (congrArg Prod.fst equal))
  apply (List.perm_ext_iff_of_nodup firstNodup secondNodup).mpr
  intro entry
  exact ⟨dense_histogram_same_member firstUnique secondUnique firstPositive same entry,
    dense_histogram_same_member secondUnique firstUnique secondPositive same.symm entry⟩

theorem dense_degree_tags_native cap : denseDegreeTags cap=
    (layerEscapeClassListing cap).elements.map layerEscapeTagBefore := by
  simp [denseDegreeTags,layerEscapeClassListing,productListing,listProduct,finListing,boolListing,
    List.map_flatMap,layerEscapeTagBefore]

theorem dense_degree_tag_classes cap histogram :
    (((denseDegreeTags cap).map (fun tag => (tag,histogram tag))).filter
      (fun entry => entry.snd != 0))=denseRefinedClasses cap histogram := by
  rw [dense_degree_tags_native,List.map_map]
  rfl

/-- The fixed complete histogram alphabet gives exactly the original
class kernel for every positive, unique, degree-bounded input list. Bin
populations have no upper bound. Every joint observation is retained. -/
theorem dense_outgoing_mass_native cap targets eligible classes
    (positive : LayerRefinedProductionClassesPositive classes)
    (unique : LayerRefinedProductionClassesUnique classes)
    (bounded : LayerRefinedProductionClassesBounded classes cap) (observe : DensePopulation → Int) :
    denseOutgoingMass cap targets eligible (layerRefinedProductionClassHistogram classes) observe=
      populationRefinedClassMass targets eligible classes
        (fun outcome => observe (layerRefinedProductionInterpretClassKey outcome)) := by
  unfold denseOutgoingMass
  rw [←dense_class_fold_drop_zero,dense_degree_tag_classes]
  change denseClassFold targets eligible (layerRefinedProductionCanonicalClasses cap classes) observe=_
  have permuted := dense_histogram_unique_perm
    (layer_refined_production_canonical_unique cap classes) unique
    (layer_refined_production_canonical_positive cap classes) positive
    (layer_refined_production_canonical_histogram cap classes bounded)
  rw [dense_class_fold_perm targets eligible permuted observe]
  exact dense_class_fold_native targets eligible classes observe

theorem dense_previous_histogram previous :
    layerRefinedProductionClassHistogram (layerRefinedProductionPreviousClasses previous)=
      fun tag => if tag=(0,false) then previous else 0 := by
  funext tag
  by_cases zero : previous=0
  · simp [layerRefinedProductionPreviousClasses,zero,layerRefinedProductionClassHistogram]
  · simp only [layerRefinedProductionPreviousClasses,ite_eq_right zero,layerRefinedProductionClassHistogram,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    by_cases same : tag=(0,false)
    · simp only [same]
    · rw [ite_eq_right (Ne.symm same),ite_eq_right same]

/-- Literal transport of both native class cohorts and both original
canonicalization caps. No independence assumption is made about the final
histogram/new-shot continuation. -/
theorem dense_two_cohort_mass_native cap jointCap childCap previousTargets olderTargets
    previousReturn olderReturn previous older
    (positive : LayerRefinedProductionClassesPositive older)
    (unique : LayerRefinedProductionClassesUnique older)
    (bounded : LayerRefinedProductionClassesBounded older cap) (observe : DensePopulation → Int) :
    denseTwoCohortMass cap jointCap childCap previousTargets olderTargets previousReturn olderReturn previous
        (layerRefinedProductionClassHistogram older) observe=
      populationRefinedClassMass previousTargets previousReturn
        (layerRefinedProductionPreviousClasses previous) (fun first =>
          populationRefinedClassMass olderTargets olderReturn older (fun second =>
            observe (layerRefinedProductionInterpretClassKey
              (layerRefinedProductionCanonicalClassKey childCap
                (layerRefinedProductionCanonicalClassKey jointCap
                  (layerRefinedProductionJoinClassKeys first second)))))) := by
  unfold denseTwoCohortMass
  rw [←dense_previous_histogram]
  rw [dense_outgoing_mass_native cap previousTargets previousReturn _
    (layer_refined_production_previous_positive previous) (layer_refined_production_previous_unique previous)
    (layer_refined_production_classes_bound_mono _ 0 cap (layer_refined_production_previous_bound previous)
      (Nat.zero_le cap))]
  apply congrArg (populationRefinedClassMass previousTargets previousReturn _)
  funext first
  rw [dense_outgoing_mass_native cap olderTargets olderReturn older positive unique bounded]
  apply congrArg (populationRefinedClassMass olderTargets olderReturn older)
  funext second
  apply congrArg observe
  apply Prod.ext
  · change denseDegreeClip (min childCap jointCap)
      (fun tag => layerRefinedProductionClassHistogram first.fst tag+
        layerRefinedProductionClassHistogram second.fst tag)=
      layerRefinedProductionClassHistogram (layerRefinedProductionCanonicalClasses childCap
        (layerRefinedProductionCanonicalClasses jointCap (first.fst++second.fst)))
    rw [dense_refined_double_canonical_histogram,layer_refined_production_histogram_append]
  · rfl

end ReducibleFlow.Statement
