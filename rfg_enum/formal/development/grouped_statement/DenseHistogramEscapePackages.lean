module
/- Exact terminal distribution and invariance under sparse storage changes. -/
public import DenseHistogramEscapeModels
public import DenseHistogramContinuation

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem dense_escape_split_zero (old : Nat×Bool) :
    denseEscapeSplit (old,0) 0=densePopulationZero := by
  apply Prod.ext
  · funext tag
    simp [denseEscapeSplit,densePopulationZero]
  · rfl

theorem dense_escape_mass_zero old observe :
    denseEscapeMass (old,0) observe=observe densePopulationZero := by
  simp [denseEscapeMass,populationSum,dense_escape_split_zero]

theorem dense_escape_mass_scale entry (factor : Int) observe :
    denseEscapeMass entry (fun output => factor*observe output)=factor*denseEscapeMass entry observe := by
  unfold denseEscapeMass
  rw [←population_sum_scale]
  apply congrArg populationSum
  funext picked
  exact mul_left_comm _ _ _

theorem dense_escape_mass_swap first second (observe : DensePopulation → DensePopulation → Int) :
    denseEscapeMass first (fun left => denseEscapeMass second (observe left))=
      denseEscapeMass second (fun right => denseEscapeMass first (fun left => observe left right)) := by
  unfold denseEscapeMass
  simp_rw [←population_sum_scale]
  rw [population_sum_swap]
  apply congrArg populationSum
  funext right
  apply congrArg populationSum
  funext left
  exact mul_left_comm _ _ _

theorem dense_escape_fold_congr classes first second (same : ∀ output, first output=second output) :
    denseEscapeFold classes first=denseEscapeFold classes second :=
  congrArg (denseEscapeFold classes) (funext same)

theorem dense_escape_fold_perm {first second : List ((Nat×Bool)×Nat)}
    (permuted : first.Perm second) (observe : DensePopulation → Int) :
    denseEscapeFold first observe=denseEscapeFold second observe := by
  induction permuted generalizing observe with
  | nil => rfl
  | cons entry permuted ih =>
    simp only [denseEscapeFold]
    apply congrArg (denseEscapeMass entry)
    funext output
    exact ih _
  | swap first second rest =>
    simp only [denseEscapeFold]
    rw [dense_escape_mass_swap]
    apply congrArg (denseEscapeMass first)
    funext left
    apply congrArg (denseEscapeMass second)
    funext right
    apply dense_escape_fold_congr
    intro tail
    apply congrArg observe
    rw [←dense_population_add_assoc,←dense_population_add_assoc]
    rw [dense_population_add_comm right left]
  | trans first second ihFirst ihSecond => exact (ihFirst observe).trans (ihSecond observe)

theorem dense_escape_fold_drop_zero classes observe :
    denseEscapeFold (classes.filter (fun entry => entry.snd != 0)) observe=
      denseEscapeFold classes observe := by
  induction classes generalizing observe with
  | nil => rfl
  | cons entry rest ih =>
    by_cases zero : entry.snd=0
    · have skipped : (entry.snd != 0)=false := by simp [zero]
      simp only [List.filter_cons,skipped,Bool.false_eq_true,ite_false]
      rw [denseEscapeFold]
      have split : entry=(entry.fst,0) := Prod.ext rfl zero
      rw [split,dense_escape_mass_zero]
      simpa only [dense_population_zero_add] using ih observe
    · simp only [List.filter_cons,show (entry.snd != 0)=true by simp [zero],denseEscapeFold]
      apply congrArg (denseEscapeMass entry)
      funext output
      exact ih _

/-- For a degree-zero class, the single all-exit row has unit weight. -/
theorem dense_escape_mass_forced total shot observe :
    denseEscapeMass ((0,shot),total) observe=
      observe (denseEscapeSplit ((0,shot),total) total) := by
  unfold denseEscapeMass
  let chosen : Fin (total+1) := ⟨total,Nat.lt_succ_self total⟩
  have terms : ∀ picked : Fin (total+1),
      (((if (0 : Nat)=0 ∧ picked.val≠total then 0 else total.choose picked.val : Nat) : Int)*
        observe (denseEscapeSplit ((0,shot),total) picked.val))=
      if picked=chosen then observe (denseEscapeSplit ((0,shot),total) total) else 0 := by
    intro picked
    by_cases same : picked=chosen
    · subst picked
      simp [chosen]
    · have different : picked.val≠total := fun value => same (Fin.ext value)
      simp [different,same]
  rw [funext terms]
  exact population_int_single chosen _

theorem dense_escape_split_native degree total shot picked :
    denseEscapeSplit ((degree,shot),total) picked=
      (layerRefinedProductionClassHistogram (layerRefinedProductionEscapeSplit degree total shot picked),0) := by
  apply Prod.ext
  · funext tag
    simp only [denseEscapeSplit,layerRefinedProductionEscapeSplit,layerRefinedProductionClassHistogram,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  · rfl

theorem dense_escape_forced_native total shot :
    denseEscapeSplit ((0,shot),total) total=
      (layerRefinedProductionClassHistogram (layerRefinedProductionEscapeForced total shot),0) := by
  apply Prod.ext
  · funext tag
    simp [denseEscapeSplit,layerRefinedProductionEscapeForced,layerRefinedProductionClassHistogram]
  · rfl

/-- All independent terminal exits are counted. The observation retains
the entire physical histogram; stored shot flags survive unchanged. -/
theorem dense_escape_fold_native classes (observe : DensePopulation → Int) :
    denseEscapeFold classes observe=
      refinedEscapeMass classes (fun physical => observe (layerRefinedProductionClassHistogram physical,0)) := by
  induction classes generalizing observe with
  | nil => rfl
  | cons entry rest ih =>
    rw [denseEscapeFold]
    by_cases zero : entry.fst.fst=0
    · have split : entry=((0,entry.fst.snd),entry.snd) := Prod.ext (Prod.ext zero rfl) rfl
      rw [split,dense_escape_mass_forced]
      rw [ih]
      unfold refinedEscapeMass
      simp only [List.foldr_cons]
      apply congrArg (refinedEscapeMass rest)
      funext tail
      apply congrArg observe
      rw [dense_escape_forced_native,layer_refined_production_histogram_append]
      rfl
    · unfold denseEscapeMass
      have kept : ∀ picked : Fin (entry.snd+1),
          (if entry.fst.fst=0 ∧ picked.val≠entry.snd then 0 else entry.snd.choose picked.val)=
            entry.snd.choose picked.val := fun _ => ite_eq_right (fun bad => zero bad.1)
      simp_rw [kept]
      unfold refinedEscapeMass
      simp only [List.foldr_cons,ite_eq_right zero]
      apply congrArg populationSum
      funext picked
      rw [ih,native_binomial_eq_choose]
      apply congrArg (fun value : Int => (entry.snd.choose picked.val : Int)*value)
      apply congrArg (refinedEscapeMass rest)
      funext tail
      apply congrArg observe
      rw [dense_escape_split_native,layer_refined_production_histogram_append]
      rfl

theorem dense_escape_outgoing_native cap classes
    (positive : LayerRefinedProductionClassesPositive classes)
    (unique : LayerRefinedProductionClassesUnique classes)
    (bounded : LayerRefinedProductionClassesBounded classes cap) (observe : DensePopulation → Int) :
    denseEscapeOutgoingMass cap (layerRefinedProductionClassHistogram classes) observe=
      refinedEscapeMass classes (fun physical => observe (layerRefinedProductionClassHistogram physical,0)) := by
  unfold denseEscapeOutgoingMass
  rw [←dense_escape_fold_drop_zero,dense_degree_tag_classes]
  change denseEscapeFold (layerRefinedProductionCanonicalClasses cap classes) observe=_
  have permuted := dense_histogram_unique_perm
    (layer_refined_production_canonical_unique cap classes) unique
    (layer_refined_production_canonical_positive cap classes) positive
    (layer_refined_production_canonical_histogram cap classes bounded)
  rw [dense_escape_fold_perm permuted observe]
  exact dense_escape_fold_native classes observe

/-- The previous cohort is forced independently of the older histogram,
so repeated degree-zero tags across those cohorts are handled exactly. -/
theorem dense_terminal_escape_native cap previous older
    (positive : LayerRefinedProductionClassesPositive older)
    (unique : LayerRefinedProductionClassesUnique older)
    (bounded : LayerRefinedProductionClassesBounded older cap) (observe : DensePopulation → Int) :
    denseTerminalEscapeMass cap previous (layerRefinedProductionClassHistogram older) observe=
      refinedEscapeMass (layerRefinedProductionPreviousClasses previous++older)
        (fun physical => observe (layerRefinedProductionClassHistogram physical,0)) := by
  unfold denseTerminalEscapeMass
  rw [dense_escape_outgoing_native cap older positive unique bounded]
  by_cases zero : previous=0
  · subst previous
    simp [layerRefinedProductionPreviousClasses,dense_escape_split_zero,dense_population_zero_add]
  · simp only [layerRefinedProductionPreviousClasses,ite_eq_right zero,List.cons_append,List.nil_append]
    unfold refinedEscapeMass
    simp only [List.foldr_cons]
    apply congrArg (refinedEscapeMass older)
    funext tail
    apply congrArg observe
    rw [dense_escape_forced_native,layer_refined_production_histogram_append]
    rfl

end ReducibleFlow.Statement
