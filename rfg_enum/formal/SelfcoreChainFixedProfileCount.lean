module
public import SelfcoreChainLabelProfiles
public import RetainedForestSieve

@[expose] public section

/-! Whole physical chain label frames grouped with arbitrary profile weights;
fixed profiles have exact sequential multinomial and entry-choice factors. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

noncomputable def selfcoreChainFramePopulation (vertices : FiniteListing V) {h m : V} {depth : Nat} {markEntry : Bool}
    (frame : SelfcoreChainLabelFrame h m depth markEntry) :
    ColorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (Fin (depth+2)) :=
  colorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (fun a => frame.owner a.val)

theorem selfcore_chain_WHOLE_label_frame_profile_observation (vertices : FiniteListing V) {h m : V}
    (different : m≠h) (depth : Nat) (markEntry : Bool)
    (observe : ColorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (Fin (depth+2)) → Int) :
    ((selfcoreChainFrameListing vertices different depth markEntry).elements.map
      (fun frame => observe (selfcoreChainFramePopulation vertices frame))).sum=
    ((colorPopulationVectorListing (selfcoreChainOrdinaryListing vertices h m) (finListing (depth+2))).elements.map (fun counts =>
      (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing vertices h m).elements.length
        (finListing (depth+2)).elements (fun i => (counts i).val) : Int)*
      selfcoreChainProfileWeight vertices h m depth markEntry counts*observe counts)).sum := by
  let ordinary := selfcoreChainOrdinaryListing vertices h m
  let classes := finListing (depth+2)
  let weight := fun tag : SelfcoreChainOrdinary h m → Fin (depth+2) =>
    (((finListing (depth+1)).elements.map (fun i =>
      if i.val=depth ∧ markEntry=true then 1 else (tagFiberListing ordinary tag i.succ).elements.length)).prod : Nat)
  have framesToCodes := weighted_sum_relabel_integer (selfcoreChainFrameListing vertices different depth markEntry)
    (selfcoreChainCodeListing vertices h m depth markEntry) (selfcoreChainLabelIso different depth markEntry)
    (fun frame => observe (selfcoreChainFramePopulation vertices frame))
    (fun code => observe (colorPopulationVector ordinary code.tag)) (fun _ => rfl)
  have codesToTagged := weighted_sum_relabel_integer (selfcoreChainCodeListing vertices h m depth markEntry)
    (selfcoreChainTaggedListing vertices h m depth markEntry) (selfcoreChainTaggedLabels h m depth markEntry)
    (fun code => observe (colorPopulationVector ordinary code.tag))
    (fun code => observe (colorPopulationVector ordinary code.fst.val)) (fun _ => rfl)
  rw [framesToCodes,codesToTagged]
  unfold selfcoreChainTaggedListing
  rw [weighted_sigma_sum_integer]
  have choices : ∀ tag : SelfcoreChainFatTag h m depth,
      ((generalPiListing (finListing (depth+1)) (selfcoreChainEntryListing vertices h m markEntry tag.val)).elements.map
        (fun _ => observe (colorPopulationVector ordinary tag.val))).sum=
      (weight tag.val : Int)*observe (colorPopulationVector ordinary tag.val) := by
    intro tag
    rw [finite_listing_constant_integer,cardinality_pi_general (finListing (depth+1))
      (fun i => ⟨selfcoreChainEntryListing vertices h m markEntry tag.val i⟩)]
    have factors : ((finListing (depth+1)).elements.map (fun i =>
        finiteCardinality ⟨selfcoreChainEntryListing vertices h m markEntry tag.val i⟩)).prod=weight tag.val := by
      apply congrArg List.prod
      apply List.map_congr_left
      intro i _
      exact selfcore_chain_entry_count vertices h m markEntry tag.val i
    rw [factors,Int.mul_comm]
  simp only [choices]
  unfold selfcoreChainFatTags
  rw [weighted_subtype_sum_integer (generalPiListing ordinary (fun _ => classes))
    (fun tag => ∃ a, tag a=⟨depth+1,by omega⟩)
    (fun tag => (weight tag : Int)*observe (colorPopulationVector ordinary tag))]
  have evaluated : ∀ tag : SelfcoreChainOrdinary h m → Fin (depth+2),
      (if ∃ a, tag a=⟨depth+1,by omega⟩ then (weight tag : Int)*observe (colorPopulationVector ordinary tag) else 0)=
      selfcoreChainProfileWeight vertices h m depth markEntry (colorPopulationVector ordinary tag)*observe (colorPopulationVector ordinary tag) := by
    intro tag
    have positive : 0<(tagFiberListing ordinary tag ⟨depth+1,by omega⟩).elements.length ↔ ∃ a,tag a=⟨depth+1,by omega⟩ := by
      have size : (tagFiberListing ordinary tag ⟨depth+1,by omega⟩).elements.length=
          selectionSize ordinary.elements (fun a => tag a=⟨depth+1,by omega⟩) := selection_size_listing ordinary _
      rw [size]
      exact selection_size_positive_iff_exists ordinary _
    unfold selfcoreChainProfileWeight
    change _=(if 0<(tagFiberListing ordinary tag ⟨depth+1,by omega⟩).elements.length then (weight tag : Int) else 0)*_
    by_cases hit : ∃ a,tag a=⟨depth+1,by omega⟩
    · rw [ite_eq_left hit,ite_eq_left (positive.mpr hit)]
    · rw [ite_eq_right hit,ite_eq_right (fun p => hit (positive.mp p)),Int.zero_mul]
  simp only [evaluated]
  rw [color_population_vector_weighted_grouping ordinary classes
    (fun counts => selfcoreChainProfileWeight vertices h m depth markEntry counts*observe counts)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro counts _
  rw [color_population_vector_coefficient_numeric,← numeric_population_sequential_coefficient_exact,Int.mul_assoc]

noncomputable def selfcoreChainFixedProfileListing (vertices : FiniteListing V) {h m : V} (different : m≠h)
    (depth : Nat) (markEntry : Bool)
    (counts : ColorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (Fin (depth+2))) :
    FiniteListing {frame : SelfcoreChainLabelFrame h m depth markEntry // selfcoreChainFramePopulation vertices frame=counts} :=
  subtypeListing (selfcoreChainFrameListing vertices different depth markEntry) _

theorem selfcore_chain_fixed_profile_exact_label_count (vertices : FiniteListing V) {h m : V}
    (different : m≠h) (depth : Nat) (markEntry : Bool)
    (counts : ColorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (Fin (depth+2))) :
    (finiteCardinality ⟨selfcoreChainFixedProfileListing vertices different depth markEntry counts⟩ : Int)=
      (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing vertices h m).elements.length
        (finListing (depth+2)).elements (fun i => (counts i).val) : Int)*
      selfcoreChainProfileWeight vertices h m depth markEntry counts := by
  have selected := selfcore_chain_WHOLE_label_frame_profile_observation vertices different depth markEntry
    (fun profile => if profile=counts then (1 : Int) else 0)
  have indicator := finite_listing_indicator_count_integer (selfcoreChainFrameListing vertices different depth markEntry)
    (fun frame => selfcoreChainFramePopulation vertices frame=counts)
  rw [indicator] at selected
  have isolated : ((colorPopulationVectorListing (selfcoreChainOrdinaryListing vertices h m) (finListing (depth+2))).elements.map
      (fun profile => (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing vertices h m).elements.length
        (finListing (depth+2)).elements (fun i => (profile i).val) : Int)*selfcoreChainProfileWeight vertices h m depth markEntry profile*
        (if profile=counts then (1 : Int) else 0))).sum=
      (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing vertices h m).elements.length
        (finListing (depth+2)).elements (fun i => (counts i).val) : Int)*selfcoreChainProfileWeight vertices h m depth markEntry counts := by
    have terms := List.map_congr_left (l := (colorPopulationVectorListing (selfcoreChainOrdinaryListing vertices h m) (finListing (depth+2))).elements)
      (f := fun profile => (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing vertices h m).elements.length
        (finListing (depth+2)).elements (fun i => (profile i).val) : Int)*selfcoreChainProfileWeight vertices h m depth markEntry profile*
        (if profile=counts then (1 : Int) else 0))
      (g := fun profile => if profile=counts then (numericPopulationSequentialCoefficient (selfcoreChainOrdinaryListing vertices h m).elements.length
        (finListing (depth+2)).elements (fun i => (counts i).val) : Int)*selfcoreChainProfileWeight vertices h m depth markEntry counts else 0)
      (fun profile _ => by by_cases same : profile=counts <;> simp [same])
    rw [terms]
    exact sum_map_single_integer (colorPopulationVectorListing _ _).nodup counts ((colorPopulationVectorListing _ _).complete counts) _
  exact selected.trans isolated

theorem selfcore_chain_ordinary_physical_label_count (vertices : FiniteListing V) {h m : V} (different : m≠h) :
    (selfcoreChainOrdinaryListing vertices h m).elements.length=vertices.elements.length-2 := by
  let rest := (vertices.elements.erase h).erase m
  have markMember : m∈vertices.elements.erase h := (List.mem_erase_of_ne different).mpr (vertices.complete m)
  have order : vertices.elements.Perm (h::m::rest) :=
    (List.perm_cons_erase (vertices.complete h)).trans ((List.perm_cons_erase markMember).cons h)
  have restClean : ∀ v∈rest,v≠h ∧ v≠m := by
    intro v member
    have noMark : m∉rest := (vertices.nodup.erase h).not_mem_erase
    have erased : v∈vertices.elements.erase h := List.mem_of_mem_erase member
    have noRoot : h∉vertices.elements.erase h := vertices.nodup.not_mem_erase
    exact ⟨fun same => noRoot (same ▸ erased),fun same => noMark (same ▸ member)⟩
  have retained := (order.filter (fun v => decide (v≠h ∧ v≠m))).length_eq
  have unchanged : rest.filter (fun v => !decide (v=h) && !decide (v=m))=rest :=
    List.filter_eq_self.mpr (fun v member => by simp [(restClean v member).1,(restClean v member).2])
  simp only [List.filter_cons,ne_eq,not_true_eq_false,false_and,decide_false,Bool.false_eq_true,ite_false] at retained
  have filtered : selectionSize vertices.elements (fun v => v≠h ∧ v≠m)=rest.length := by
    simpa [selectionSize,unchanged] using retained
  have size := order.length_eq
  simp only [List.length_cons] at size
  change (subtypeListing vertices (fun v => v≠h ∧ v≠m)).elements.length=_
  rw [selection_size_listing vertices _,filtered]
  omega

theorem selfcore_chain_fixed_profile_actual_multinomial_entry_loop
    (vertices : FiniteListing V) {h m : V} (different : m≠h) (depth : Nat) (markEntry : Bool)
    (counts : ColorPopulationVector (selfcoreChainOrdinaryListing vertices h m) (Fin (depth+2)))
    (total : ((finListing (depth+2)).elements.map (fun i => (counts i).val)).sum=vertices.elements.length-2)
    (fat : 0<(counts ⟨depth+1,by omega⟩).val) :
    (finiteCardinality ⟨selfcoreChainFixedProfileListing vertices different depth markEntry counts⟩ : Int)=
      (numericSequentialMultinomial (vertices.elements.length-2)
        ((finListing (depth+2)).elements.map (fun i => (counts i).val)) : Int)*
      (((finListing (depth+1)).elements.map (fun i => if i.val=depth ∧ markEntry=true then 1 else (counts i.succ).val)).prod : Nat) := by
  rw [selfcore_chain_fixed_profile_exact_label_count vertices different depth markEntry counts]
  unfold numericPopulationSequentialCoefficient selfcoreChainProfileWeight
  have ordinary := selfcore_chain_ordinary_physical_label_count vertices different
  have totalOrdinary := total.trans ordinary.symm
  rw [ite_eq_left totalOrdinary,ite_eq_left fat]
  exact congrArg (fun size : Nat => (numericSequentialMultinomial size
    ((finListing (depth+2)).elements.map (fun i => (counts i).val)) : Int)*
    (((finListing (depth+1)).elements.map (fun i => if i.val=depth ∧ markEntry=true then 1 else (counts i.succ).val)).prod : Nat)) ordinary

end ReducibleFlow.Formal

