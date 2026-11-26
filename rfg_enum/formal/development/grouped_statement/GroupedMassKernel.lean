module
public import WeightedPackages
public import ExecutableHeaderMass

/-! Inverse-contraction block kernels grouped by repeated input masses.
The numerical formula uses bounded multiplicity vectors and explicit
binomial weights, not graph counts, dictionaries or subset-list generators. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
set_option maxHeartbeats 0

instance grouped_mass_classes_finite (weights : List Nat) : Finite (MassValueClass weights) := by
  let labels := massValueClassListing weights
  letI := Fintype.ofList labels.elements labels.complete
  infer_instance

/-- One count from zero through the available multiplicity of every
distinct input mass, including mass zero when it occurs. -/
abbrev GroupedMassChoice (weights : List Nat) :=
  ∀ w : MassValueClass weights, Fin (weights.count w.val+1)

instance grouped_mass_choices_finite (weights : List Nat) : Finite (GroupedMassChoice weights) := by
  unfold GroupedMassChoice
  infer_instance

/-- A selected mass statistic: count, mass, capacity or root weight is
obtained by supplying respectively 1, w, 2^w-1 or the stated root factor. -/
def groupedMassMoment (weights : List Nat) (counts : GroupedMassChoice weights) (weight : Nat → Nat) : Nat :=
  populationSum (fun w : MassValueClass weights => (counts w).val*weight w.val)

/-- Actual number of position subsets with this complete mass histogram. -/
def groupedMassMultiplicity (weights : List Nat) (counts : GroupedMassChoice weights) : Int :=
  populationProduct (fun w : MassValueClass weights => ((weights.count w.val).choose (counts w).val : Int))

/-- Full signed retained-tree factor, with the singleton boundary explicit. -/
def groupedMassFactor (weights : List Nat) (counts : GroupedMassChoice weights) : Int :=
  (-1 : Int)^(weights.length-groupedMassMoment weights counts (fun _ => 1)) *
    ((if weights.length=1 then groupedMassMoment weights counts (fun _ => 1) else
      groupedMassMoment weights counts (fun w => 2^w-1)^(weights.length-2) *
        groupedMassMoment weights counts (fun w => (2^w-1)*2^(groupedMassMoment weights counts id-w)) : Nat) : Int)

/-- K_B(t): every multiplicity vector of retained total mass t, with its
full product-binomial multiplicity and signed retained-tree weight. -/
def groupedMassKernel (weights : List Nat) (total : Nat) : Int :=
  populationSum (fun counts : GroupedMassChoice weights => groupedMassMultiplicity weights counts *
    (if groupedMassMoment weights counts id=total then groupedMassFactor weights counts else 0))

def groupedMassExpansion (weights : List Nat) (counts : GroupedMassChoice weights) : List Nat :=
  expandMassHistogram (massValueClassListing weights).elements Subtype.val (fun w => (counts w).val)

theorem grouped_mass_expansion_moment weights counts weight :
    ((groupedMassExpansion weights counts).map weight).sum=groupedMassMoment weights counts weight := by
  rw [groupedMassExpansion,expand_mass_histogram_weighted_sum]
  exact (listing_sum (massValueClassListing weights) _).symm

theorem grouped_mass_expansion_size weights counts :
    (groupedMassExpansion weights counts).length=groupedMassMoment weights counts (fun _ => 1) := by
  rw [groupedMassExpansion,expand_mass_histogram_length,groupedMassMoment,listing_sum (massValueClassListing weights)]
  simp only [Nat.mul_one]

theorem grouped_mass_expansion_total weights counts :
    (groupedMassExpansion weights counts).sum=groupedMassMoment weights counts id := by
  simpa only [List.map_id] using grouped_mass_expansion_moment weights counts id

theorem grouped_mass_factor_expansion weights counts :
    compactMassBlockFactor weights.length (groupedMassExpansion weights counts)=groupedMassFactor weights counts := by
  unfold compactMassBlockFactor groupedMassFactor
  rw [grouped_mass_expansion_size,grouped_mass_expansion_total]
  simp only [grouped_mass_expansion_moment,AlternatingSign]

theorem grouped_mass_multiplicity_native weights counts :
    groupedMassMultiplicity weights counts=
      histogramVectorMultiplicity (massValueClassListing weights).elements (fun w => weights.count w.val) counts := by
  rw [groupedMassMultiplicity,listing_product (massValueClassListing weights)]
  simp only [histogramVectorMultiplicity,native_binomial_eq_choose]

/-- Grouping preserves arbitrary functions of the complete selected mass
word, not just its total mass or one kernel coefficient. -/
theorem grouped_mass_choice_evaluation (weights : List Nat) (value : List Nat → Int) :
    populationSum (fun counts : GroupedMassChoice weights =>
      groupedMassMultiplicity weights counts*value (groupedMassExpansion weights counts))=
    ((compactMassSubsetChoices weights).map (fun choice => (choice.snd : Int)*value choice.fst)).sum := by
  let classes := massValueClassListing weights
  let available := fun w : MassValueClass weights => weights.count w.val
  let rows := histogramChoiceVectorListing available classes
  have countRows : classes.elements.map (fun w => (w.val,available w))=massCounterRows weights := by
    unfold massCounterRows
    rw [← mass_value_class_values weights,List.map_map]
    rfl
  have enumeration := histogram_choice_rows_sum available Subtype.val classes.nodup value
  rw [countRows] at enumeration
  rw [listing_sum rows]
  refine Eq.trans ?_ enumeration
  apply congrArg List.sum
  apply List.map_congr_left
  intro counts _
  rw [grouped_mass_multiplicity_native]
  rfl

theorem grouped_mass_kernel_native (weights : List Nat) (total : Nat) :
    groupedMassKernel weights total=compactMassBlockKernel weights total := by
  let classes := massValueClassListing weights
  let available := fun w : MassValueClass weights => weights.count w.val
  let rows := histogramChoiceVectorListing available classes
  let value := fun selected : List Nat => if selected.sum=total then compactMassBlockFactor weights.length selected else 0
  have countRows : classes.elements.map (fun w => (w.val,available w))=massCounterRows weights := by
    unfold massCounterRows
    rw [← mass_value_class_values weights,List.map_map]
    rfl
  have enumeration := histogram_choice_rows_sum available Subtype.val classes.nodup value
  rw [countRows] at enumeration
  unfold groupedMassKernel compactMassBlockKernel
  rw [listing_sum rows]
  have sorted (selected : List Nat) : value (sortedMassList selected)=value selected := by
    unfold value
    rw [sorted_mass_list_total,compact_mass_block_factor_sorted]
  change (rows.elements.map (fun counts => groupedMassMultiplicity weights counts *
    (if groupedMassMoment weights counts id=total then groupedMassFactor weights counts else 0))).sum=
    ((histogramChoiceRows (massCounterRows weights)).map
      (fun choice => (choice.snd : Int)*value (sortedMassList choice.fst))).sum
  simp only [sorted]
  change (rows.elements.map (fun counts => groupedMassMultiplicity weights counts *
    (if groupedMassMoment weights counts id=total then groupedMassFactor weights counts else 0))).sum=
    ((histogramChoiceRows (massCounterRows weights)).map (fun choice => (choice.snd : Int)*value choice.fst)).sum
  rw [← enumeration]
  apply congrArg List.sum
  apply List.map_congr_left
  intro counts _
  rw [grouped_mass_multiplicity_native]
  apply congrArg (fun weight => histogramVectorMultiplicity classes.elements available counts*weight)
  change _=value (groupedMassExpansion weights counts)
  simp only [value,grouped_mass_expansion_total,grouped_mass_factor_expansion]

/-- The same K_B coefficient specified by actual retained position subsets. -/
def retainedSubsetKernel (weights : List Nat) (total : Nat) : Int :=
  let mass := fun i : Fin weights.length => weights[i.val]'i.isLt
  populationSum (fun allowed : Fin weights.length → Prop =>
    if retainedMass mass allowed=total then
      (-1 : Int)^(weights.length-Nat.card {i : Fin weights.length // allowed i}) *
        (unsignedBlock mass allowed : Int) else 0)

theorem grouped_mass_kernel_subsets weights total : groupedMassKernel weights total=retainedSubsetKernel weights total := by
  rw [grouped_mass_kernel_native,← executable_mass_block_kernel_exact]
  unfold listBlockMassKernel blockMassKernel retainedSubsetKernel
  rw [listing_sum (predicateListing (finListing weights.length).elements (finListing weights.length).complete)]
  simp only [retained_mass_bridge,blockSignedMassFactor,unsigned_block_bridge,selected_card_bridge,
    fin_listing_length,AlternatingSign]

structure GroupedMassKernelSpecification : Prop where
  exact : ∀ weights total,groupedMassKernel weights total=retainedSubsetKernel weights total
  above : ∀ weights total,weights.sum<total → groupedMassKernel weights total=0
  singleton : ∀ weight total,groupedMassKernel [weight] total=if total=weight then 1 else 0

theorem grouped_mass_kernel_package : GroupedMassKernelSpecification := by
  constructor
  · exact grouped_mass_kernel_subsets
  · intro weights total above
    rw [grouped_mass_kernel_native]
    exact compact_mass_block_kernel_above_total weights total above
  · intro weight total
    rw [grouped_mass_kernel_native,← executable_mass_block_kernel_exact]
    exact block_mass_kernel_singleton (finListing 1) (fun i => [weight][i.val]'i.isLt) total (fin_listing_length 1) ⟨0,by decide⟩

end ReducibleFlow.Statement
