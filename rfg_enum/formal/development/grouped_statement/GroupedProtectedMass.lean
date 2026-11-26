module
public import GroupedMassEvaluation
public import TwoHeaderMassEvaluator

/-! Both protected roots stay in separate retained blocks. Ordinary mass
classes use the verified complete grouped assembly, with no free counts. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
set_option maxHeartbeats 0

/-- The protected root is retained, while counts describe only its ordinary
block members. The root-only block contributes one, even at root mass zero. -/
def groupedProtectedMassFactor (root : Nat) (weights : List Nat) (counts : GroupedMassChoice weights) : Int :=
  (-1 : Int)^(weights.length-groupedMassMoment weights counts (fun _ => 1)) *
    ((if weights.length=0 then 1 else (2^root-1) *
      ((2^root-1)+groupedMassMoment weights counts (fun w => 2^w-1))^(weights.length-1) *
        2^(groupedMassMoment weights counts id) : Nat) : Int)

/-- Every protected retained mass, with exact multiplicity and tree factor. -/
def groupedProtectedMassKernel (root : Nat) (weights : List Nat) (total : Nat) : Int :=
  populationSum (fun counts : GroupedMassChoice weights => groupedMassMultiplicity weights counts *
    (if root+groupedMassMoment weights counts id=total then groupedProtectedMassFactor root weights counts else 0))

theorem grouped_protected_factor_expansion root weights counts :
    compactProtectedMassBlockFactor root weights.length (groupedMassExpansion weights counts)=
      groupedProtectedMassFactor root weights counts := by
  unfold compactProtectedMassBlockFactor groupedProtectedMassFactor
  rw [grouped_mass_expansion_size,grouped_mass_expansion_total]
  simp only [grouped_mass_expansion_moment,AlternatingSign]

theorem grouped_protected_kernel_native root weights total :
    groupedProtectedMassKernel root weights total=compactProtectedMassBlockKernel root weights total := by
  let value := fun selected : List Nat =>
    if root+selected.sum=total then compactProtectedMassBlockFactor root weights.length selected else 0
  have sorted (selected : List Nat) : value (sortedMassList selected)=value selected := by
    unfold value
    rw [sorted_mass_list_total,compact_protected_mass_block_factor_sorted]
  unfold groupedProtectedMassKernel compactProtectedMassBlockKernel
  change _=((compactMassSubsetChoices weights).map
    (fun choice => (choice.snd : Int)*value (sortedMassList choice.fst))).sum
  simp only [sorted]
  rw [← grouped_mass_choice_evaluation weights value]
  apply congrArg populationSum
  funext counts
  apply congrArg (fun result => groupedMassMultiplicity weights counts*result)
  simp only [value,grouped_mass_expansion_total,grouped_protected_factor_expansion]

def groupedSingleProtectedAssembly (root : Nat) (weights : List Nat)
    (value : Nat → List Nat → Int) : Int :=
  groupedMassPairEvaluation weights (fun retained remainder =>
    ((List.finRange (root+retained.sum+1)).map (fun total =>
      groupedProtectedMassKernel root retained total.val * groupedMassAssembly remainder (value total.val))).sum)

theorem grouped_single_protected_assembly_table root weights value :
    groupedSingleProtectedAssembly root weights value=
      ((compactSingleProtectedMassAssemblies root weights).map
        (fun term => term.snd*value term.fst.fst term.fst.snd)).sum := by
  rw [groupedSingleProtectedAssembly,grouped_mass_pair_native,raw_single_protected_assembly_evaluation]
  simp only [grouped_protected_kernel_native,grouped_mass_assembly_table]

/-- The two protected blocks are removed successively, then the entire
unmarked remainder is assembled. Both root masses and the word are kept. -/
def groupedTwoProtectedAssembly (first second : Nat) (weights : List Nat)
    (value : Nat → Nat → List Nat → Int) : Int :=
  groupedMassPairEvaluation weights (fun retained remainder =>
    ((List.finRange (first+retained.sum+1)).map (fun total =>
      groupedProtectedMassKernel first retained total.val *
        groupedSingleProtectedAssembly second remainder (value total.val))).sum)

theorem grouped_two_protected_assembly_table first second weights value :
    groupedTwoProtectedAssembly first second weights value=
      ((compactTwoProtectedMassAssemblies first second weights).map
        (fun term => term.snd*value term.fst.fst term.fst.snd.fst term.fst.snd.snd)).sum := by
  rw [groupedTwoProtectedAssembly,grouped_mass_pair_native,raw_two_protected_assembly_evaluation]
  simp only [grouped_protected_kernel_native,grouped_single_protected_assembly_table]

theorem grouped_two_protected_assembly_exact first second weights value :
    groupedTwoProtectedAssembly first second weights value=listTwoProtectedMassAssemblySum first second weights value :=
  (grouped_two_protected_assembly_table first second weights value).trans
    (executable_two_protected_mass_assemblies_exact first second weights value)

theorem grouped_protected_kernel_root_only root total :
    groupedProtectedMassKernel root [] total=if total=root then 1 else 0 := by
  rw [grouped_protected_kernel_native]
  exact compact_protected_mass_block_kernel_empty root total

end ReducibleFlow.Statement
