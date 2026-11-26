module
public import GammaCompilerModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
open scoped BigOperators
attribute [local instance] gamma_choice_finite

theorem gamma_population_product_zero {A : Type} [Finite A] (weight : A → Int)
    (a : A) (zero : weight a = 0) : populationProduct weight = 0 := by
  letI : Fintype A := Fintype.ofFinite A
  unfold populationProduct
  exact Finset.prod_eq_zero (Finset.mem_univ a) zero

theorem gamma_return_word_valid {I : Type} [Finite I] (cycles : FiniteListing I) (nodes : I → GammaNode)
    (valid : ∀ i, 0 < (nodes i).fst ∧ (nodes i).snd ≠ [] ∧ ∀ d ∈ (nodes i).snd, 0 < d)
    (partition : Setoid I) (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block))
    (nonzero : populationProduct (fun block : Quotient partition =>
      gammaBlockCoefficient (partitionBlockListing cycles partition block)
        (fun v => nodes v.val) (choices block)) ≠ 0) :
    GammaWordValid (gammaPartitionWord cycles nodes partition choices) := by
  intro node member
  obtain ⟨block, _, rfl⟩ := List.mem_map.mp member
  have contributing : gammaBlockCoefficient (partitionBlockListing cycles partition block)
      (fun v => nodes v.val) (choices block) ≠ 0 := by
    intro zero
    exact nonzero (gamma_population_product_zero _ block zero)
  have source : electionT2PhysicalChoiceSourceCoefficient (partitionBlockListing cycles partition block)
      (fun v => nodes v.val) (choices block) ≠ 0 := by
    rw [← gamma_block_coefficient_bridge (partitionBlockListing cycles partition block)
      (fun v => nodes v.val) (choices block) (fun v => (valid v.val).1)
      (fun v => (valid v.val).2.2)]
    exact contributing
  have properties :=
    election_t2_actual_nonzero_PHYSICAL_SOURCE_returned_KEY_DERIVES_positive_MINIMUM_root_PERIOD_and_complete_positive_nonempty_SORTED_GAMMA
      (partitionBlockListing cycles partition block) (fun v => nodes v.val)
      (fun v => (valid v.val).1) (fun v => (valid v.val).2.2) (fun v => (valid v.val).2.1) (choices block) source
  exact ⟨properties.2.1, properties.2.2.2.2.2.1, properties.2.2.2.2.1⟩

theorem gamma_inverse_lookup_congr {I : Type} [Finite I] (cycles : FiniteListing I) (nodes : I → GammaNode)
    (first last : List GammaNode → Int)
    (same : ∀ (partition : Setoid I), partition ≠ discretePartition I →
      ∀ choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block),
      populationProduct (fun block : Quotient partition =>
        gammaBlockCoefficient (partitionBlockListing cycles partition block)
          (fun v => nodes v.val) (choices block)) ≠ 0 →
      first (gammaPartitionWord cycles nodes partition choices) = last (gammaPartitionWord cycles nodes partition choices)) :
    gammaInverseSum cycles nodes first = gammaInverseSum cycles nodes last := by
  unfold gammaInverseSum
  apply congrArg populationSum
  funext partition
  apply congrArg (fun value => (-1 : Int) ^ (Nat.card I - Nat.card (Quotient partition.val) + 1) * value)
  unfold gammaPartitionCensus
  apply congrArg populationSum
  funext choices
  by_cases zero : populationProduct (fun block : Quotient partition.val =>
      gammaBlockCoefficient (partitionBlockListing cycles partition.val block)
        (fun v => nodes v.val) (choices block)) = 0
  · simp only [zero, Int.zero_mul]
  · exact congrArg (fun value => populationProduct (fun block : Quotient partition.val =>
      gammaBlockCoefficient (partitionBlockListing cycles partition.val block)
        (fun v => nodes v.val) (choices block)) * value)
      (same partition.val partition.property choices zero)

theorem gamma_initial_word_valid (word : List Nat) (positive : ∀ d ∈ word, 0 < d) :
    GammaWordValid (electionT2EqInitial word) := by
  intro node member
  obtain ⟨period, inside, rfl⟩ := List.mem_map.mp member
  refine ⟨positive period ((sorted_mass_list_permutation word).mem_iff.mp inside), by simp, ?_⟩
  intro d member
  have same : d = 1 := by simpa only [List.mem_singleton] using member
  simpa only [same] using Nat.zero_lt_succ 0

#print axioms gamma_return_word_valid
end ReducibleFlow.Statement
