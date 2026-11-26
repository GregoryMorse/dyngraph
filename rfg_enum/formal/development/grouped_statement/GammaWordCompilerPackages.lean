module
public import GammaWordCompilerModels
public import GammaWordDirect
public import GammaWordDeterminantPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
set_option maxHeartbeats 0
attribute [local instance] gamma_choice_finite

theorem gamma_word_compiler_equation (word : List GammaNode) :
    gammaWordCompiler word = gammaWordCompilerStep word (fun next shorter => gammaWordCompiler next) := by
  rw [gammaWordCompiler]

theorem gamma_word_empty_census : gammaNumericCensus [] = 0 := by
  have valid : GammaWordValid [] := by intro node member; simp at member
  have positive : ∀ i : Fin ([].length), 0 < (([] : List GammaNode)[i.val]).fst := fun i => Fin.elim0 i
  have output := gamma_compiler_equation []
  unfold gammaCompilerStep at output
  rw [dite_eq_left positive] at output
  change gammaCompiler [] = 0 at output
  exact (gamma_compiler_exact [] valid).symm.trans output

theorem gamma_word_unit_census (word : List GammaNode) (valid : GammaWordValid word)
    (unit : (word.map Prod.fst).sum = 1) : gammaNumericCensus word = 1 := by
  let sizes := fun i : Fin word.length => (word[i.val]).fst
  let positive := fun i : Fin word.length => (valid _ (List.getElem_mem i.isLt)).1
  let vertices := cyclicAtlasVertexListing (finListing word.length) sizes
  have length : vertices.elements.length = 1 := by
    rw [← listing_nat_card vertices,gamma_word_physical_card word]
    exact unit
  have singleton : ∃ base, vertices.elements = [base] := by
    cases stock : vertices.elements with
    | nil => simp only [stock,List.length_nil] at length; omega
    | cons base rest =>
      have empty : rest.length = 0 := by
        rw [stock,List.length_cons] at length
        omega
      exact ⟨base,congrArg (List.cons base) (List.length_eq_zero_iff.mp empty)⟩
  obtain ⟨base,listed⟩ := singleton
  have output := gamma_compiler_equation word
  unfold gammaCompilerStep at output
  rw [dite_eq_left positive] at output
  dsimp only at output
  rw [listed] at output
  change gammaCompiler word = 1 at output
  exact (gamma_compiler_exact word valid).symm.trans output

/-- Every contributing child has the original complete valid payload. The
exact input-size stratum vanishes, and every other child is strictly shorter. -/
theorem gamma_word_assembly_earlier (word : List GammaNode) (valid : GammaWordValid word)
    (previous : GammaEarlier word)
    (earlier : ∀ next shorter, GammaWordValid next → previous next shorter = gammaNumericCensus next) :
    gammaWordAssembly word (fun next => if shorter : next.length < word.length then
      (-1 : Int) ^ (word.length-next.length+1) * previous next shorter else 0) =
    gammaWordAssembly word (gammaWordInverseObservation word.length gammaNumericCensus) := by
  unfold gammaWordAssembly
  apply congrArg populationSum
  funext partition
  unfold gammaPartitionCensus
  apply congrArg populationSum
  funext choices
  let cycles := finListing word.length
  let nodes := fun i : Fin word.length => word[i.val]
  let returned := gammaPartitionWord cycles nodes partition choices
  let mass := populationProduct (fun block : Quotient partition =>
    gammaBlockCoefficient (partitionBlockListing cycles partition block) (fun v => nodes v.val) (choices block))
  change mass * (if shorter : returned.length < word.length then
    (-1 : Int) ^ (word.length-returned.length+1) * previous returned shorter else 0) =
    mass * gammaWordInverseObservation word.length gammaNumericCensus returned
  by_cases zero : mass = 0
  · simp only [zero,Int.zero_mul]
  · apply congrArg (fun value => mass * value)
    by_cases discrete : partition = discretePartition (Fin word.length)
    · have length : returned.length = word.length := by
        rw [gamma_partition_word_length,discrete]
        exact (listing_nat_card (quotientListing cycles (discretePartition (Fin word.length)))).trans
          ((discrete_mass_partition_size cycles).trans (fin_listing_length word.length))
      simp only [length,lt_self_iff_false,dite_false,gammaWordInverseObservation,ite_true]
    · have smaller : returned.length < word.length := by
        have bound := gamma_partition_word_strictly_shorter cycles nodes partition discrete choices
        rw [(listing_nat_card cycles).trans (fin_listing_length word.length)] at bound
        exact bound
      have childValid : GammaWordValid returned := gamma_return_word_valid cycles nodes
        (fun i => valid _ (List.getElem_mem i.isLt)) partition choices zero
      rw [dite_eq_left smaller,gammaWordInverseObservation,ite_eq_right (Nat.ne_of_lt smaller),earlier returned smaller childValid]

theorem gamma_word_compiler_step_exact (word : List GammaNode) (valid : GammaWordValid word)
    (previous : GammaEarlier word)
    (earlier : ∀ next shorter, GammaWordValid next → previous next shorter = gammaNumericCensus next) :
    gammaWordCompilerStep word previous = gammaNumericCensus word := by
  unfold gammaWordCompilerStep
  rw [gamma_word_det_assembly_exact word valid]
  split
  · rename_i zero
    have empty : word = [] := by
      cases word with
      | nil => rfl
      | cons root rest =>
        have positive := (valid root (List.mem_cons_self)).1
        simp only [List.map_cons,List.sum_cons] at zero
        omega
    subst word
    exact gamma_word_empty_census.symm
  · rename_i nonzero
    split
    · rename_i unit
      exact (gamma_word_unit_census word valid unit).symm
    · rename_i nonunit
      have large : 2 ≤ (word.map Prod.fst).sum := by omega
      rw [gamma_word_recurrence word valid large,gamma_word_assembly_earlier word valid previous earlier]

theorem gamma_word_compiler_exact (word : List GammaNode) (valid : GammaWordValid word) :
    gammaWordCompiler word = gammaNumericCensus word := by
  have all : ∀ size, ∀ next : List GammaNode, next.length = size → GammaWordValid next →
      gammaWordCompiler next = gammaNumericCensus next := by
    intro size
    induction size using Nat.strongRecOn with
    | ind size previous =>
      intro next same good
      rw [gammaWordCompiler]
      apply gamma_word_compiler_step_exact next good
      intro child shorter childValid
      exact previous child.length (by omega) child rfl childValid
  exact all word.length word rfl valid

theorem gamma_word_compiler_agrees (word : List GammaNode) (valid : GammaWordValid word) :
    gammaWordCompiler word = gammaCompiler word :=
  (gamma_word_compiler_exact word valid).trans (gamma_compiler_exact word valid).symm

end ReducibleFlow.Statement
