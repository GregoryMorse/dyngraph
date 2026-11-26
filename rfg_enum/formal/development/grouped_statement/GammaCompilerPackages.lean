module
public import GammaCompilerBounds
public import ElectionFunctionalPackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem gamma_compiler_equation (word : List GammaNode) :
    gammaCompiler word = gammaCompilerStep word (fun next smaller => gammaCompiler next) := by
  rw [gammaCompiler]

theorem gamma_compiler_step_physical (word : List GammaNode) (valid : GammaWordValid word)
    (previous : GammaEarlier word)
    (earlier : ∀ next smaller, GammaWordValid next → previous next smaller = gammaNumericCensus next) :
    gammaCompilerStep word previous = gammaNumericCensus word := by
  have positive : ∀ i : Fin word.length, 0 < (word[i.val]).fst :=
    fun i => (valid _ (List.getElem_mem i.isLt)).1
  let sizes := fun i : Fin word.length => (word[i.val]).fst
  let vertices := cyclicAtlasVertexListing (finListing word.length) sizes
  let action := cyclicAtlasPermutation sizes positive
  let payload := fun orbit => (word[((cyclicAtlasOrbitIndexLabels sizes positive).forward orbit).val]).snd
  have nodesValid : ∀ orbit, 0 < gammaPeriod action orbit ∧ payload orbit ≠ [] ∧ ∀ d ∈ payload orbit, 0 < d := by
    intro orbit
    refine ⟨?_, (valid _ (List.getElem_mem ((cyclicAtlasOrbitIndexLabels sizes positive).forward orbit).isLt)).2⟩
    rw [gamma_period_bridge vertices]
    exact finite_orbit_period_positive vertices action orbit
  have orbitLength : Nat.card (PermutationOrbit action) = word.length := by
    rw [listing_nat_card (permutationOrbitListing vertices action)]
    exact (permutation_orbit_listing_length_atlas vertices (finListing word.length) action sizes positive
      ⟨LabelIso.identity _, fun _ => rfl⟩).trans (fin_listing_length word.length)
  unfold gammaCompilerStep gammaNumericCensus
  rw [dite_eq_left positive, dite_eq_left positive]
  change (match vertices.elements with
    | [] => 0
    | base :: rest => if rest = [] then 1 else
      (-1 : Int) ^ (Nat.card (PermutationOrbit action) + 1) * gammaPhysicalCycle action base payload +
        gammaInverseSum (permutationOrbitListing vertices action)
          (fun orbit => (gammaPeriod action orbit, payload orbit))
          (fun next => if smaller : next.length < word.length then previous next smaller else 0)) =
    gammaPhysicalCensus action payload
  cases stock : vertices.elements with
  | nil =>
    letI : IsEmpty (GammaFixedGraph action) := ⟨fun graph => by
      have member := vertices.complete (Classical.choose graph.val.property)
      rw [stock] at member
      exact List.not_mem_nil member⟩
    simp [gammaPhysicalCensus, populationSum]
  | cons base rest =>
    dsimp only
    by_cases empty : rest = []
    · rw [ite_eq_left empty]
      have singleton : vertices.elements = [base] := by simpa only [empty] using stock
      letI : Subsingleton (Σ i : Fin word.length, Fin (sizes i)) := ⟨fun a b => by
        have first := vertices.complete a
        have last := vertices.complete b
        rw [singleton, List.mem_singleton] at first last
        exact first.trans last.symm⟩
      exact (gamma_singleton_census base action payload).symm
    · rw [ite_eq_right empty]
      have large : 2 ≤ Nat.card (Σ i : Fin word.length, Fin (sizes i)) := by
        rw [listing_nat_card vertices, stock, List.length_cons]
        have nonempty : rest.length ≠ 0 := fun zero => empty (List.length_eq_zero_iff.mp zero)
        omega
      rw [gamma_physical_package.recurrence _ vertices base action large payload (fun orbit => (nodesValid orbit).2.2)]
      apply congrArg (fun value => (-1 : Int) ^ (Nat.card (PermutationOrbit action) + 1) *
        gammaPhysicalCycle action base payload + value)
      apply gamma_inverse_lookup_congr
      intro partition different choices contributing
      have shorter := gamma_partition_word_strictly_shorter (permutationOrbitListing vertices action)
        (fun orbit => (gammaPeriod action orbit, payload orbit)) partition different choices
      rw [orbitLength] at shorter
      rw [dite_eq_left shorter]
      exact earlier _ shorter (gamma_return_word_valid (permutationOrbitListing vertices action)
        (fun orbit => (gammaPeriod action orbit, payload orbit)) nodesValid partition choices contributing)

theorem gamma_compiler_exact (word : List GammaNode) (valid : GammaWordValid word) :
    gammaCompiler word = gammaNumericCensus word := by
  have all : ∀ size, ∀ next : List GammaNode, next.length = size → GammaWordValid next →
      gammaCompiler next = gammaNumericCensus next := by
    intro size
    induction size using Nat.strongRecOn with
    | ind size previous =>
      intro next same good
      rw [gammaCompiler]
      apply gamma_compiler_step_physical next good
      intro child smaller childValid
      exact previous child.length (by omega) child rfl childValid
  exact all word.length word rfl valid

theorem compiled_some_primitive_exact (word : List Nat) :
    compiledSomePrimitive word = electionValidPrimitive .some word := by
  unfold compiledSomePrimitive
  by_cases positive : ∀ d ∈ word, 0 < d
  · rw [ite_eq_left positive]
    exact (gamma_compiler_exact _ (gamma_initial_word_valid word positive)).trans
      (election_some_primitive_gamma word positive).symm
  · rw [ite_eq_right positive]
    simp only [electionValidPrimitive, dite_eq_right positive]

#print axioms gamma_compiler_exact
#print axioms compiled_some_primitive_exact
end ReducibleFlow.Statement
