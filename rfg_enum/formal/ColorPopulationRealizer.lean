module
public import FiberPopulationPushforward

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

/-- A concrete class word: every class is repeated its requested population. -/
def colorPopulationWord (classes : List I) (counts : I → Nat) : List I :=
  classes.flatMap (fun i => List.replicate (counts i) i)

theorem color_population_word_length (classes : List I) (counts : I → Nat) :
    (colorPopulationWord classes counts).length = (classes.map counts).sum := by
  simp [colorPopulationWord, List.length_flatMap]

theorem color_population_word_fiber [DecidableEq I] (classes : List I)
    (unique : classes.Nodup) (counts : I → Nat) (i : I) :
    ((colorPopulationWord classes counts).filter (fun j => decide (j = i))).length =
      if i ∈ classes then counts i else 0 := by
  induction classes with
  | nil => simp [colorPopulationWord]
  | cons head tail ih =>
    have separate := List.nodup_cons.mp unique
    have rest := ih separate.2
    change ((List.replicate (counts head) head ++ colorPopulationWord tail counts).filter
      (fun j => decide (j = i))).length = _
    rw [List.filter_append, List.length_append, List.filter_replicate, rest]
    by_cases same : head = i
    · subst head
      have absent : i ∉ tail := separate.1
      simp [absent]
    · have reverse : i ≠ head := Ne.symm same
      simp [same, reverse]

theorem selection_size_computable_filter (labels : List V) (chosen : V → Prop)
    [DecidablePred chosen] :
    selectionSize labels chosen = (labels.filter (fun v => decide (chosen v))).length := by
  unfold selectionSize
  apply congrArg (fun test : V → Bool => (labels.filter test).length)
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]

/-- No choice operator is used: a vertex receives the class at its listing index. -/
def colorPopulationOrderedAssignment [DecidableEq V] (vertices : FiniteListing V)
    (classes : FiniteListing I) (counts : I → Nat)
    (total : (classes.elements.map counts).sum = vertices.elements.length) (v : V) : I :=
  (colorPopulationWord classes.elements counts)[vertices.elements.idxOf v]'(by
    rw [color_population_word_length, total]
    exact List.idxOf_lt_length_of_mem (vertices.complete v))

theorem color_population_ordered_assignment_word [DecidableEq V]
    (vertices : FiniteListing V) (classes : FiniteListing I) (counts : I → Nat)
    (total : (classes.elements.map counts).sum = vertices.elements.length) :
    vertices.elements.map (colorPopulationOrderedAssignment vertices classes counts total) =
      colorPopulationWord classes.elements counts := by
  apply List.ext_getElem
  · rw [List.length_map, color_population_word_length, total]
  · intro k before after
    have bounded : k < vertices.elements.length := by simpa only [List.length_map] using before
    simp only [List.getElem_map, colorPopulationOrderedAssignment,
      vertices.nodup.idxOf_getElem k bounded]

theorem color_population_ordered_assignment_fiber [DecidableEq V] [DecidableEq I]
    (vertices : FiniteListing V) (classes : FiniteListing I) (counts : I → Nat)
    (total : (classes.elements.map counts).sum = vertices.elements.length) (i : I) :
    (tagFiberListing vertices (colorPopulationOrderedAssignment vertices classes counts total) i).elements.length =
      counts i := by
  have words := congrArg (fun word : List I => (word.filter (fun j => decide (j = i))).length)
    (color_population_ordered_assignment_word vertices classes counts total)
  rw [List.filter_map, List.length_map] at words
  have fiber := selection_size_listing vertices
    (fun v => colorPopulationOrderedAssignment vertices classes counts total v = i)
  rw [selection_size_computable_filter] at fiber
  change (tagFiberListing vertices (colorPopulationOrderedAssignment vertices classes counts total) i).elements.length =
    (vertices.elements.filter (fun v =>
      decide (colorPopulationOrderedAssignment vertices classes counts total v = i))).length at fiber
  exact fiber.trans (words.trans (by
    rw [color_population_word_fiber classes.elements classes.nodup counts i, if_pos (classes.complete i)]))

theorem color_population_ordered_assignment_realizes [DecidableEq V] [DecidableEq I]
    (vertices : FiniteListing V) (classes : FiniteListing I)
    (counts : ColorPopulationVector vertices I)
    (total : (classes.elements.map (fun i => (counts i).val)).sum = vertices.elements.length) :
    colorPopulationVector vertices
      (colorPopulationOrderedAssignment vertices classes (fun i => (counts i).val) total) = counts := by
  funext i
  exact Fin.ext (color_population_ordered_assignment_fiber vertices classes
    (fun j => (counts j).val) total i)

theorem color_population_vector_total (vertices : FiniteListing V) (classes : FiniteListing I)
    (tag : V → I) :
    (classes.elements.map (fun i => (colorPopulationVector vertices tag i).val)).sum =
      vertices.elements.length := by
  have grouped := color_population_weighted_sum vertices classes tag (fun _ => 1)
  simp only [Nat.mul_one] at grouped
  exact grouped.symm.trans ((sum_map_constant vertices.elements 1).trans (Nat.mul_one _))

/-- Arbitrary finite population vectors are realizable exactly when their row sum is correct. -/
theorem color_population_vector_realizable_iff [DecidableEq V] [DecidableEq I]
    (vertices : FiniteListing V) (classes : FiniteListing I)
    (counts : ColorPopulationVector vertices I) :
    (∃ tag : V → I, colorPopulationVector vertices tag = counts) ↔
      (classes.elements.map (fun i => (counts i).val)).sum = vertices.elements.length := by
  constructor
  · rintro ⟨tag, same⟩
    rw [← same]
    exact color_population_vector_total vertices classes tag
  · intro total
    exact ⟨colorPopulationOrderedAssignment vertices classes (fun i => (counts i).val) total,
      color_population_ordered_assignment_realizes vertices classes counts total⟩

/-- The existential support test is replaced by a decidable arithmetic row-sum test. -/
def numericColorPopulationCoefficient (total : Nat) (classes : List I) (counts : I → Nat) : Nat :=
  if (classes.map counts).sum = total then
    Factorial total / (classes.map (fun i => Factorial (counts i))).prod else 0

theorem color_population_vector_coefficient_numeric [DecidableEq V] [DecidableEq I]
    (vertices : FiniteListing V) (classes : FiniteListing I)
    (counts : ColorPopulationVector vertices I) :
    colorPopulationVectorCoefficient vertices classes counts =
      numericColorPopulationCoefficient vertices.elements.length classes.elements (fun i => (counts i).val) := by
  unfold colorPopulationVectorCoefficient numericColorPopulationCoefficient
  rw [propext (color_population_vector_realizable_iff vertices classes counts)]
  by_cases total : (classes.elements.map (fun i => (counts i).val)).sum = vertices.elements.length
  · simp only [if_pos total]
  · simp only [if_neg total]

theorem numeric_color_population_wrong_total (total : Nat) (classes : List I) (counts : I → Nat)
    (wrong : (classes.map counts).sum ≠ total) :
    numericColorPopulationCoefficient total classes counts = 0 := by
  simp [numericColorPopulationCoefficient, wrong]

end ReducibleFlow.Formal

