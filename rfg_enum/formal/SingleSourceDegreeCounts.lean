module
public import SingleSourceLayers
public import RefinedDAGArithmetic

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def fixedSingleSourceDAGListing (vertices : FiniteListing V) : FiniteListing (FixedSingleSourceDAG V) :=
  subtypeListing (acyclicGraphListing (sumListing unitListing vertices)) _

noncomputable def SingleSourceSinkCount (vertices : FiniteListing V) (d l : Nat) : Nat :=
  finiteCardinality ⟨subtypeListing (fixedSingleSourceDAGListing vertices) (fun graph =>
    selectionSize (sumListing unitListing vertices).elements (fun v => graph.val.val (.inl ()) v) = d ∧
      selectionSize (sumListing unitListing vertices).elements (Sink graph.val.val) = l)⟩

noncomputable def SingleSourceSinkNumber : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, d, l => SingleSourceSinkCount (finListing n) d l

theorem single_source_sink_indicator_count (vertices : FiniteListing V) (d l : Nat) :
    ((exactDAGSourceLayerGraphListing unitListing vertices).elements.map (fun graph =>
      if singleSourceLayerDegree vertices graph = d ∧
        selectionSize (sumListing unitListing vertices).elements (Sink graph.val) = l then (1 : Int) else 0)).sum =
      (SingleSourceSinkCount vertices d l : Int) := by
  have transported := weighted_sum_relabel_integer
    (exactDAGSourceLayerGraphListing unitListing vertices) (fixedSingleSourceDAGListing vertices)
    fixedSingleSourceLabels
    (fun graph => if singleSourceLayerDegree vertices graph = d ∧
      selectionSize (sumListing unitListing vertices).elements (Sink graph.val) = l then (1 : Int) else 0)
    (fun graph => if selectionSize (sumListing unitListing vertices).elements
      (fun v => graph.val.val (.inl ()) v) = d ∧
        selectionSize (sumListing unitListing vertices).elements (Sink graph.val.val) = l then (1 : Int) else 0)
    (fun _ => rfl)
  refine transported.trans ?_
  exact finite_listing_indicator_count_integer (fixedSingleSourceDAGListing vertices) _

def sourceCoverDegreeKernel (n m d : Nat) : Nat :=
  if m ≤ d then Binomial (n - m) (d - m) else 0

theorem degree_cover_sink_weight_sum (vertices : FiniteListing V) (required : V → Prop) (d : Nat)
    (active : Prop) [Decidable active] :
    ((coverPredicateListing vertices required).elements.map (fun cover =>
      if selectionSize vertices.elements cover.val = d ∧ active then (1 : Int) else 0)).sum =
      (sourceCoverDegreeKernel vertices.elements.length (selectionSize vertices.elements required) d : Int) *
        (if active then (1 : Int) else 0) := by
  have pointwise : (fun cover : CoverPredicate required =>
      if selectionSize vertices.elements cover.val = d ∧ active then (1 : Int) else 0) =
      (fun cover => (if selectionSize vertices.elements cover.val = d then (1 : Int) else 0) *
        (if active then (1 : Int) else 0)) := by
    funext cover
    by_cases degree : selectionSize vertices.elements cover.val = d <;>
      by_cases chosen : active <;> simp [degree, chosen]
  rw [pointwise, sum_map_mul_right_integer, degree_cover_indicator_sum]
  unfold sourceCoverDegreeKernel
  by_cases bounded : selectionSize vertices.elements required ≤ d <;>
    simp only [bounded, if_true, if_false]
  rfl

theorem single_source_sink_core_sum (vertices : FiniteListing V) (anchor : V) (d l : Nat) :
    (SingleSourceSinkCount vertices d l : Int) =
      ((acyclicGraphListing vertices).elements.map (fun core =>
        (sourceCoverDegreeKernel vertices.elements.length (selectionSize vertices.elements (Source core.val)) d : Int) *
          (if selectionSize vertices.elements (Sink core.val) = l then (1 : Int) else 0))).sum := by
  rw [← single_source_sink_indicator_count,
    single_source_layer_weighted_sum vertices anchor (fun degree sinks =>
      if degree = d ∧ sinks = l then (1 : Int) else 0)]
  unfold singleSourceLayerDataListing
  rw [weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro core _
  exact degree_cover_sink_weight_sum vertices (Source core.val) d
    (selectionSize vertices.elements (Sink core.val) = l)

theorem single_source_sink_count_formula (vertices : FiniteListing V) (anchor : V) (d l : Nat) :
    (SingleSourceSinkCount vertices d l : Int) =
      IntPrefixSum (vertices.elements.length + 1) (fun m =>
        (DAGSourceSinkCount vertices m l : Int) *
          (sourceCoverDegreeKernel vertices.elements.length m d : Int)) := by
  rw [single_source_sink_core_sum vertices anchor d l,
    dag_source_sink_weighted_sum vertices (fun m s =>
      (sourceCoverDegreeKernel vertices.elements.length m d : Int) * (if s = l then (1 : Int) else 0))]
  apply int_prefix_sum_congr
  intro m _
  have masks : (fun s => (DAGSourceSinkCount vertices m s : Int) *
      ((sourceCoverDegreeKernel vertices.elements.length m d : Int) * (if s = l then (1 : Int) else 0))) =
      (fun s => if s = l then (DAGSourceSinkCount vertices m s : Int) *
        (sourceCoverDegreeKernel vertices.elements.length m d : Int) else 0) := by
    funext s
    by_cases same : s = l <;> simp [same]
  rw [masks]
  by_cases bounded : l < vertices.elements.length + 1
  · exact int_prefix_sum_single _ l bounded _
  · have zero : DAGSourceSinkCount vertices m l = 0 :=
      dag_source_sink_count_above_bound vertices m l (Or.inr (by omega))
    rw [zero]
    simp only [Int.natCast_zero, Int.zero_mul]
    apply (int_prefix_sum_congr _ _ (fun _ => (0 : Int)) (fun s small => by
      have different : s ≠ l := by omega
      rw [if_neg different])).trans
    exact int_prefix_sum_constant_zero _

theorem single_source_sink_number_formula (n d l : Nat) (positive : 0 < n) :
    (SingleSourceSinkNumber (n + 1) d l : Int) =
      IntPrefixSum (n + 1) (fun m => (DAGSourceSinkNumber n m l : Int) *
        (sourceCoverDegreeKernel n m d : Int)) := by
  change (SingleSourceSinkCount (finListing n) d l : Int) = _
  rw [single_source_sink_count_formula (finListing n) ⟨0, positive⟩ d l, fin_listing_length]
  apply int_prefix_sum_congr
  intro m _
  rfl

end ReducibleFlow.Formal

