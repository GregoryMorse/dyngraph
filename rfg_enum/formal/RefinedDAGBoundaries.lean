module
public import RefinedDAGSourcePeeling
public import EmptyMassAssembly

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem dag_source_count_positive (vertices : FiniteListing V) (anchor : V) (graph : DAGraph V) :
    0 < selectionSize vertices.elements (Source graph.val) := by
  obtain ⟨source, noIncoming⟩ := finite_acyclic_has_source vertices graph.property ⟨anchor⟩
  have nonzero : selectionSize vertices.elements (Source graph.val) ≠ 0 :=
    fun zero => selection_size_zero_no_member zero (vertices.complete source) noIncoming
  omega

theorem dag_sink_count_positive (vertices : FiniteListing V) (anchor : V) (graph : DAGraph V) :
    0 < selectionSize vertices.elements (Sink graph.val) := by
  obtain ⟨sink, noOutgoing, _⟩ := dag_reaches_sink vertices graph.property anchor
  have nonzero : selectionSize vertices.elements (Sink graph.val) ≠ 0 :=
    fun zero => selection_size_zero_no_member zero (vertices.complete sink) noOutgoing
  omega

theorem dag_source_sink_count_no_sources (vertices : FiniteListing V) (anchor : V) (l : Nat) :
    DAGSourceSinkCount vertices 0 l = 0 := by
  apply cardinality_empty
  intro graph
  have positive := dag_source_count_positive vertices anchor graph.val
  have zero := graph.property.1
  omega

theorem dag_source_sink_count_no_sinks (vertices : FiniteListing V) (anchor : V) (k : Nat) :
    DAGSourceSinkCount vertices k 0 = 0 := by
  apply cardinality_empty
  intro graph
  have positive := dag_sink_count_positive vertices anchor graph.val
  have zero := graph.property.2
  omega

theorem dag_source_sink_count_above_bound (vertices : FiniteListing V) (k l : Nat)
    (large : vertices.elements.length < k ∨ vertices.elements.length < l) :
    DAGSourceSinkCount vertices k l = 0 := by
  apply cardinality_empty
  intro graph
  have sourceBound := selection_size_bound vertices.elements (Source graph.val.val)
  have sinkBound := selection_size_bound vertices.elements (Sink graph.val.val)
  have sources := graph.property.1
  have sinks := graph.property.2
  omega

theorem dag_source_sink_count_empty (vertices : FiniteListing V) (empty : ∀ _ : V, False) (k l : Nat) :
    DAGSourceSinkCount vertices k l = if k = 0 ∧ l = 0 then 1 else 0 := by
  let graph : DAGraph V := ⟨fun _ _ => False, fun _ _ edge _ => edge⟩
  have unique : ∀ other : DAGraph V, other = graph := by
    intro other
    apply Subtype.ext
    funext a b
    exact False.elim (empty a)
  have graphs := finite_listing_unique (dagraphListing vertices) graph unique
  have sourceZero : selectionSize vertices.elements (Source graph.val) = 0 := by
    rw [finite_listing_empty vertices empty]
    rfl
  have sinkZero : selectionSize vertices.elements (Sink graph.val) = 0 := by
    rw [finite_listing_empty vertices empty]
    rfl
  unfold DAGSourceSinkCount
  rw [cardinality_from_listing, subtypeListing_length, graphs]
  by_cases accepted : k = 0 ∧ l = 0
  · have hit : selectionSize vertices.elements (Source graph.val) = k ∧
        selectionSize vertices.elements (Sink graph.val) = l := by omega
    simp [hit, accepted]
  · have miss : ¬ (selectionSize vertices.elements (Source graph.val) = k ∧
        selectionSize vertices.elements (Sink graph.val) = l) := by omega
    simp [miss, accepted]

theorem dag_source_sink_number_zero (k l : Nat) :
    DAGSourceSinkNumber 0 k l = if k = 0 ∧ l = 0 then 1 else 0 :=
  dag_source_sink_count_empty (finListing 0) (fun v => Fin.elim0 v) k l

theorem dag_source_sink_number_no_sources (n l : Nat) (positive : 0 < n) :
    DAGSourceSinkNumber n 0 l = 0 :=
  dag_source_sink_count_no_sources (finListing n) ⟨0, positive⟩ l

theorem dag_source_sink_number_no_sinks (n k : Nat) (positive : 0 < n) :
    DAGSourceSinkNumber n k 0 = 0 :=
  dag_source_sink_count_no_sinks (finListing n) ⟨0, positive⟩ k

theorem dag_source_sink_number_above_bound (n k l : Nat) (large : n < k ∨ n < l) :
    DAGSourceSinkNumber n k l = 0 :=
  dag_source_sink_count_above_bound (finListing n) k l (by rw [fin_listing_length]; exact large)

theorem dag_source_sink_number_source_recurrence_all (n k l : Nat) :
    (DAGSourceSinkNumber n k l : Int) = (Binomial n k : Int) *
      dagSourceLayerNumericWeight k (n - k) (fun s => if s = l then (1 : Int) else 0) := by
  by_cases bounded : k ≤ n
  · exact dag_source_sink_number_source_recurrence n k l bounded
  · have large : n < k := by omega
    rw [dag_source_sink_number_above_bound n k l (Or.inl large), binomial_above n k large,
      Int.natCast_zero, Int.zero_mul]

end ReducibleFlow.Formal

