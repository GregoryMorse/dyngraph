module
public import TerminalProductionCounting
public import ConeLabelCounting
public import WeightedGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

noncomputable def transportTwoRootTerminalGraph {a b : V} {c d : W} (labels : LabelIso V W)
    (target : FiniteListing W) (first : labels.forward a = c) (second : labels.forward b = d)
    (graph : TwoRootTerminalGraph V a b) : TwoRootTerminalGraph W c d :=
  ⟨transportedRelation labels graph.val, by
    have terminal := graph_iso_two_root_terminal target (transportedRelationIso labels graph.val) graph.property
    simpa only [transportedRelationIso, first, second] using terminal⟩

theorem terminal_graph_transport_roundtrip {a b : V} {c d : W} (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W)
    (first : labels.forward a = c) (second : labels.forward b = d)
    (graph : TwoRootTerminalGraph V a b) :
    transportTwoRootTerminalGraph labels.symm source (label_iso_backward_root labels first)
      (label_iso_backward_root labels second)
      (transportTwoRootTerminalGraph labels target first second graph) = graph :=
  Subtype.ext (transported_relation_roundtrip labels graph.val)

theorem terminal_graph_count_relabel {a b : V} {c d : W} (source : FiniteListing V)
    (target : FiniteListing W) (labels : LabelIso V W)
    (first : labels.forward a = c) (second : labels.forward b = d) :
    finiteCardinality ⟨twoRootTerminalGraphListing source a b⟩ =
      finiteCardinality ⟨twoRootTerminalGraphListing target c d⟩ := by
  apply cardinality_bijection _ _ (transportTwoRootTerminalGraph labels target first second)
    (transportTwoRootTerminalGraph labels.symm source (label_iso_backward_root labels first)
      (label_iso_backward_root labels second))
  · exact terminal_graph_transport_roundtrip labels source target first second
  · intro graph
    apply Subtype.ext
    exact transported_relation_roundtrip labels.symm graph.val

theorem terminal_graph_equal_marks_count (vertices : FiniteListing V) (b : V) :
    finiteCardinality ⟨twoRootTerminalGraphListing vertices b b⟩ = 0 := by
  let empty : FiniteListing (TwoRootTerminalGraph V b b) :=
    ⟨[], List.nodup_nil, fun graph => False.elim (graph.property.distinct rfl)⟩
  exact cardinality_from_listing _ empty

theorem terminal_graph_first_mark_independent (vertices : FiniteListing V) {e f b : V}
    (first : e ≠ b) (second : f ≠ b) :
    finiteCardinality ⟨twoRootTerminalGraphListing vertices e b⟩ =
      finiteCardinality ⟨twoRootTerminalGraphListing vertices f b⟩ := by
  classical
  apply terminal_graph_count_relabel vertices vertices (swapLabelIso e f) (swap_labels_first e f)
  simp [swapLabelIso, swapLabels, Ne.symm first, Ne.symm second]

theorem terminal_entry_count_sum (vertices : FiniteListing V) {e b : V} (different : e ≠ b) :
    (vertices.elements.map (fun entry =>
      finiteCardinality ⟨twoRootTerminalGraphListing vertices entry b⟩)).sum =
      (vertices.elements.length - 1) * finiteCardinality ⟨twoRootTerminalGraphListing vertices e b⟩ := by
  classical
  let count := finiteCardinality ⟨twoRootTerminalGraphListing vertices e b⟩
  let weight := fun entry => finiteCardinality ⟨twoRootTerminalGraphListing vertices entry b⟩
  have rows : (fun entry => weight entry + if entry = b then count else 0) = (fun _ => count) := by
    funext entry
    by_cases atB : entry = b
    · subst entry
      change finiteCardinality ⟨twoRootTerminalGraphListing vertices b b⟩ +
        (if b = b then count else 0) = count
      rw [terminal_graph_equal_marks_count vertices b, if_pos rfl, Nat.zero_add]
    · have same := terminal_graph_first_mark_independent vertices atB different
      simp only [weight, same, if_neg atB, Nat.add_zero, count]
  have totals := congrArg (fun f : V → Nat => (vertices.elements.map f).sum) rows
  rw [sum_map_add_weights, sum_map_single_weight vertices.nodup b (vertices.complete b),
    sum_map_constant] at totals
  have positive : 0 < vertices.elements.length := List.length_pos_of_mem (vertices.complete b)
  have size : vertices.elements.length = (vertices.elements.length - 1) + 1 := by omega
  have expanded : vertices.elements.length * count = (vertices.elements.length - 1) * count + count := by
    calc
      vertices.elements.length * count = ((vertices.elements.length - 1) + 1) * count :=
        congrArg (fun n => n * count) size
      _ = (vertices.elements.length - 1) * count + count := by rw [Nat.add_mul, Nat.one_mul]
  change (vertices.elements.map weight).sum = (vertices.elements.length - 1) * count
  omega

theorem terminal_fixed_block_count_by_marks (innerVertices : FiniteListing V)
    (outerVertices : FiniteListing W) (a : W) {e b : V} (different : e ≠ b) :
    finiteCardinality ⟨fixedBlockTerminalGraphListing innerVertices outerVertices a b⟩ =
      (innerVertices.elements.length - 1) *
        finiteCardinality ⟨twoRootTerminalGraphListing innerVertices e b⟩ *
        (2 * Factorial (outerVertices.elements.length - 1)) := by
  rw [terminal_fixed_block_count innerVertices outerVertices a b,
    terminal_entry_count_sum innerVertices different]

end ReducibleFlow.Formal

