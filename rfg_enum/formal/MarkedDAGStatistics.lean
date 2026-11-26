module
public import MarkedShootingCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {A : Type u} {B : Type w}

open Classical

noncomputable def graphInDegree (vertices : FiniteListing V) (E : V → V → Prop) (r : V) : Nat :=
  selectionSize vertices.elements (fun a => E a r)

def OnlyOutputNeighbor (E : V → V → Prop) (r a : V) : Prop :=
  E a r ∧ ∀ b, E a b → b = r

noncomputable def graphMonopolyCount (vertices : FiniteListing V) (E : V → V → Prop) (r : V) : Nat :=
  selectionSize vertices.elements (OnlyOutputNeighbor E r)

theorem graph_in_degree_zero_iff_source (vertices : FiniteListing V) (E : V → V → Prop) (r : V) :
    graphInDegree vertices E r = 0 ↔ Source E r := by
  constructor
  · intro zero a edge
    exact selection_size_zero_no_member zero (vertices.complete a) edge
  · intro source
    unfold graphInDegree selectionSize
    have noEdges : vertices.elements.filter (fun a => decide (E a r)) = [] :=
      List.filter_eq_nil_iff.mpr (fun a _ => by simp [source a])
    rw [noEdges]
    rfl

theorem graph_monopoly_zero_at_source (vertices : FiniteListing V) (E : V → V → Prop) (r : V)
    (source : Source E r) : graphMonopolyCount vertices E r = 0 := by
  unfold graphMonopolyCount selectionSize
  have noEdges : vertices.elements.filter (fun a => decide (OnlyOutputNeighbor E r a)) = [] :=
    List.filter_eq_nil_iff.mpr (fun a _ => by
      have absent : ¬ OnlyOutputNeighbor E r a := fun only => source a only.1
      simp [absent])
  rw [noEdges]
  rfl

theorem source_layer_mark_indegree (first : FiniteListing A) (second : FiniteListing B)
    (core : B → B → Prop) (cross : A → B → Prop) (r : B) :
    graphInDegree (sumListing first second) (sourceLayerRelation core cross) (.inr r) =
      selectionSize first.elements (fun a => cross a r) + graphInDegree second core r := by
  have flags : (fun a => sourceLayerRelation core cross a (.inr r)) =
      Sum.elim (fun a => cross a r) (fun b => core b r) := by
    funext a
    cases a <;> rfl
  unfold graphInDegree
  rw [flags, selection_size_marked_sum]

theorem source_layer_remainder_mark_source_iff (first : FiniteListing A) (second : FiniteListing B)
    (core : B → B → Prop) (cross : A → B → Prop) (r : B) :
    Source core r ↔ graphInDegree (sumListing first second) (sourceLayerRelation core cross) (.inr r) =
      selectionSize first.elements (fun a => cross a r) := by
  rw [← graph_in_degree_zero_iff_source second core r, source_layer_mark_indegree]
  omega

theorem exact_source_layer_feeds_remainder_source (first : FiniteListing A)
    (data : ExactDAGSourceColumns A B) (r : B) (source : Source data.fst.val r) :
    0 < selectionSize first.elements (fun a => data.snd.val a r) := by
  obtain ⟨a, hit⟩ := data.snd.property r source
  have nonzero : selectionSize first.elements (fun a => data.snd.val a r) ≠ 0 := by
    intro zero
    exact selection_size_zero_no_member zero (first.complete a) hit
  omega

theorem source_layer_left_only_output (core : B → B → Prop) (cross : A → B → Prop) (r : B) (a : A) :
    OnlyOutputNeighbor (sourceLayerRelation core cross) (.inr r) (.inl a) ↔
      cross a r ∧ ∀ b, cross a b → b = r := by
  constructor
  · rintro ⟨hit, only⟩
    refine ⟨hit, fun b edge => ?_⟩
    exact Sum.inr.inj (only (.inr b) edge)
  · rintro ⟨hit, only⟩
    refine ⟨hit, ?_⟩
    intro vertex edge
    cases vertex with
    | inl b => exact False.elim edge
    | inr b => exact congrArg Sum.inr (only b edge)

theorem source_layer_right_only_output (core : B → B → Prop) (cross : A → B → Prop) (r b : B) :
    OnlyOutputNeighbor (sourceLayerRelation core cross) (.inr r) (.inr b) ↔ OnlyOutputNeighbor core r b := by
  constructor
  · rintro ⟨hit, only⟩
    exact ⟨hit, fun c edge => Sum.inr.inj (only (.inr c) edge)⟩
  · rintro ⟨hit, only⟩
    refine ⟨hit, ?_⟩
    intro vertex edge
    cases vertex with
    | inl a => exact False.elim edge
    | inr c => exact congrArg Sum.inr (only c edge)

theorem source_layer_mark_monopoly_count (first : FiniteListing A) (second : FiniteListing B)
    (core : B → B → Prop) (cross : A → B → Prop) (r : B) :
    graphMonopolyCount (sumListing first second) (sourceLayerRelation core cross) (.inr r) =
      selectionSize first.elements (fun a => cross a r ∧ ∀ b, cross a b → b = r) +
        graphMonopolyCount second core r := by
  have flags : OnlyOutputNeighbor (sourceLayerRelation core cross) (.inr r) =
      Sum.elim (fun a => cross a r ∧ ∀ b, cross a b → b = r) (OnlyOutputNeighbor core r) := by
    funext a
    apply propext
    cases a with
    | inl a => exact source_layer_left_only_output core cross r a
    | inr b => exact source_layer_right_only_output core cross r b
  unfold graphMonopolyCount
  rw [flags, selection_size_marked_sum]

abbrev MarkedSinkDAG (V : Type u) (r : V) := {graph : DAGraph V // Sink graph.val r}

noncomputable def markedSinkDAGListing (vertices : FiniteListing V) (r : V) : FiniteListing (MarkedSinkDAG V r) :=
  subtypeListing (acyclicGraphListing vertices) _

noncomputable def MarkedDAGSourceSinkCount (vertices : FiniteListing V) (r : V) (k l d o : Nat) : Nat :=
  finiteCardinality ⟨subtypeListing (markedSinkDAGListing vertices r) (fun graph =>
    selectionSize vertices.elements (Source graph.val.val) = k ∧
    selectionSize vertices.elements (Sink graph.val.val) = l ∧
    graphInDegree vertices graph.val.val r = d ∧ graphMonopolyCount vertices graph.val.val r = o)⟩

noncomputable def MarkedDAGSourceSinkNumber : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | n + 1, k, l, d, o => MarkedDAGSourceSinkCount (optionListing (finListing n)) none k l d o

theorem marked_dag_source_sink_zero_indegree_monopoly (vertices : FiniteListing V) (r : V) (k l o : Nat)
    (positive : 0 < o) : MarkedDAGSourceSinkCount vertices r k l 0 o = 0 := by
  apply cardinality_empty
  intro graph
  have source := (graph_in_degree_zero_iff_source vertices graph.val.val.val r).mp graph.property.2.2.1
  have zero := graph_monopoly_zero_at_source vertices graph.val.val.val r source
  rw [graph.property.2.2.2] at zero
  omega

end ReducibleFlow.Formal

