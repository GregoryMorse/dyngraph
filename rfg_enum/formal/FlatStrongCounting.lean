module
public import FlatStrongStructure

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def coverComplement (required : V → Prop) (cover : CoverPredicate required) :
    {v // ¬ required v} → Prop := fun v => cover.val v.val

def complementCover (required : V → Prop) (chosen : {v // ¬ required v} → Prop) :
    CoverPredicate required :=
  ⟨fun v => required v ∨ ∃ u : {v // ¬ required v}, u.val = v ∧ chosen u,
    fun _ needed => Or.inl needed⟩

theorem cover_complement_cover (required : V → Prop) (cover : CoverPredicate required) :
    complementCover required (coverComplement required cover) = cover := by
  apply Subtype.ext
  funext v
  apply propext
  constructor
  · rintro (needed | ⟨u, same, selected⟩)
    · exact cover.property v needed
    · exact same ▸ selected
  · intro selected
    classical
    by_cases needed : required v
    · exact Or.inl needed
    · exact Or.inr ⟨⟨v, needed⟩, rfl, selected⟩

theorem complement_cover_complement (required : V → Prop)
    (chosen : {v // ¬ required v} → Prop) :
    coverComplement required (complementCover required chosen) = chosen := by
  funext v
  apply propext
  constructor
  · rintro (needed | ⟨u, same, selected⟩)
    · exact False.elim (v.property needed)
    · exact (Subtype.ext same : u = v) ▸ selected
  · intro selected
    exact Or.inr ⟨v, rfl, selected⟩

theorem selection_size_complement (labels : List V) (required : V → Prop) :
    selectionSize labels (fun v => ¬ required v) + selectionSize labels required = labels.length := by
  classical
  induction labels with
  | nil => rfl
  | cons a labels ih =>
      by_cases needed : required a <;>
        simp [selectionSize, needed] at ih ⊢ <;> omega

theorem cover_predicate_count (vertices : FiniteListing V) (required : V → Prop) :
    finiteCardinality ⟨coverPredicateListing vertices required⟩ =
      2 ^ (vertices.elements.length - selectionSize vertices.elements required) := by
  let complement := subtypeListing vertices (fun v => ¬ required v)
  let predicates := predicateListing complement.elements complement.complete
  rw [cardinality_bijection _ ⟨predicates⟩ (coverComplement required) (complementCover required)
    (cover_complement_cover required) (complement_cover_complement required),
    cardinality_predicates complement, selection_size_listing]
  have split := selection_size_complement vertices.elements required
  have size : selectionSize vertices.elements (fun v => ¬ required v) =
      vertices.elements.length - selectionSize vertices.elements required := by omega
  rw [size]

theorem flat_strong_graph_weighted_count (vertices : FiniteListing V) :
    finiteCardinality ⟨flatStrongGraphListing (optionVertexListing vertices) none⟩ =
      ((dagraphListing vertices).elements.map (fun dag =>
        2 ^ (vertices.elements.length - selectionSize vertices.elements (Source dag.val)) *
          2 ^ (vertices.elements.length - selectionSize vertices.elements (Sink dag.val)))).sum := by
  rw [flat_strong_data_bijection vertices]
  have total : finiteCardinality ⟨flatStrongDataListing vertices⟩ =
      ((dagraphListing vertices).elements.map (fun dag => finiteCardinality
        ⟨productListing (coverPredicateListing vertices (Source dag.val))
          (coverPredicateListing vertices (Sink dag.val))⟩)).sum :=
    cardinality_sigma
      (B := fun dag : DAGraph V => CoverPredicate (Source dag.val) × CoverPredicate (Sink dag.val))
      (dagraphListing vertices)
      (fun dag => ⟨productListing (coverPredicateListing vertices (Source dag.val))
        (coverPredicateListing vertices (Sink dag.val))⟩) ⟨flatStrongDataListing vertices⟩
  apply total.trans
  apply congrArg List.sum
  apply List.map_congr_left
  intro dag _
  rw [cardinality_product ⟨coverPredicateListing vertices (Source dag.val)⟩
    ⟨coverPredicateListing vertices (Sink dag.val)⟩,
    cover_predicate_count vertices (Source dag.val), cover_predicate_count vertices (Sink dag.val)]

noncomputable def DAGSourceSinkCount (vertices : FiniteListing V) (k l : Nat) : Nat :=
  finiteCardinality ⟨subtypeListing (dagraphListing vertices) (fun dag =>
    selectionSize vertices.elements (Source dag.val) = k ∧
      selectionSize vertices.elements (Sink dag.val) = l)⟩

noncomputable def dagSourceSinkTag (vertices : FiniteListing V) (dag : DAGraph V) :
    Fin (vertices.elements.length + 1) × Fin (vertices.elements.length + 1) :=
  (⟨selectionSize vertices.elements (Source dag.val), Nat.lt_succ_of_le (selection_size_bound _ _)⟩,
    ⟨selectionSize vertices.elements (Sink dag.val), Nat.lt_succ_of_le (selection_size_bound _ _)⟩)

theorem dag_source_sink_tag_iff (vertices : FiniteListing V) (dag : DAGraph V)
    (tag : Fin (vertices.elements.length + 1) × Fin (vertices.elements.length + 1)) :
    dagSourceSinkTag vertices dag = tag ↔
      selectionSize vertices.elements (Source dag.val) = tag.1.val ∧
        selectionSize vertices.elements (Sink dag.val) = tag.2.val := by
  constructor
  · intro same
    exact ⟨congrArg (fun pair => pair.1.val) same, congrArg (fun pair => pair.2.val) same⟩
  · rintro ⟨sources, sinks⟩
    exact Prod.ext (Fin.ext sources) (Fin.ext sinks)

theorem dag_source_sink_tag_count (vertices : FiniteListing V)
    (tag : Fin (vertices.elements.length + 1) × Fin (vertices.elements.length + 1)) :
    ((dagraphListing vertices).elements.filter (fun dag => decide (dagSourceSinkTag vertices dag = tag))).length =
      DAGSourceSinkCount vertices tag.1.val tag.2.val := by
  classical
  rw [DAGSourceSinkCount, cardinality_from_listing _
    (subtypeListing (dagraphListing vertices) (fun dag =>
      selectionSize vertices.elements (Source dag.val) = tag.1.val ∧
        selectionSize vertices.elements (Sink dag.val) = tag.2.val)), subtypeListing_length]
  congr 1

theorem flat_strong_source_sink_formula (vertices : FiniteListing V) :
    finiteCardinality ⟨flatStrongGraphListing (optionVertexListing vertices) none⟩ =
      NatPrefixSum (vertices.elements.length + 1) (fun k =>
        NatPrefixSum (vertices.elements.length + 1) (fun l =>
          DAGSourceSinkCount vertices k l * 2 ^ (vertices.elements.length - k) *
            2 ^ (vertices.elements.length - l))) := by
  classical
  rw [flat_strong_graph_weighted_count vertices]
  let tag := dagSourceSinkTag vertices
  let weight : Fin (vertices.elements.length + 1) × Fin (vertices.elements.length + 1) → Nat :=
    fun pair => 2 ^ (vertices.elements.length - pair.1.val) * 2 ^ (vertices.elements.length - pair.2.val)
  change (((dagraphListing vertices).elements).map (fun dag => weight (tag dag))).sum = _
  rw [finite_weighted_grouping (dagraphListing vertices).elements
    (productListing (finListing (vertices.elements.length + 1)) (finListing (vertices.elements.length + 1)))
    tag weight, weighted_product_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  rw [dag_source_sink_tag_count vertices (k, l)]
  exact (Nat.mul_assoc _ _ _).symm

noncomputable def FlatStrongNumber : Nat → Nat
  | 0 => 0
  | n + 1 => finiteCardinality ⟨flatStrongGraphListing (optionVertexListing (finListing n)) none⟩

noncomputable def DAGSourceSinkNumber (n k l : Nat) : Nat := DAGSourceSinkCount (finListing n) k l

theorem flat_strong_number_formula (n : Nat) :
    FlatStrongNumber (n + 1) =
      NatPrefixSum (n + 1) (fun k => NatPrefixSum (n + 1) (fun l =>
        DAGSourceSinkNumber n k l * 2 ^ (n - k) * 2 ^ (n - l))) := by
  have count := flat_strong_source_sink_formula (finListing n)
  simpa only [FlatStrongNumber, DAGSourceSinkNumber, fin_listing_length] using count

theorem flat_strong_empty_count (vertices : FiniteListing V) (empty : ∀ _v : V, False) :
    finiteCardinality ⟨flatStrongGraphListing (optionVertexListing vertices) none⟩ = 1 := by
  let graph : FlatStrongGraph (Option V) none := ⟨fun _ _ => False,
    (by intro a b; cases a with
        | none => cases b with
          | none => exact Reach.refl
          | some b => exact False.elim (empty b)
        | some a => exact False.elim (empty a)),
    (by intro a b edge _; exact edge.2.2), (by intro _ edge; exact edge)⟩
  have unique : ∀ g : FlatStrongGraph (Option V) none, g = graph := by
    intro g
    apply Subtype.ext
    funext a b
    apply propext
    constructor
    · intro edge
      cases a with
      | some a => exact empty a
      | none =>
          cases b with
          | some b => exact empty b
          | none => exact g.property.2.2 none edge
    · exact False.elim
  rw [cardinality_bijection _ ⟨unitListing⟩ (fun _ => ()) (fun _ => graph)
    (fun g => (unique g).symm) (fun v => by cases v; rfl)]
  exact cardinality_from_listing _ unitListing

theorem flat_strong_number_one : FlatStrongNumber 1 = 1 :=
  flat_strong_empty_count (finListing 0) Fin.elim0

end ReducibleFlow.Formal

