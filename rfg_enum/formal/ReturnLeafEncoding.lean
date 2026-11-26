module
public import ReturnAttachment
public import InjectiveRestriction
public import BasicIdentities

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def returnLeafBase (F : Option V → Option V → Prop) (a b : V) : Prop := F (some a) (some b)

/-- The graph family counted by the return series, with the return label
fixed as `none`. Strongness of the graph after deleting it is explicit. -/
structure ReturnLeafCertificate (h : V) (F : Option V → Option V → Prop) : Prop where
  baseStrong : Strong (returnLeafBase F)
  flat : Acyclic (deleteVertex F (some h))
  loopless : ∀ v, ¬ F v v
  everywhere : ∀ root, T1T2Collapse F root
  outgoing : ∀ v, F none v ↔ v = some h
  incoming : ∃ u, ∀ v, F v none ↔ v = some u

def ReturnLeafGraph (V : Type u) (h : V) :=
  {F : Option V → Option V → Prop // ReturnLeafCertificate h F}

def FlatReturnPair (V : Type u) (h : V) :=
  {pair : ValidFlatGraph V h × V // ∀ root, T1T2Collapse (attachReturn pair.1.val pair.2 h) root}

theorem attach_return_loopless {E : V → V → Prop} {u h : V} (loopless : ∀ v, ¬ E v v) :
    ∀ v, ¬ attachReturn E u h v v := by
  intro v edge
  cases v with
  | none => exact edge
  | some v => exact loopless v edge

theorem return_leaf_base_valid {h : V} {F : Option V → Option V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (certificate : ReturnLeafCertificate h F) :
    Strong (returnLeafBase F) ∧ Acyclic (deleteVertex (returnLeafBase F) h) ∧
      (∀ v, ¬ returnLeafBase F v v) ∧ (∀ root, T1T2Collapse (returnLeafBase F) root) := by
  refine ⟨certificate.baseStrong, ?_, fun v edge => certificate.loopless (some v) edge, ?_⟩
  · intro a b edge back
    have lift : ∀ x y, deleteVertex (returnLeafBase F) h x y → deleteVertex F (some h) (some x) (some y) :=
      fun _ _ e => ⟨fun same => e.1 (Option.some.inj same), fun same => e.2.1 (Option.some.inj same), e.2.2⟩
    exact certificate.flat (some a) (some b) (lift a b edge) (reach_map some lift back)
  · intro root
    have original := hu_injective_pullback some (fun _ _ same => Option.some.inj same)
      (fun _ _ edge => edge) (collapse_hu (certificate.everywhere (some root)))
    exact (finite_collapse_iff_hu vertices complete (certificate.baseStrong root)).mpr original

noncomputable def returnLeafEntry {h : V} (graph : ReturnLeafGraph V h) : V :=
  Classical.choose graph.property.incoming

theorem return_leaf_entry_spec {h : V} (graph : ReturnLeafGraph V h) :
    ∀ v, graph.val v none ↔ v = some (returnLeafEntry graph) :=
  Classical.choose_spec graph.property.incoming

theorem return_leaf_relation_reconstruction {h : V} (graph : ReturnLeafGraph V h) :
    graph.val = attachReturn (returnLeafBase graph.val) (returnLeafEntry graph) h := by
  funext a b
  apply propext
  cases a with
  | none =>
    cases b with
    | none =>
      exact ⟨fun edge => graph.property.loopless none edge, False.elim⟩
    | some b =>
      exact (graph.property.outgoing (some b)).trans
        ⟨Option.some.inj, congrArg some⟩
  | some a =>
    cases b with
    | none =>
        exact (return_leaf_entry_spec graph (some a)).trans
          ⟨Option.some.inj, congrArg some⟩
    | some b => exact Iff.rfl

theorem return_leaf_strong {h : V} (graph : ReturnLeafGraph V h) : Strong graph.val := by
  rw [return_leaf_relation_reconstruction graph]
  exact attach_return_strong graph.property.baseStrong

noncomputable def returnPairToLeaf {h : V} (pair : FlatReturnPair V h) : ReturnLeafGraph V h := by
  let E := pair.val.1.val
  let point := pair.val.2
  refine ⟨attachReturn E point h, ?_⟩
  constructor
  · exact pair.val.1.property.1
  · exact attach_return_flat pair.val.1.property.2.1
  · exact attach_return_loopless pair.val.1.property.2.2.1
  · exact pair.property
  · intro v
    cases v with
    | none => exact ⟨False.elim, fun same => by cases same⟩
    | some v => exact ⟨congrArg some, Option.some.inj⟩
  · refine ⟨point, ?_⟩
    intro v
    cases v with
    | none => exact ⟨False.elim, fun same => by cases same⟩
    | some v => exact ⟨congrArg some, Option.some.inj⟩

noncomputable def returnLeafToPair {h : V} (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (graph : ReturnLeafGraph V h) : FlatReturnPair V h := by
  let base : ValidFlatGraph V h :=
    ⟨returnLeafBase graph.val, return_leaf_base_valid vertices complete graph.property⟩
  refine ⟨(base, returnLeafEntry graph), ?_⟩
  intro root
  have valid := graph.property.everywhere root
  rw [return_leaf_relation_reconstruction graph] at valid
  exact valid

theorem return_pair_leaf_pair {h : V} (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (pair : FlatReturnPair V h) : returnLeafToPair vertices complete (returnPairToLeaf pair) = pair := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    rfl
  · have incoming := return_leaf_entry_spec (returnPairToLeaf pair) (some pair.val.2)
    have edge : (returnPairToLeaf pair).val (some pair.val.2) none := rfl
    exact (Option.some.inj (incoming.mp edge)).symm

theorem return_leaf_pair_leaf {h : V} (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (graph : ReturnLeafGraph V h) : returnPairToLeaf (returnLeafToPair vertices complete graph) = graph := by
  apply Subtype.ext
  exact (return_leaf_relation_reconstruction graph).symm

/-- Exact fresh-return-graph / eligible-point bijection. The inverse
derives the validity of the deleted graph; it is not an input assumption. -/
theorem return_leaf_point_bijection {h : V} (vertices : List V) (complete : ∀ v, v ∈ vertices) :
    (∀ pair : FlatReturnPair V h, returnLeafToPair vertices complete (returnPairToLeaf pair) = pair) ∧
    (∀ graph : ReturnLeafGraph V h, returnPairToLeaf (returnLeafToPair vertices complete graph) = graph) :=
  ⟨return_pair_leaf_pair vertices complete, return_leaf_pair_leaf vertices complete⟩

end ReducibleFlow.Formal

