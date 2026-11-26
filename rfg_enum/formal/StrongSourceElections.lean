module
public import ElectionSmallBoundaries

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem strong_component_membership (E : V → V → Prop) (strong : Strong E)
    (C : Component E) (v : V) : componentOf E v = C := by
  obtain ⟨t, representative⟩ := component_representative E C
  exact (component_eq_iff.mpr ⟨strong v t, strong t v⟩).trans representative

theorem strong_component_source (E : V → V → Prop) (strong : Strong E)
    (C : Component E) : Source (Condensation E) C := by
  intro D edge
  obtain ⟨v, representative⟩ := component_representative E D
  exact edge.1 (representative.symm.trans (strong_component_membership E strong C v))

noncomputable def strongHeaderElection (E : V → V → Prop) (strong : Strong E)
    (h : V) : HeaderElection E := fun C => ⟨h, strong_component_membership E strong C.val h⟩

noncomputable def strongComponentIso (E : V → V → Prop) (strong : Strong E)
    (C : Component E) : GraphIso (componentRelation E C) E where
  forward v := v.val
  backward v := ⟨v, strong_component_membership E strong C v⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := rfl
  edge_iff _ _ := Iff.rfl

theorem strong_header_election_iff (vertices : FiniteListing V) (E : V → V → Prop)
    (strong : Strong E) (h : V) :
    T1T2Collapse (electionRelation E (strongHeaderElection E strong h)) none ↔ T1T2Collapse E h := by
  rw [election_structure_iff vertices E (strongHeaderElection E strong h)]
  constructor
  · rintro ⟨_, valid⟩
    let C : SourceComponent E := ⟨componentOf E h, strong_component_source E strong _⟩
    exact (finite_graph_iso_collapse_iff (subtypeListing vertices _) vertices
      (strongComponentIso E strong C.val) (strongHeaderElection E strong h C)
      (fun v => component_relation_strong E C.val _ v)).mp (valid C)
  · intro collapsed
    constructor
    · intro C nonSource
      exact False.elim (nonSource (strong_component_source E strong C))
    · intro C
      exact (finite_graph_iso_collapse_iff (subtypeListing vertices _) vertices
        (strongComponentIso E strong C.val) (strongHeaderElection E strong h C)
        (fun v => component_relation_strong E C.val _ v)).mpr collapsed

theorem strong_some_election_iff (vertices : FiniteListing V) (E : V → V → Prop)
    (strong : Strong E) (nonempty : Nonempty V) :
    SomeElectionReducible E ↔ ∃ h : V, T1T2Collapse E h := by
  constructor
  · rintro ⟨election, valid⟩
    let t := Classical.choice nonempty
    let C : SourceComponent E := ⟨componentOf E t, strong_component_source E strong _⟩
    have localValid := ((election_structure_iff vertices E election).mp valid).2 C
    exact ⟨(election C).val, (finite_graph_iso_collapse_iff (subtypeListing vertices _) vertices
      (strongComponentIso E strong C.val) (election C)
      (fun v => component_relation_strong E C.val _ v)).mp localValid⟩
  · rintro ⟨h, valid⟩
    exact ⟨strongHeaderElection E strong h, (strong_header_election_iff vertices E strong h).mpr valid⟩

theorem strong_every_election_iff (vertices : FiniteListing V) (E : V → V → Prop)
    (strong : Strong E) : EveryElectionReducible E ↔ ∀ h : V, T1T2Collapse E h := by
  constructor
  · intro all h
    exact (strong_header_election_iff vertices E strong h).mp (all (strongHeaderElection E strong h))
  · intro all election
    apply (election_structure_iff vertices E election).mpr
    constructor
    · intro C nonSource
      exact False.elim (nonSource (strong_component_source E strong C))
    · intro C
      exact (finite_graph_iso_collapse_iff (subtypeListing vertices _) vertices
        (strongComponentIso E strong C.val) (election C)
        (fun v => component_relation_strong E C.val _ v)).mpr (all (election C).val)

end ReducibleFlow.Formal

