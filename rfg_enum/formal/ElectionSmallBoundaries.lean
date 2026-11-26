module
public import ElectionStructure
public import RootReturnCoverage

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem acyclic_hu_at_any_root (E : V → V → Prop) (root : V) (acyclic : Acyclic E) :
    HUreducible E root :=
  ⟨E, fun _ _ edge => edge, acyclic, fun _ _ edge absent => False.elim (absent edge)⟩

theorem election_relation_acyclic (E : V → V → Prop) (election : HeaderElection E)
    (acyclic : Acyclic E) : Acyclic (electionRelation E election) := by
  intro a b edge back
  cases a with
  | none =>
    have same := source_reach_only (election_virtual_root_source E election) back
    subst b
    exact edge
  | some a =>
    cases b with
    | none => exact edge
    | some b => exact acyclic a b edge ((election_real_reach_iff E election b a).mp back)

theorem acyclic_every_election (vertices : FiniteListing V) (E : V → V → Prop)
    (acyclic : Acyclic E) : EveryElectionReducible E := by
  intro election
  exact (finite_collapse_iff_hu (optionListing vertices).elements (optionListing vertices).complete
    (election_virtual_flow vertices E election)).mpr
    (acyclic_hu_at_any_root _ none (election_relation_acyclic E election acyclic))

theorem acyclic_some_every_election_iff (vertices : FiniteListing V) (E : V → V → Prop)
    (acyclic : Acyclic E) : SomeElectionReducible E ↔ EveryElectionReducible E :=
  ⟨fun _ => acyclic_every_election vertices E acyclic, every_election_implies_some E⟩

theorem two_vertex_hu (E : V → V → Prop) (root : V)
    (two : ∀ a b : V, a = root ∨ b = root ∨ a = b) : HUreducible E root := by
  classical
  let A : V → V → Prop := fun a b => E a b ∧ a ≠ b ∧ b ≠ root
  have tails : ∀ a b, A a b → a = root := by
    intro a b edge
    rcases two a b with same | same | same
    · exact same
    · exact False.elim (edge.2.2 same)
    · exact False.elim (edge.2.1 same)
  have source : Source A root := fun _ edge => edge.2.2 rfl
  refine ⟨A, fun _ _ edge => edge.1, ?_, ?_⟩
  · intro a b edge back
    have tail := tails a b edge
    subst a
    exact edge.2.2 (source_reach_only source back)
  · intro a b edge absent
    by_cases same : b = root
    · exact Or.inl same
    by_cases loop : a = b
    · exact Or.inr (Or.inl loop.symm)
    exact False.elim (absent ⟨edge, loop, same⟩)

theorem small_listing_two_vertices (vertices : FiniteListing V)
    (small : vertices.elements.length ≤ 2) (root a b : V) : a = root ∨ b = root ∨ a = b := by
  have rootIn := vertices.complete root
  have aIn := vertices.complete a
  have bIn := vertices.complete b
  cases same : vertices.elements with
  | nil => simp [same] at rootIn
  | cons x tail =>
    cases tail with
    | nil =>
      have aSame : a = x := by simpa [same] using aIn
      have rootSame : root = x := by simpa [same] using rootIn
      exact Or.inl (aSame.trans rootSame.symm)
    | cons y rest =>
      have empty : rest = [] := by
        have bound : rest.length + 2 ≤ 2 := by simpa only [same, List.length_cons] using small
        exact List.length_eq_zero_iff.mp (by omega)
      subst rest
      have rootChoice : root = x ∨ root = y := by simpa [same] using rootIn
      have aChoice : a = x ∨ a = y := by simpa [same] using aIn
      have bChoice : b = x ∨ b = y := by simpa [same] using bIn
      rcases rootChoice with rootSame | rootSame <;>
        rcases aChoice with aSame | aSame <;>
        rcases bChoice with bSame | bSame <;>
        simp [rootSame, aSame, bSame]

theorem small_every_election (vertices : FiniteListing V)
    (small : vertices.elements.length ≤ 2) (E : V → V → Prop) : EveryElectionReducible E := by
  apply (every_election_component_iff vertices E).mpr
  constructor
  · intro C nonSource
    obtain ⟨a, b, different, member, edge⟩ := non_source_component_has_entry E C nonSource
    refine ⟨⟨b, member⟩, ?_, ?_⟩
    · intro p q pq qMember outside
      have distinct : a ≠ b := fun same => different (same ▸ member)
      have qSame : q = b := by
        rcases small_listing_two_vertices vertices small b a q with same | same | same
        · exact False.elim (distinct same)
        · exact same
        · exact False.elim (different (same ▸ qMember))
      exact qSame
    · exact (finite_collapse_iff_hu (subtypeListing vertices _).elements
        (subtypeListing vertices _).complete (fun v => component_relation_strong E C ⟨b, member⟩ v)).mpr
        (two_vertex_hu (componentRelation E C) ⟨b, member⟩ (fun p q => by
          rcases small_listing_two_vertices vertices small b p.val q.val with same | same | same
          · exact Or.inl (Subtype.ext same)
          · exact Or.inr (Or.inl (Subtype.ext same))
          · exact Or.inr (Or.inr (Subtype.ext same))))
  · intro C h
    exact (finite_collapse_iff_hu (subtypeListing vertices _).elements
      (subtypeListing vertices _).complete (fun v => component_relation_strong E C.val h v)).mpr
      (two_vertex_hu (componentRelation E C.val) h (fun p q => by
        rcases small_listing_two_vertices vertices small h.val p.val q.val with same | same | same
        · exact Or.inl (Subtype.ext same)
        · exact Or.inr (Or.inl (Subtype.ext same))
        · exact Or.inr (Or.inr (Subtype.ext same))))

theorem small_some_every_election_iff (vertices : FiniteListing V)
    (small : vertices.elements.length ≤ 2) (E : V → V → Prop) :
    SomeElectionReducible E ↔ EveryElectionReducible E :=
  ⟨fun _ => small_every_election vertices small E, every_election_implies_some E⟩

end ReducibleFlow.Formal

