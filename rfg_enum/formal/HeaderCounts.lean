module
public import SinkHop
public import RegionCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def ValidHeader (E : V → V → Prop) := {h : V // T1T2Collapse E h}

noncomputable def validHeaderListing (listing : FiniteListing V) (E : V → V → Prop) :
    FiniteListing (ValidHeader E) := subtypeListing listing _

/-- The number of actual valid roots, with no supplied choice of root
and no independent header-oracle assumption. -/
noncomputable def ValidHeaderNumber (listing : FiniteListing V) (E : V → V → Prop) : Nat :=
  finiteCardinality ⟨validHeaderListing listing E⟩

theorem finite_listing_has_other (listing : FiniteListing V)
    (size : 2 ≤ listing.elements.length) (h : V) : ∃ v, v ≠ h := by
  classical
  apply Classical.byContradiction
  intro absent
  have singleton : ∀ v, v = h := by
    intro v
    by_cases same : v = h
    · exact same
    · exact False.elim (absent ⟨v, same⟩)
  have bound : listing.elements.length ≤ [h].length :=
    listing.nodup.length_le_of_subset (fun v _ => by simp [singleton v])
  simp only [List.length_singleton] at bound
  omega

theorem valid_header_number_not_one {E : V → V → Prop}
    (listing : FiniteListing V) (size : 2 ≤ listing.elements.length)
    (strong : Strong E) : ValidHeaderNumber listing E ≠ 1 := by
  intro exactlyOne
  have lengthOne : (validHeaderListing listing E).elements.length = 1 :=
    (cardinality_from_listing _ (validHeaderListing listing E)).symm.trans exactlyOne
  obtain ⟨h, singleton⟩ := List.length_eq_one_iff.mp lengthOne
  obtain ⟨b, different, valid⟩ := second_valid_header listing.elements listing.complete
    strong h.property (finite_listing_has_other listing size h.val)
  have member := (validHeaderListing listing E).complete ⟨b, valid⟩
  rw [singleton] at member
  have equal : (⟨b, valid⟩ : ValidHeader E) = h := List.mem_singleton.mp member
  exact different (congrArg Subtype.val equal)

def HeaderDistributionFamily (V : Type u) (listing : FiniteListing V) (j : Nat) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ ValidHeaderNumber listing E = j}

noncomputable def headerDistributionListing (listing : FiniteListing V) (j : Nat) :
    FiniteListing (HeaderDistributionFamily V listing j) :=
  subtypeListing (relationListing listing.elements listing.complete) _

/-- The labeled, loopless strong valid-header distribution N_j(m). -/
noncomputable def HeaderDistribution (m j : Nat) : Nat :=
  finiteCardinality ⟨headerDistributionListing (finListing m) j⟩

/-- The finite counting conclusion of the sink-hop theorem. The
restriction m≥2 is retained: the singleton is not an exception hidden
inside an implicit nontriviality convention. -/
theorem header_distribution_one_zero (m : Nat) (nontrivial : 2 ≤ m) :
    HeaderDistribution m 1 = 0 := by
  apply cardinality_empty
  intro graph
  exact valid_header_number_not_one (finListing m)
    (by simpa only [fin_listing_length] using nontrivial)
    graph.property.1 graph.property.2.2

end ReducibleFlow.Formal

