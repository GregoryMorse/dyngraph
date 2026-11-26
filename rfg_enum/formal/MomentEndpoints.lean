module
public import MomentDistribution

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem selection_size_full_iff (listing : FiniteListing V) (selected : V → Prop) :
    selectionSize listing.elements selected = listing.elements.length ↔ ∀ v, selected v := by
  classical
  constructor
  · intro full v
    by_cases inside : selected v
    · exact inside
    · have sum := subset_and_complement_size listing selected
      rw [selection_size_listing, full] at sum
      have zero : (subtypeListing listing (fun v => ¬ selected v)).elements.length = 0 := by omega
      have positive := finite_listing_positive (subtypeListing listing (fun v => ¬ selected v)) ⟨v, inside⟩
      omega
  · intro all
    unfold selectionSize
    have filterEqual : listing.elements.filter (fun v => decide (selected v)) = listing.elements :=
      List.filter_eq_self.mpr (fun v _ => by simp [all v])
    exact congrArg List.length filterEqual

theorem valid_header_number_full_iff (listing : FiniteListing V) (E : V → V → Prop) :
    ValidHeaderNumber listing E = listing.elements.length ↔ ∀ h, T1T2Collapse E h := by
  rw [valid_header_number_selection_size]
  exact selection_size_full_iff listing (T1T2Collapse E)

theorem root_subset_all_distribution (listing : FiniteListing V) :
    RootSubsetNumber listing (fun _ => True) =
      finiteCardinality ⟨headerDistributionListing listing listing.elements.length⟩ :=
  cardinality_bijection _ _
    (fun graph => ⟨graph.val, graph.property.1, graph.property.2.1,
      (valid_header_number_full_iff listing graph.val).mpr (fun h => graph.property.2.2 h True.intro)⟩)
    (fun graph => ⟨graph.val, graph.property.1, graph.property.2.1,
      fun h _ => (valid_header_number_full_iff listing graph.val).mp graph.property.2.2 h⟩)
    (fun _ => Subtype.ext rfl) (fun _ => Subtype.ext rfl)

noncomputable def EverywhereStrongNumber (m : Nat) : Nat :=
  RootSubsetNumber (finListing m) (fun _ => True)

/-- The all-root endpoint R_m=N_m=V_all, on the actual graph families. -/
theorem everywhere_strong_number_distribution (m : Nat) :
    EverywhereStrongNumber m = HeaderDistribution m m := by
  have count := root_subset_all_distribution (finListing m)
  rw [fin_listing_length] at count
  exact count

/-- Grouping by the header distribution works for every natural-number
weight, not only binomial weights. This also gives its total-mass identity. -/
theorem header_distribution_weighted (listing : FiniteListing V) (weight : Nat → Nat) :
    ((strongSimpleGraphListing listing).elements.map
      (fun graph => weight (ValidHeaderNumber listing graph.val))).sum =
      ((finListing (listing.elements.length + 1)).elements.map
        (fun j => finiteCardinality ⟨headerDistributionListing listing j.val⟩ * weight j.val)).sum := by
  have grouped := finite_weighted_grouping (strongSimpleGraphListing listing).elements
    (finListing (listing.elements.length + 1)) (headerNumberTag listing) (fun j => weight j.val)
  exact grouped.trans (congrArg List.sum (List.map_congr_left (fun j _ => by rw [header_tag_filter_count])))

noncomputable def StrongSimpleNumber (m : Nat) : Nat :=
  finiteCardinality ⟨strongSimpleGraphListing (finListing m)⟩

theorem header_distribution_total_mass (m : Nat) :
    ((finListing (m + 1)).elements.map (fun j => HeaderDistribution m j.val)).sum = StrongSimpleNumber m := by
  let listing := finListing m
  let weight : Nat → Nat := fun j => finiteCardinality ⟨headerDistributionListing listing j⟩
  have grouped := header_distribution_weighted listing (fun _ => 1)
  simp only [Nat.mul_one, sum_map_constant, Nat.mul_one] at grouped
  have count : finiteCardinality ⟨strongSimpleGraphListing listing⟩ =
      (strongSimpleGraphListing listing).elements.length := cardinality_from_listing _ _
  have resized : ((finListing (listing.elements.length + 1)).elements.map (fun j => weight j.val)).sum =
      ((finListing (m + 1)).elements.map (fun j => weight j.val)).sum :=
    congrArg (fun n => ((finListing (n + 1)).elements.map (fun j => weight j.val)).sum) (fin_listing_length m)
  exact resized.symm.trans (grouped.symm.trans count.symm)

end ReducibleFlow.Formal

