module
public import MomentCounts

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def HeaderStratum (listing : FiniteListing V) (j : Nat) :=
  {graph : StrongSimpleGraph V // ValidHeaderNumber listing graph.val = j}

noncomputable def headerStratumListing (listing : FiniteListing V) (j : Nat) :
    FiniteListing (HeaderStratum listing j) := subtypeListing (strongSimpleGraphListing listing) _

def stratumToDistribution (listing : FiniteListing V) (j : Nat) (graph : HeaderStratum listing j) :
    HeaderDistributionFamily V listing j :=
  ⟨graph.val.val, graph.val.property.1, graph.val.property.2, graph.property⟩

def distributionToStratum (listing : FiniteListing V) (j : Nat)
    (graph : HeaderDistributionFamily V listing j) : HeaderStratum listing j :=
  ⟨⟨graph.val, graph.property.1, graph.property.2.1⟩, graph.property.2.2⟩

theorem header_stratum_count (listing : FiniteListing V) (j : Nat) :
    finiteCardinality ⟨headerStratumListing listing j⟩ =
      finiteCardinality ⟨headerDistributionListing listing j⟩ :=
  cardinality_bijection _ _ (stratumToDistribution listing j) (distributionToStratum listing j)
    (fun _ => Subtype.ext (Subtype.ext rfl)) (fun _ => Subtype.ext rfl)

noncomputable def headerNumberTag (listing : FiniteListing V) (graph : StrongSimpleGraph V) :
    Fin (listing.elements.length + 1) :=
  ⟨ValidHeaderNumber listing graph.val, Nat.lt_succ_of_le (valid_header_number_bound listing graph.val)⟩

theorem header_number_tag_eq (listing : FiniteListing V) (graph : StrongSimpleGraph V)
    (j : Fin (listing.elements.length + 1)) :
    headerNumberTag listing graph = j ↔ ValidHeaderNumber listing graph.val = j.val :=
  ⟨fun equal => congrArg Fin.val equal, fun equal => Fin.ext equal⟩

theorem header_tag_filter_count (listing : FiniteListing V) (j : Fin (listing.elements.length + 1)) :
    ((strongSimpleGraphListing listing).elements.filter
      (fun graph => decide (headerNumberTag listing graph = j))).length =
        finiteCardinality ⟨headerDistributionListing listing j.val⟩ := by
  classical
  have filterEqual : (strongSimpleGraphListing listing).elements.filter
      (fun graph => decide (headerNumberTag listing graph = j)) =
      (strongSimpleGraphListing listing).elements.filter
      (fun graph => decide (ValidHeaderNumber listing graph.val = j.val)) := by
    apply List.filter_congr
    intro graph _
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, header_number_tag_eq])
  have count := cardinality_from_listing ⟨headerStratumListing listing j.val⟩
    (headerStratumListing listing j.val)
  change finiteCardinality _ =
    (subtypeListing (strongSimpleGraphListing listing) (fun graph => ValidHeaderNumber listing graph.val = j.val)).elements.length at count
  rw [subtypeListing_length] at count
  exact (congrArg List.length filterEqual).trans (count.symm.trans (header_stratum_count listing j.val))

theorem moment_distribution_grouping (listing : FiniteListing V) (s : Nat) :
    ((strongSimpleGraphListing listing).elements.map
      (fun graph => Binomial (ValidHeaderNumber listing graph.val) s)).sum =
      ((finListing (listing.elements.length + 1)).elements.map
        (fun j => Binomial j.val s * finiteCardinality ⟨headerDistributionListing listing j.val⟩)).sum := by
  have grouped := finite_weighted_grouping (strongSimpleGraphListing listing).elements
    (finListing (listing.elements.length + 1)) (headerNumberTag listing) (fun j => Binomial j.val s)
  exact grouped.trans (congrArg List.sum (List.map_congr_left (fun j _ => by
    rw [header_tag_filter_count, Nat.mul_comm])))

/-- The displayed binomial-moment identity on a specified s-subset of
roots, with the graph and root-subset cardinalities independently defined.
The first factor counts all such subsets; invariance of the second
factor is proved by the subset-preserving label permutation. -/
theorem fixed_subset_binomial_moment (m : Nat) (fixed : Fin m → Prop) :
    Binomial m (selectionSize (finListing m).elements fixed) * RootSubsetNumber (finListing m) fixed =
      ((finListing (m + 1)).elements.map (fun j =>
        Binomial j.val (selectionSize (finListing m).elements fixed) * HeaderDistribution m j.val)).sum := by
  let listing := finListing m
  let s := selectionSize listing.elements fixed
  let weight : Nat → Nat := fun j => Binomial j s * finiteCardinality ⟨headerDistributionListing listing j⟩
  have size : listing.elements.length = m := fin_listing_length m
  have count := (fixed_subset_moment_mass listing fixed).trans
    (moment_distribution_grouping listing s)
  have leftSize : Binomial listing.elements.length s * RootSubsetNumber listing fixed =
      Binomial m s * RootSubsetNumber listing fixed :=
    congrArg (fun n => Binomial n s * RootSubsetNumber listing fixed) size
  have rightSize : ((finListing (listing.elements.length + 1)).elements.map
      (fun j => weight j.val)).sum = ((finListing (m + 1)).elements.map (fun j => weight j.val)).sum :=
    congrArg (fun n => ((finListing (n + 1)).elements.map (fun j => weight j.val)).sum) size
  exact leftSize.symm.trans (count.trans rightSize)

end ReducibleFlow.Formal

