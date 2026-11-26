module
public import MarkedGrammarRelabeling
public import FocusUpRootKernel

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

/-- Actual all-UP-marked flat graphs on n nonroot labels, with fixed root. -/
noncomputable def ChainMarkedFlatNumber (n : Nat) : Nat :=
  finiteCardinality (chain_marked_flat_graphs_finite (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩)

theorem chain_marked_graph_count_equal_size (source : FiniteListing V) (target : FiniteListing W)
    (same : source.elements.length = target.elements.length) (h : V) (j : W) :
    finiteCardinality (chain_marked_flat_graphs_finite source h) =
      finiteCardinality (chain_marked_flat_graphs_finite target j) :=
  chain_marked_graph_count_relabel source target (equalSizeRootedLabelIso source target same h j)
    (equal_size_rooted_labels source target same)

theorem chain_marked_graph_count_by_size (vertices : FiniteListing V) (h : V) :
    finiteCardinality (chain_marked_flat_graphs_finite vertices h) =
      ChainMarkedFlatNumber (vertices.elements.length - 1) := by
  have positive := finite_listing_positive vertices h
  exact chain_marked_graph_count_equal_size vertices (finListing (vertices.elements.length - 1 + 1))
    (by rw [fin_listing_length]; omega) h ⟨0, Nat.zero_lt_succ _⟩

noncomputable def MarkedRootedConeNumber : Nat → Nat
  | 0 => 0
  | n + 1 => finiteCardinality ⟨markedRootedConeListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩⟩

theorem marked_rooted_cone_number_split (n : Nat) :
    MarkedRootedConeNumber (n + 1) = ConeNumber (n + 1) + 2 * ChainMarkedFlatNumber n :=
  marked_rooted_cone_count_split (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩

theorem marked_rooted_cone_count_relabel {h : V} {j : W}
    (source : FiniteListing V) (target : FiniteListing W) (iso : LabelIso V W)
    (roots : iso.forward h = j) :
    finiteCardinality ⟨markedRootedConeListing source h⟩ =
      finiteCardinality ⟨markedRootedConeListing target j⟩ := by
  rw [marked_rooted_cone_count_split, marked_rooted_cone_count_split,
    rooted_cone_count_relabel source target iso roots,
    chain_marked_graph_count_relabel source target iso roots]

theorem marked_rooted_cone_count_equal_size (source : FiniteListing V) (target : FiniteListing W)
    (same : source.elements.length = target.elements.length) (h : V) (j : W) :
    finiteCardinality ⟨markedRootedConeListing source h⟩ =
      finiteCardinality ⟨markedRootedConeListing target j⟩ :=
  marked_rooted_cone_count_relabel source target (equalSizeRootedLabelIso source target same h j)
    (equal_size_rooted_labels source target same)

theorem marked_rooted_cone_count_by_size (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨markedRootedConeListing vertices h⟩ =
      MarkedRootedConeNumber vertices.elements.length := by
  have positive := finite_listing_positive vertices h
  obtain ⟨n, size⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [size]
  exact marked_rooted_cone_count_equal_size vertices (finListing (n + 1))
    (by rw [fin_listing_length]; exact size) h ⟨0, Nat.zero_lt_succ _⟩

abbrev PointedMarkedConeData (V : Type u) := Sigma (fun root : V => MarkedRootedConeData V root)

noncomputable def pointedMarkedConeListing (vertices : FiniteListing V) :
    FiniteListing (PointedMarkedConeData V) := sigmaListing vertices (markedRootedConeListing vertices)

theorem pointed_marked_cone_count_by_size (vertices : FiniteListing V) :
    finiteCardinality ⟨pointedMarkedConeListing vertices⟩ =
      vertices.elements.length * MarkedRootedConeNumber vertices.elements.length := by
  have rows := cardinality_sigma vertices (fun root => ⟨markedRootedConeListing vertices root⟩)
    ⟨pointedMarkedConeListing vertices⟩
  have same := congrArg List.sum (List.map_congr_left (l := vertices.elements)
    (fun root _ => marked_rooted_cone_count_by_size vertices root))
  exact rows.trans (same.trans (sum_map_constant vertices.elements _))

noncomputable def actualMarkedFlatSeries : IntegerSeries := fun n => (ChainMarkedFlatNumber n : Int)
noncomputable def actualMarkedConeSeries : IntegerSeries :=
  fun n => ((n * MarkedRootedConeNumber n : Nat) : Int)

/-- This equation is obtained from counted marked cones, including the
choice of their root. It is not an equation used to define M or P. -/
theorem actual_marked_cone_series_split :
    actualMarkedConeSeries = fun n => pointedConeSeries n + 2 * seriesShift actualMarkedFlatSeries n := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    unfold actualMarkedConeSeries pointedConeSeries
    rw [marked_rooted_cone_number_split, Nat.mul_add, Int.natCast_add, Int.natCast_mul,
      Int.natCast_mul, Int.natCast_mul]
    change ((n + 1 : Nat) : Int) * (ConeNumber (n + 1) : Int) +
        ((n + 1 : Nat) : Int) * (2 * (ChainMarkedFlatNumber n : Int)) =
      ((n + 1 : Nat) : Int) * (ConeNumber (n + 1) : Int) +
        2 * (((n + 1 : Nat) : Int) * (ChainMarkedFlatNumber n : Int))
    rw [← Int.mul_assoc, Int.mul_comm ((n + 1 : Nat) : Int) 2, Int.mul_assoc]

noncomputable def FocusUpRootNumber (n : Nat) : Nat :=
  finiteCardinality ⟨upRootFocusListing (sumListing unitListing (finListing n)) (Sum.inl ())⟩

theorem focus_up_root_number_cast (n : Nat) : (FocusUpRootNumber n : Int) = focusUpRootKernel n := rfl

theorem up_root_assembly_count_by_size (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨upRootFocusListing vertices h⟩ = FocusUpRootNumber (vertices.elements.length - 1) := by
  have positive := finite_listing_positive vertices h
  apply up_root_assembly_count_equal_size vertices
    (sumListing unitListing (finListing (vertices.elements.length - 1))) _ h (Sum.inl ())
  simp only [sumListing, unitListing, List.length_append, List.length_map, List.length_cons,
    List.length_nil, fin_listing_length]
  omega

end ReducibleFlow.Formal

