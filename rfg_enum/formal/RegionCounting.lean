module
public import WeightedBlockNumbers

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

/-- A loopless strongly connected graph, reducible at one fixed header
by the paper's literal T1/T2 operations. This is the W-family, not the
everywhere-valid or flat specialization. -/
def StrongRootedGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ T1T2Collapse E h}

noncomputable def strongRootedGraphListing (listing : FiniteListing V) (h : V) :
    FiniteListing (StrongRootedGraph V h) := subtypeListing (relationListing listing.elements listing.complete) _

noncomputable def transportStrongRootedGraph {h : V} {j : W} (iso : LabelIso V W)
    (target : FiniteListing W) (roots : iso.forward h = j) (graph : StrongRootedGraph V h) : StrongRootedGraph W j := by
  let relation := transportedRelation iso graph.val
  let labels := transportedRelationIso iso graph.val
  have strong : Strong relation := graph_iso_strong labels graph.property.1
  have hu : HUreducible relation j := roots ▸ iso_hu labels (collapse_hu graph.property.2.2)
  exact ⟨relation, strong, fun v => graph.property.2.1 (iso.backward v),
    (finite_collapse_iff_hu target.elements target.complete (strong j)).mpr hu⟩

theorem strong_rooted_graph_count_relabel {h : V} {j : W} (source : FiniteListing V)
    (target : FiniteListing W) (iso : LabelIso V W) (roots : iso.forward h = j) :
    finiteCardinality ⟨strongRootedGraphListing source h⟩ =
      finiteCardinality ⟨strongRootedGraphListing target j⟩ :=
  cardinality_bijection _ _ (transportStrongRootedGraph iso target roots)
    (transportStrongRootedGraph iso.symm source (label_iso_backward_root iso roots))
    (fun graph => Subtype.ext (transported_relation_roundtrip iso graph.val))
    (fun graph => Subtype.ext (transported_relation_roundtrip iso.symm graph.val))

theorem strong_rooted_graph_count_equal_size {h : V} {j : W} (source : FiniteListing V)
    (target : FiniteListing W) (same : source.elements.length = target.elements.length) :
    finiteCardinality ⟨strongRootedGraphListing source h⟩ =
      finiteCardinality ⟨strongRootedGraphListing target j⟩ :=
  strong_rooted_graph_count_relabel source target (equalSizeRootedLabelIso source target same h j)
    (equal_size_rooted_labels source target same)

noncomputable def StrongRootNumber : Nat → Nat
  | 0 => 0
  | n + 1 => finiteCardinality ⟨strongRootedGraphListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩⟩

theorem strong_rooted_graph_count_by_size (listing : FiniteListing V) (h : V) :
    finiteCardinality ⟨strongRootedGraphListing listing h⟩ = StrongRootNumber listing.elements.length := by
  have positive := finite_listing_positive listing h
  obtain ⟨n, size⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [size]
  exact strong_rooted_graph_count_equal_size listing (finListing (n + 1)) (by rw [fin_listing_length]; exact size)

def PointedRegion (V : Type u) := Sigma (fun h : V => StrongRootedGraph V h)

noncomputable def pointedRegionListing (listing : FiniteListing V) : FiniteListing (PointedRegion V) :=
  sigmaListing listing (strongRootedGraphListing listing)

/-- The manuscript's c(m)=m*W(m), derived from the actual region family. -/
theorem pointed_region_count (listing : FiniteListing V) :
    finiteCardinality ⟨pointedRegionListing listing⟩ = listing.elements.length * StrongRootNumber listing.elements.length := by
  have count := cardinality_sigma listing (fun h => ⟨strongRootedGraphListing listing h⟩) ⟨pointedRegionListing listing⟩
  exact count.trans ((congrArg List.sum (List.map_congr_left (fun h _ =>
    strong_rooted_graph_count_by_size listing h))).trans (sum_map_constant _ _))

def singletonStrongRootedGraph (h : V) (singleton : ∀ v, v = h) : StrongRootedGraph V h :=
  ⟨fun _ _ => False, (fun a b => by rw [singleton a, singleton b]; exact Reach.refl),
    (fun _ impossible => impossible), .terminal singleton (fun _ _ impossible => impossible)⟩

theorem strong_rooted_graph_singleton_unique {h : V} (singleton : ∀ v, v = h)
    (graph : StrongRootedGraph V h) : graph = singletonStrongRootedGraph h singleton := by
  apply Subtype.ext
  funext a b
  apply propext
  refine ⟨?_, False.elim⟩
  intro edge
  have same : b = a := (singleton b).trans (singleton a).symm
  exact graph.property.2.1 a (same ▸ edge)

theorem strong_root_number_one : StrongRootNumber 1 = 1 := by
  let h : Fin 1 := ⟨0, by omega⟩
  have singleton : ∀ v : Fin 1, v = h := fun v => Fin.ext (by omega)
  change finiteCardinality ⟨strongRootedGraphListing (finListing 1) h⟩ = 1
  rw [cardinality_bijection _ ⟨unitListing⟩ (fun _ => ())
    (fun _ => singletonStrongRootedGraph h singleton)
    (fun graph => (strong_rooted_graph_singleton_unique singleton graph).symm)
    (fun value => by cases value; rfl)]
  exact cardinality_from_listing ⟨unitListing⟩ unitListing

end ReducibleFlow.Formal

