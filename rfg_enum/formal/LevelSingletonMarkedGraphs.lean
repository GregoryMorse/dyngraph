module
public import LevelNumericInputNativeTotals

@[expose] public section

/-! Exact ORIGINAL singleton marked-flat graph families and selected
counts. The single graph and every original specification clause are proved. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def levelSingletonMarkedGraph (h : V) (seeds : V → Prop)
    (single : ∀ vertex, vertex = h) (absent : ∀ vertex, ¬ seeds vertex) :
    LevelMarkedFlatGraph V h seeds none :=
  ⟨fun _ _ => False, {
    seedNonroot := fun vertex hit => False.elim (absent vertex hit)
    properReturn := fun _ impossible => by cases impossible
    strong := fun a b => (single a).symm ▸ (single b).symm ▸ Reach.refl
    flat := fun _ _ edge _ => edge.2.2
    loopless := fun _ impossible => impossible
    marked := fun vertex hit => False.elim (absent vertex hit)
    physical := fun _ impossible => by cases impossible }⟩

theorem level_singleton_marked_graph_unique (h : V) (seeds : V → Prop)
    (single : ∀ vertex, vertex = h) (absent : ∀ vertex, ¬ seeds vertex)
    (graph : LevelMarkedFlatGraph V h seeds none) :
    graph = levelSingletonMarkedGraph h seeds single absent := by
  apply Subtype.ext
  funext a b
  apply propext
  constructor
  · intro edge
    have same : a = b := (single a).trans (single b).symm
    exact graph.property.loopless b (same ▸ edge)
  · exact False.elim

def levelSingletonMarkedGraphListing (h : V) (seeds : V → Prop)
    (single : ∀ vertex, vertex = h) (absent : ∀ vertex, ¬ seeds vertex) :
    FiniteListing (LevelMarkedFlatGraph V h seeds none) where
  elements := [levelSingletonMarkedGraph h seeds single absent]
  nodup := by simp
  complete := fun graph => List.mem_singleton.mpr (level_singleton_marked_graph_unique h seeds single absent graph)

theorem level_singleton_marked_selected_count (listing : FiniteListing V) (h : V) (seeds : V → Prop)
    (single : ∀ vertex, vertex = h) (absent : ∀ vertex, ¬ seeds vertex)
    (selected : LevelMarkedFlatGraph V h seeds none → Prop) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h seeds none) selected⟩ =
      if selected (levelSingletonMarkedGraph h seeds single absent) then 1 else 0 := by
  classical
  rw [cardinality_from_listing _ (subtypeListing (levelSingletonMarkedGraphListing h seeds single absent) selected),
    subtypeListing_length]
  simp only [levelSingletonMarkedGraphListing, List.filter_cons, List.filter_nil]
  by_cases hit : selected (levelSingletonMarkedGraph h seeds single absent) <;> simp [hit]

theorem level_numeric_singleton_vertex (vertex : LevelNumericInputVertex 0 0 0 false) :
    vertex = levelNumericInputEntry 0 0 0 false := by
  let listing := levelNumericInputListing 0 0 0 false
  let h := levelNumericInputEntry 0 0 0 false
  have size : listing.elements.length = 1 := by
    have bound := level_numeric_input_parent_size 0 0 0 false (by decide)
    have positive := finite_listing_positive listing h
    change listing.elements.length - 1 = 0 at bound
    omega
  obtain ⟨point, listed⟩ := List.length_eq_one_iff.mp size
  have rootMember := listing.complete h
  have vertexMember := listing.complete vertex
  rw [listed] at rootMember vertexMember
  exact (List.mem_singleton.mp vertexMember).trans (List.mem_singleton.mp rootMember).symm

theorem level_numeric_singleton_seed_absent (vertex : LevelNumericInputVertex 0 0 0 false) :
    ¬ (LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex) := by
  intro hit
  have colors := levelNumericInputColorSpec 0 0 0 false
  rcases hit with marked | child
  · exact colors.markNonroot vertex marked (level_numeric_singleton_vertex vertex)
  · exact colors.childNonroot vertex child (level_numeric_singleton_vertex vertex)

end ReducibleFlow.Formal

