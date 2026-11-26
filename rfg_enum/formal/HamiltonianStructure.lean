module
public import OuterForestSieve

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem finite_surjective_injective (vertices : FiniteListing V) (f : V → V)
    (surjective : ∀ v, ∃ a, f a = v) {first second : V}
    (same : f first = f second) : first = second := by
  classical
  apply Classical.byContradiction
  intro different
  have cover : vertices.elements ⊆ (vertices.elements.erase first).map f := by
    intro v _
    obtain ⟨a, image⟩ := surjective v
    by_cases removed : a = first
    · have surviving : second ∈ vertices.elements.erase first :=
        (List.mem_erase_of_ne (Ne.symm different)).mpr (vertices.complete second)
      exact List.mem_map.mpr ⟨second, surviving, same.symm.trans (removed ▸ image)⟩
    · exact List.mem_map.mpr ⟨a,
        (List.mem_erase_of_ne removed).mpr (vertices.complete a), image⟩
  have size := vertices.nodup.length_le_of_subset cover
  rw [List.length_map, List.length_erase_of_mem (vertices.complete first)] at size
  have positive := finite_listing_positive vertices first
  omega

theorem finite_strong_outgoing (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    {E : V → V → Prop} (strong : Strong E) (a : V) : ∃ b, E a b := by
  obtain ⟨b, different⟩ := finite_listing_has_other vertices size a
  obtain ⟨xs, path⟩ := reach_has_path (strong a b)
  cases path with
  | nil => exact False.elim (different rfl)
  | cons edge _ _ => exact ⟨_, edge⟩

theorem full_predecessor_surjective (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    {E : V → V → Prop} (loopless : Loopless E) (strong : Strong E)
    (data : SelectedPredecessors E (fun _ => True)) : ∀ a, ∃ b, data.parent b = a := by
  intro a
  obtain ⟨b, edge⟩ := finite_strong_outgoing vertices size strong a
  exact ⟨b, (selected_incoming_forced data loopless True.intro edge).2.symm⟩

theorem full_predecessor_unique_outgoing (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    {E : V → V → Prop} (loopless : Loopless E) (strong : Strong E)
    (data : SelectedPredecessors E (fun _ => True)) {a b c : V} (first : E a b) (second : E a c) : b = c := by
  have firstParent := (selected_incoming_forced data loopless True.intro first).2
  have secondParent := (selected_incoming_forced data loopless True.intro second).2
  exact finite_surjective_injective vertices data.parent (full_predecessor_surjective vertices size loopless strong data)
    (firstParent.symm.trans secondParent)

theorem full_predecessor_cycle_covers {E : V → V → Prop} (loopless : Loopless E) (strong : Strong E)
    (data : SelectedPredecessors E (fun _ => True)) {start : V} {xs : List V}
    (cycle : SimpleCycle E start xs) : ∀ v, v ∈ xs := by
  intro v
  apply Classical.byContradiction
  intro outside
  have startMember := walk_start_mem_of_nonempty cycle.walk cycle.nonempty
  obtain ⟨a, b, aOut, bIn, edge, _⟩ := first_entry (S := fun x => x ∈ xs)
    (strong v start) outside startMember
  have incoming := selected_incoming_forced data loopless True.intro edge
  obtain ⟨p, pIn, cycleEdge⟩ := closed_walk_incoming_edge cycle.walk cycle.nonempty bIn
  have forced := selected_incoming_forced data loopless True.intro cycleEdge
  exact aOut ((incoming.2.trans forced.2.symm) ▸ pIn)

/-- Strong loopless graphs whose every vertex has one predecessor
are actual Hamiltonian cycles, not merely parent maps with a
postulated cyclicity property. -/
theorem full_predecessor_hamiltonian (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    {E : V → V → Prop} (loopless : Loopless E) (strong : Strong E)
    (data : SelectedPredecessors E (fun _ => True)) (root : V) :
    ∃ start xs, SimpleCycle E start xs ∧ xs.Perm vertices.elements := by
  obtain ⟨next, edge⟩ := finite_strong_outgoing vertices size strong root
  obtain ⟨xs, path⟩ := reach_has_path (strong next root)
  let cycle : SimpleCycle E next (xs ++ [root]) :=
    ⟨walk_append (path_to_walk path) (.cons edge .nil), by simp, path_vertices_nodup path⟩
  refine ⟨next, xs ++ [root], cycle, ?_⟩
  apply (List.perm_ext_iff_of_nodup cycle.nodup vertices.nodup).mpr
  intro v
  exact ⟨fun _ => vertices.complete v, fun _ => full_predecessor_cycle_covers loopless strong data cycle v⟩

noncomputable def fullPredecessorEdgeLabels (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    {E : V → V → Prop} (loopless : Loopless E) (strong : Strong E)
    (data : SelectedPredecessors E (fun _ => True)) : LabelIso (DirectedEdge E) V where
  forward := fun edge => edge.val.1
  backward := fun a => ⟨(a, Classical.choose (finite_strong_outgoing vertices size strong a)),
    Classical.choose_spec (finite_strong_outgoing vertices size strong a)⟩
  left_inverse := fun edge => Subtype.ext (Prod.ext rfl
    (full_predecessor_unique_outgoing vertices size loopless strong data
      (Classical.choose_spec (finite_strong_outgoing vertices size strong edge.val.1)) edge.property))
  right_inverse := fun _ => rfl

theorem full_predecessor_mass_product (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    (capacity : V → Nat) {E : V → V → Prop} (loopless : Loopless E) (strong : Strong E)
    (data : SelectedPredecessors E (fun _ => True)) :
    graphMassWeight vertices capacity E = (vertices.elements.map capacity).prod := by
  rw [graph_mass_weight_edges]
  exact weighted_product_relabel (edgeListing vertices E) vertices
    (fullPredecessorEdgeLabels vertices size loopless strong data)
    (fun edge => capacity edge.val.1) capacity (fun _ => rfl)

theorem full_predecessor_hu {E : V → V → Prop} (loopless : Loopless E) (strong : Strong E)
    (data : SelectedPredecessors E (fun _ => True)) (root : V) : HUreducible E root := by
  let forward := fun a b => E a b ∧ b ≠ root
  refine ⟨forward, fun _ _ edge => edge.1, ?_, ?_⟩
  · apply acyclic_iff_no_simple_cycles.mpr
    intro start xs cycle
    let original : SimpleCycle E start xs :=
      ⟨walk_mono (fun _ _ edge => edge.1) cycle.walk, cycle.nonempty, cycle.nodup⟩
    have rootMember := full_predecessor_cycle_covers loopless strong data original root
    obtain ⟨a, _, edge⟩ := closed_walk_incoming_edge cycle.walk cycle.nonempty rootMember
    exact edge.2 rfl
  · intro a b edge missing
    have same : b = root := Classical.byContradiction (fun different => missing ⟨edge, different⟩)
    exact Or.inl same

theorem full_predecessor_every_header (vertices : FiniteListing V)
    {E : V → V → Prop} (loopless : Loopless E) (strong : Strong E)
    (data : SelectedPredecessors E (fun _ => True)) : ∀ root, T1T2Collapse E root :=
  fun root => (finite_collapse_iff_hu vertices.elements vertices.complete (strong root)).mpr
    (full_predecessor_hu loopless strong data root)

theorem all_selected_mass_count (vertices : FiniteListing V) (size : 2 ≤ vertices.elements.length)
    (capacity : V → Nat) :
    selectedPredecessorMass vertices capacity (fun _ => True) =
      finiteCardinality ⟨selectedHeaderGraphListing vertices (fun _ => True)⟩ *
        (vertices.elements.map capacity).prod := by
  have weights : ∀ graph : SelectedHeaderGraph V (fun _ => True),
      graphMassWeight vertices capacity graph.val.val = (vertices.elements.map capacity).prod :=
    fun graph => full_predecessor_mass_product vertices size capacity graph.val.property.1
      graph.val.property.2.1 (graphPredecessors graph.val)
  unfold selectedPredecessorMass
  rw [show ((selectedHeaderGraphListing vertices (fun _ => True)).elements.map
      (fun graph => graphMassWeight vertices capacity graph.val.val)).sum =
      ((selectedHeaderGraphListing vertices (fun _ => True)).elements.map
        (fun _ => (vertices.elements.map capacity).prod)).sum
      from congrArg List.sum (List.map_congr_left (fun graph _ => weights graph)),
    sum_map_constant, cardinality_from_listing _ (selectedHeaderGraphListing vertices (fun _ => True))]

end ReducibleFlow.Formal

