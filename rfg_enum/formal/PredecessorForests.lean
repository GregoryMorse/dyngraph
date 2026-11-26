module
public import UnpointedContraction
public import RootedTree
public import FlatStrongStructure

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Chosen unique predecessors for a selected set. Vertices outside the
set are the forest roots, not protected headers assumed to be valid. -/
structure SelectedPredecessors (E : V → V → Prop) (selected : V → Prop) where
  parent : V → V
  fixed : ∀ v, ¬ selected v → parent v = v
  predecessor : ∀ v, selected v → UniquePredecessor E (parent v) v

def ForcedParentArc {E : V → V → Prop} {selected : V → Prop}
    (data : SelectedPredecessors E selected) (a b : V) : Prop :=
  selected b ∧ a = data.parent b

theorem forced_parent_edge {E : V → V → Prop} {selected : V → Prop}
    (data : SelectedPredecessors E selected) {a b : V} (arc : ForcedParentArc data a b) : E a b :=
  arc.2.symm ▸ (data.predecessor b arc.1).1

theorem selected_incoming_forced {E : V → V → Prop} {selected : V → Prop}
    (data : SelectedPredecessors E selected) (loopless : Loopless E)
    {a b : V} (target : selected b) (edge : E a b) : ForcedParentArc data a b := by
  rcases (data.predecessor b target).2.2 a edge with parent | same
  · exact ⟨target, parent⟩
  · exact False.elim (loopless b (same ▸ edge))

/-- A directed cycle of selected parent arcs would be an entry-closed
proper subset of a strong graph. The acyclicity conclusion is derived,
not included in the predecessor-data hypotheses. -/
theorem selected_predecessor_acyclic {E : V → V → Prop} {selected : V → Prop}
    (data : SelectedPredecessors E selected) (loopless : Loopless E) (strong : Strong E)
    (proper : ∃ root, ¬ selected root) : Acyclic (ForcedParentArc data) := by
  classical
  apply acyclic_iff_no_simple_cycles.mpr
  intro start xs cycle
  obtain ⟨outside, root⟩ := proper
  have allSelected : ∀ v, v ∈ xs → selected v := by
    intro v member
    obtain ⟨p, _, edge⟩ := closed_walk_incoming_edge cycle.walk cycle.nonempty member
    exact edge.1
  have outsideCycle : outside ∉ xs := fun member => root (allSelected outside member)
  have startMember := walk_start_mem_of_nonempty cycle.walk cycle.nonempty
  obtain ⟨a, b, aOut, bIn, edge, _⟩ := first_entry (S := fun v => v ∈ xs)
    (strong outside start) outsideCycle startMember
  have incoming := selected_incoming_forced data loopless (allSelected b bIn) edge
  obtain ⟨p, pIn, forced⟩ := closed_walk_incoming_edge cycle.walk cycle.nonempty bIn
  exact aOut ((incoming.2.trans forced.2.symm) ▸ pIn)

/-- Independent rooted-forest data after the graph-specific extraction.
Only its parent map and acyclicity remain; source capacities and optional
arcs are separate payloads for the weighted recurrence. -/
structure ParentForest (V : Type u) (selected : V → Prop) where
  parent : V → V
  fixed : ∀ v, ¬ selected v → parent v = v
  acyclic : Acyclic (fun a b => selected b ∧ a = parent b)

def ParentForestArc {selected : V → Prop} (forest : ParentForest V selected) (a b : V) : Prop :=
  selected b ∧ a = forest.parent b

def selectedPredecessorForest {E : V → V → Prop} {selected : V → Prop}
    (data : SelectedPredecessors E selected) (loopless : Loopless E) (strong : Strong E)
    (proper : ∃ root, ¬ selected root) : ParentForest V selected :=
  ⟨data.parent, data.fixed, selected_predecessor_acyclic data loopless strong proper⟩

structure ForestOwners {selected : V → Prop} (forest : ParentForest V selected) where
  owner : V → V
  root : ∀ v, ¬ selected (owner v)
  fixed : ∀ v, ¬ selected v → owner v = v
  parent : ∀ v, selected v → owner v = owner (forest.parent v)

noncomputable def forestOwnerStep {selected : V → Prop} (forest : ParentForest V selected)
    (v : V) (previous : ∀ p, ParentForestArc forest p v → V) : V := by
  classical
  exact if chosen : selected v then previous (forest.parent v) ⟨chosen, rfl⟩ else v

/-- The owner of a vertex is constructed by finite well-founded parent
descent. It is not an independently chosen partition or tree root. -/
noncomputable def resolveForestOwners {selected : V → Prop} (forest : ParentForest V selected)
    (vertices : FiniteListing V) : ForestOwners forest := by
  classical
  let wf := finite_acyclic_wellFounded vertices.elements vertices.complete forest.acyclic
  let owner := wf.fix (forestOwnerStep forest)
  have equation : ∀ v, owner v = forestOwnerStep forest v (fun p _ => owner p) :=
    fun v => wf.fix_eq (forestOwnerStep forest) v
  have parent : ∀ v, selected v → owner v = owner (forest.parent v) := by
    intro v chosen
    rw [equation v]
    simp only [forestOwnerStep, dif_pos chosen]
  have fixed : ∀ v, ¬ selected v → owner v = v := by
    intro v unselected
    rw [equation v]
    simp [forestOwnerStep, unselected]
  refine ⟨owner, ?_, fixed, parent⟩
  intro v
  apply wf.induction v
  intro x ih
  by_cases chosen : selected x
  · rw [parent x chosen]
    exact ih (forest.parent x) ⟨chosen, rfl⟩
  · rw [fixed x chosen]
    exact chosen

theorem forest_owner_path {selected : V → Prop} (forest : ParentForest V selected)
    (vertices : FiniteListing V) (owners : ForestOwners forest) (v : V) :
    Reach (ParentForestArc forest) (owners.owner v) v := by
  apply (finite_acyclic_wellFounded vertices.elements vertices.complete forest.acyclic).induction v
  intro x ih
  by_cases chosen : selected x
  · rw [owners.parent x chosen]
    exact .tail (ih (forest.parent x) ⟨chosen, rfl⟩) ⟨chosen, rfl⟩
  · rw [owners.fixed x chosen]
    exact Reach.refl

theorem forest_owner_path_constant {selected : V → Prop} (forest : ParentForest V selected)
    (owners : ForestOwners forest) {a b : V} (path : Reach (ParentForestArc forest) a b) :
    owners.owner a = owners.owner b := by
  induction path with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (edge.2 ▸ (owners.parent _ edge.1).symm)

theorem forest_owner_root_unique {selected : V → Prop} (forest : ParentForest V selected)
    (owners : ForestOwners forest) {r v : V} (root : ¬ selected r)
    (path : Reach (ParentForestArc forest) r v) : r = owners.owner v :=
  (owners.fixed r root).symm.trans (forest_owner_path_constant forest owners path)

def forestPartition {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) : Setoid V where
  r := fun a b => owners.owner a = owners.owner b
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

theorem forest_parent_same_cell {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) {v : V} (chosen : selected v) :
    (forestPartition owners).r (forest.parent v) v := (owners.parent v chosen).symm

theorem forest_vertices_selected_iff {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (v : V) : selected v ↔ v ≠ owners.owner v := by
  constructor
  · intro chosen same
    exact owners.root v (same ▸ chosen)
  · intro different
    exact Classical.byContradiction (fun root => different (owners.fixed v root).symm)

end ReducibleFlow.Formal

