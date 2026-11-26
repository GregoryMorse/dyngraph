module
public import WeightedInverseForests

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev ForestBlock {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (r : ForestRoot forest) := {v : V // owners.owner v = r.val}

def forestBlockRoot {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (r : ForestRoot forest) : ForestBlock owners r :=
  ⟨r.val, owners.fixed r.val r.property⟩

theorem forest_block_parent_member {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (r : ForestRoot forest) (v : ForestBlock owners r) :
    owners.owner (forest.parent v.val) = r.val := by
  classical
  by_cases chosen : selected v.val
  · exact (owners.parent v.val chosen).symm.trans v.property
  · rw [forest.fixed v.val chosen]
    exact v.property

def forestBlockParent {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (r : ForestRoot forest) (v : ForestBlock owners r) : ForestBlock owners r :=
  ⟨forest.parent v.val, forest_block_parent_member owners r v⟩

theorem forest_block_selected_iff {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (r : ForestRoot forest) (v : ForestBlock owners r) :
    selected v.val ↔ v ≠ forestBlockRoot owners r := by
  constructor
  · intro chosen same
    have equal := congrArg Subtype.val same
    exact r.property (equal ▸ chosen)
  · intro different
    apply Classical.byContradiction
    intro root
    have equal : v.val = r.val := (owners.fixed v.val root).symm.trans v.property
    exact different (Subtype.ext equal)

def ForestBlockArc {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (r : ForestRoot forest) (a b : ForestBlock owners r) : Prop :=
  b ≠ forestBlockRoot owners r ∧ a = forestBlockParent owners r b

theorem forest_block_arc_iff {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (r : ForestRoot forest) (a b : ForestBlock owners r) :
    ForestBlockArc owners r a b ↔ ParentForestArc forest a.val b.val :=
  ⟨fun arc => ⟨(forest_block_selected_iff owners r b).mpr arc.1, congrArg Subtype.val arc.2⟩,
    fun arc => ⟨(forest_block_selected_iff owners r b).mp arc.1, Subtype.ext arc.2⟩⟩

theorem forest_block_path_inside {selected : V → Prop} (forest : ParentForest V selected)
    (owners : ForestOwners forest) (r : ForestRoot forest) {v : V}
    (path : Reach (ParentForestArc forest) r.val v) :
    Reach (inside (ParentForestArc forest) (fun x => owners.owner x = r.val)) r.val v := by
  induction path with
  | refl => exact Reach.refl
  | @tail a b before edge ih =>
      have aMember : owners.owner a = r.val :=
        (forest_owner_path_constant forest owners before).symm.trans (owners.fixed r.val r.property)
      have bMember : owners.owner b = r.val :=
        (owners.parent b edge.1).trans (edge.2.symm ▸ aMember)
      exact .tail ih ⟨aMember, bMember, edge⟩

/-- Every cell is an actual rooted parent tree on its own vertex subtype.
The nonroot set is exactly the selected vertices of that cell. -/
noncomputable def forestBlockTree {selected : V → Prop} (forest : ParentForest V selected)
    (vertices : FiniteListing V) (owners : ForestOwners forest) (r : ForestRoot forest) :
    RootedParentTree (ForestBlock owners r) (forestBlockRoot owners r) where
  parent := forestBlockParent owners r
  root := Subtype.ext (forest.fixed r.val r.property)
  acyclic := by
    intro a b edge back
    exact forest.acyclic a.val b.val ((forest_block_arc_iff owners r a b).mp edge)
      (reach_map Subtype.val (fun x y arc => (forest_block_arc_iff owners r x y).mp arc) back)
  flow := by
    intro v
    have path := forest_owner_path forest vertices owners v.val
    rw [v.property] at path
    have inside := forest_block_path_inside forest owners r path
    have lifted := reach_subtype_lift (S := fun x => owners.owner x = r.val)
      (owners.fixed r.val r.property) v.property inside
    exact reach_mono (fun a b arc => (forest_block_arc_iff owners r a b).mpr arc) lifted

theorem forest_block_tree_arc_exact {selected : V → Prop} (forest : ParentForest V selected)
    (vertices : FiniteListing V) (owners : ForestOwners forest) (r : ForestRoot forest) :
    TreeArc (forestBlockTree forest vertices owners r) =
      inducedRelation (ParentForestArc forest) (fun v => owners.owner v = r.val) := by
  funext a b
  exact propext (forest_block_arc_iff owners r a b)

def vertexForestRoot {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (v : V) : ForestRoot forest := ⟨owners.owner v, owners.root v⟩

theorem forest_block_unique {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) {v : V} (r s : ForestRoot forest)
    (first : owners.owner v = r.val) (second : owners.owner v = s.val) : r = s :=
  Subtype.ext (first.symm.trans second)

theorem forest_root_in_own_block {selected : V → Prop} {forest : ParentForest V selected}
    (owners : ForestOwners forest) (r : ForestRoot forest) : owners.owner r.val = r.val :=
  owners.fixed r.val r.property

end ReducibleFlow.Formal

