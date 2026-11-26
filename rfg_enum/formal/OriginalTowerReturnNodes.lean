module
public import MarkedFatReturnPathTransport

@[expose] public section

/-! Original physical tower nodes are genuine hierarchy descendants.
Return-state validity is derived from original ambient entry/strongness;
no outer-header escape condition is assumed for nested original nodes. -/
namespace ReducibleFlow.Formal
universe u

structure OriginalTowerReturnNode (state : MarkedStrongState.{u}) where
  region : state.carrier → Prop
  entry : {v // region v}
  descent : HierarchyDescent state.relation (fun _ => True) state.header region entry.val
  outsideHeader : ¬ region state.header

theorem original_tower_node_strong (state : MarkedStrongState.{u})
    (node : OriginalTowerReturnNode state) (a b : state.carrier) (first : node.region a) (second : node.region b) :
    Reach (inside state.relation node.region) a b := by
  have all : ∀ S e, HierarchyDescent state.relation (fun _ => True) state.header S e →
      ∀ a b, S a → S b → Reach (inside state.relation S) a b := by
    intro S e path
    cases path with
    | self =>
      intro a b _ _
      exact reach_mono (fun _ _ edge => ⟨trivial, trivial, edge⟩) (state.strong a b)
    | child parent member different entry certificate =>
      intro a b first second
      exact child_region_strong first second
  exact all node.region node.entry.val node.descent a b first second

noncomputable def OriginalTowerReturnNode.returnState (state : MarkedStrongState.{u})
    (node : OriginalTowerReturnNode state) : MarkedStrongState.{u} := by
  have root := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have ambient := entry_from_child (descent_hierarchy root node.descent)
  have localStrong := original_tower_node_strong state node
  have strong : Strong (returnRelation state.relation node.region node.entry) := by
    intro a b
    cases a with
    | none => exact return_flow_from_return localStrong b
    | some a => exact return_flow state.strong localStrong node.outsideHeader b
  exact {
    carrier := Option {v // node.region v}
    vertices := optionListing (subtypeListing state.vertices node.region)
    relation := returnRelation state.relation node.region node.entry
    header := some node.entry
    marks := fun v => match v with
      | none => False
      | some a => state.marks a.val ∧ a ≠ node.entry
    strong := strong
    headerValid := (return_base_reducible state.vertices.elements state.vertices.complete ambient state.strong
      localStrong node.outsideHeader state.headerValid).1 }

noncomputable def originalTowerLevelChildNode (state : MarkedStrongState.{u})
    (q : MarkedLevelVertex state) (different : q ≠ markedLevelLabel state state.header) :
    OriginalTowerReturnNode state where
  region := fun a => markedLevelLabel state a = q
  entry := ⟨markedLevelEntry state q, (marked_level_entry_spec state q).1⟩
  descent := marked_level_child_original_descent state q different
  outsideHeader := fun member => different member.symm

/-- The first ACTUAL canonical return child has this original node state
literally: graph, labels, header and every proper mark agree. -/
theorem original_tower_level_child_state_exact (state : MarkedStrongState.{u})
    (q : MarkedLevelVertex state) (different : q ≠ markedLevelLabel state state.header) :
    (originalTowerLevelChildNode state q different).returnState state =
      (markedLevelChildBlock state q different).returnState state := by
  unfold OriginalTowerReturnNode.returnState originalTowerLevelChildNode MarkedPeelBlock.returnState markedLevelChildBlock
  dsimp only
  congr 1
  funext v
  cases v <;> rfl

/-- Each actual return-child pullback constructs a valid ORIGINAL node,
with its exact region/physical entry and a derived original hierarchy. -/
theorem original_tower_nested_node_exists (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state)
    (parent : HierarchyDescent state.relation (fun _ => True) state.header block.region block.entry.val)
    (q : MarkedLevelVertex (block.returnState state))
    (different : q ≠ markedLevelLabel (block.returnState state) (block.returnState state).header)
    (fat : MarkedLevelFatChild (block.returnState state) q) :
    ∃ node : OriginalTowerReturnNode state, ∃ d : {v // block.region v},
      node.region = markedTowerReturnPhysicalChild state block q ∧
      node.entry.val = d.val ∧ markedLevelEntry (block.returnState state) q = some d := by
  obtain ⟨d, entry, region, path⟩ := tower_return_child_original_descent state block parent q different fat
  have member : markedTowerReturnPhysicalChild state block q d.val := by
    refine ⟨d, rfl, ?_⟩
    rw [← entry]
    exact (marked_level_entry_spec (block.returnState state) q).1
  let node : OriginalTowerReturnNode state := {
    region := markedTowerReturnPhysicalChild state block q
    entry := ⟨d.val, member⟩
    descent := path
    outsideHeader := by
      rintro ⟨a, same, _⟩
      exact block.outsideHeader (same ▸ a.property) }
  exact ⟨node, d, rfl, rfl, entry⟩

end ReducibleFlow.Formal

