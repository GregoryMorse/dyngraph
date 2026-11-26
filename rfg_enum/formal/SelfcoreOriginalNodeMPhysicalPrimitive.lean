module
public import SelfcoreActualPathSingleChildShape

@[expose] public section

/-! Literal physical M primitives at ANY recovered original hierarchy node.
The original node provides no top-header escape premise, and none is assumed. -/
namespace ReducibleFlow.Formal
open Classical
universe u

theorem selfcore_original_node_physical_return_header_different
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state) :
  markedLevelLabel (node.returnState state) (node.returnState state).header≠
    markedLevelLabel (node.returnState state) none := by
  intro same
  have impossible := (original_tower_return_fresh_fiber state node _).mp same
  cases impossible

theorem selfcore_original_node_physical_return_sole_exit
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (q : MarkedLevelVertex (node.returnState state)) :
  markedLevelRelation (node.returnState state) (markedLevelLabel (node.returnState state) none) q ↔
    q=markedLevelLabel (node.returnState state) (node.returnState state).header := by
  let child := node.returnState state
  constructor
  · rintro ⟨_,a,b,source,target,edge⟩
    have fresh := (original_tower_return_fresh_fiber state node a).mp source
    rw [fresh] at edge
    have entry : b=child.header := by
      cases b with
      | none => exact False.elim edge
      | some b => exact congrArg some edge
    exact target.symm.trans (congrArg (markedLevelLabel child) entry)
  · intro same
    subst q
    exact ⟨Ne.symm (selfcore_original_node_physical_return_header_different state node),none,child.header,rfl,rfl,rfl⟩

theorem selfcore_original_node_physical_return_survivors_strong (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state) :
    Strong (inducedRelation (markedLevelRelation (node.returnState state))
      (fun q => q ≠ markedLevelLabel (node.returnState state) none)) := by
  let child := node.returnState state
  intro q r
  have oldRepresentative : ∀ a : {q : MarkedLevelVertex child // q ≠ markedLevelLabel child none},
      ∃ x : {v // node.region v}, markedLevelLabel child (some x) = a.val := by
    intro a
    have member := (marked_level_entry_spec child a.val).1
    cases old : markedLevelEntry child a.val with
    | none => exact False.elim (a.property (member.symm.trans (congrArg (markedLevelLabel child) old)))
    | some x => exact ⟨x, old ▸ member⟩
  obtain ⟨a, aq⟩ := oldRepresentative q
  obtain ⟨b, br⟩ := oldRepresentative r
  have path := original_tower_node_strong state node a.val b.val a.property b.property
  have projected : Reach (inside (markedLevelRelation child) (fun v => v ≠ markedLevelLabel child none))
      (markedLevelLabel child (some a)) (markedLevelLabel child (some b)) := by
    rw [← return_vertex_some node.region a, ← return_vertex_some node.region b]
    apply reach_map_skipping (fun v : state.carrier => markedLevelLabel child (returnVertex node.region v)) ?_ path
    intro x y edge
    have xIn := edge.1
    have yIn := edge.2.1
    rw [return_vertex_some node.region ⟨x, xIn⟩, return_vertex_some node.region ⟨y, yIn⟩]
    by_cases same : markedLevelLabel child (some ⟨x, xIn⟩) = markedLevelLabel child (some ⟨y, yIn⟩)
    · exact Or.inl same
    · refine Or.inr ⟨?_, ?_, same, some ⟨x, xIn⟩, some ⟨y, yIn⟩, rfl, rfl, edge.2.2⟩
      · intro eq; have impossible := (original_tower_return_fresh_fiber state node _).mp eq; cases impossible
      · intro eq; have impossible := (original_tower_return_fresh_fiber state node _).mp eq; cases impossible
  rw [aq, br] at projected
  exact (reach_induced_iff q r).mpr projected


theorem selfcore_actual_path_recovered_original_node_ALL_marked_validity
    (original : MarkedStrongState.{u}) (valid : original.AllMarksValid)
    {target : MarkedStrongState.{u}} (path : MarkedFatReturnPath original target)
    (node : OriginalTowerReturnNode original)
    (iso : GraphIso target.relation (node.returnState original).relation)
    (marks : ∀ a,target.marks a ↔ (node.returnState original).marks (iso.forward a)) :
  (node.returnState original).AllMarksValid := by
  have all := selfcore_actual_fat_return_path_ALL_original_marked_validity original valid path
  intro a marked
  have oldMark : target.marks (iso.backward a) := by
    apply (marks (iso.backward a)).mpr
    simpa only [iso.right_inverse] using marked
  have hu := iso_hu iso (collapse_hu (all (iso.backward a) oldMark))
  rw [iso.right_inverse] at hu
  exact (finite_collapse_iff_hu (node.returnState original).vertices.elements
    (node.returnState original).vertices.complete ((node.returnState original).strong a)).mpr hu

noncomputable def selfcoreOriginalNodeMPhysicalPrimitive
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (valid : (node.returnState state).AllMarksValid)
    (q : MarkedLevelVertex (node.returnState state)) (fat : MarkedLevelFatChild (node.returnState state) q) :
  FlatMarkedWholeIsGraph (MarkedLevelVertex (node.returnState state))
    (markedLevelLabel (node.returnState state) (node.returnState state).header) q
    (markedLevelLabel (node.returnState state) none) := by
  have levelValid := ((marked_level_joint_conjunction (node.returnState state)).mp valid).1 q fat.2
  refine ⟨⟨⟨markedLevelRelation (node.returnState state),marked_level_strong _,marked_level_flat _,
    marked_level_relation_loopless _⟩,levelValid⟩,?_,?_⟩
  · intro b edge
    exact (selfcore_original_node_physical_return_sole_exit state node b).mp edge
  · exact selfcore_original_node_physical_return_survivors_strong state node

theorem selfcore_original_node_return_exit_physical (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (loopless : Loopless (node.returnState state).relation)
    (q : MarkedLevelVertex (node.returnState state))
    (noFresh : markedLevelLabel (node.returnState state) none ≠ q)
    (a : {v // node.region v}) (member : markedLevelLabel (node.returnState state) (some a) = q) :
    (∃ r, (markedTowerLevelData (node.returnState state) loopless).outgoing (some a) r) ↔
      ∃ b, ¬ originalTowerChildRegion state node q b ∧ state.relation a.val b := by
  rw [marked_tower_child_exit_iff (node.returnState state) loopless q (some a) member]
  constructor
  · rintro ⟨target, outside, edge⟩
    cases target with
    | none =>
      obtain ⟨b, above, edge⟩ := edge
      refine ⟨b, ?_, edge⟩
      rintro ⟨z, same, _⟩
      exact above (same ▸ z.property)
    | some b =>
      refine ⟨b.val, ?_, edge⟩
      rintro ⟨z, same, label⟩
      have equal : b = z := Subtype.ext same
      exact outside (equal.symm ▸ label)
  · rintro ⟨b, outside, edge⟩
    by_cases parent : node.region b
    · exact ⟨some ⟨b, parent⟩, fun label => outside ⟨⟨b, parent⟩, rfl, label⟩, edge⟩
    · exact ⟨none, noFresh, b, parent, edge⟩

end ReducibleFlow.Formal

