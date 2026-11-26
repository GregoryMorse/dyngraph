module
public import SelfcoreOriginalNodeCanonicalMinimumShooterLabels

@[expose] public section

/-! Actual original-node fat children extend genuine original ancestor frames,
preserving EVERY existing prefix region and header; no top escape premise. -/
namespace ReducibleFlow.Formal
open Classical
universe u

theorem selfcore_original_node_child_region_is_exact_original_hierarchy_child
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (q : MarkedLevelVertex (node.returnState state))
    (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
    (fat : MarkedLevelFatChild (node.returnState state) q) :
  ∃ d : {v // node.region v}, markedLevelEntry (node.returnState state) q=some d ∧
    originalTowerChildRegion state node q=ChildRegion state.relation node.region node.entry.val d.val := by
  obtain ⟨d,entry,_ne,fibers⟩ := original_tower_child_physical_scc state node q different fat
  refine ⟨d,entry,?_⟩
  funext v
  apply propext
  constructor
  · rintro ⟨a,same,member⟩
    obtain ⟨z,equal,oldNe,first,second⟩ := (fibers (some a)).mp member
    have sameA := Option.some.inj equal
    subst z
    subst v
    exact ⟨a.property,(fun eq => oldNe (Subtype.ext eq)),
      (deleted_reach_induced_iff node.entry d a).mp first,
      (deleted_reach_induced_iff node.entry a d).mp second⟩
  · rintro ⟨member,oldNe,first,second⟩
    let a : {v // node.region v} := ⟨v,member⟩
    have old : DeletedSCC (inducedRelation state.relation node.region) node.entry d a :=
      ⟨(fun eq => oldNe (congrArg Subtype.val eq)),
        (deleted_reach_induced_iff node.entry d a).mpr first,
        (deleted_reach_induced_iff node.entry a d).mpr second⟩
    exact ⟨a,rfl,(fibers (some a)).mpr ⟨a,rfl,old⟩⟩

theorem selfcore_original_node_actual_child_ancestor_extension_ALL_prefix_coordinates
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (q : MarkedLevelVertex (node.returnState state))
    (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
    (fat : MarkedLevelFatChild (node.returnState state) q)
    (depth : Nat) (before : TowerPhysicalAncestorFrame state depth)
    (parentRegion : before.region depth=node.region) (parentHeader : before.header depth=node.entry.val) :
  ∃ d : {v // node.region v},∃ frame : TowerPhysicalAncestorFrame state (depth+1),
    markedLevelEntry (node.returnState state) q=some d ∧
    frame.region depth=node.region ∧ frame.header depth=node.entry.val ∧
    frame.region (depth+1)=originalTowerChildRegion state node q ∧ frame.header (depth+1)=d.val ∧
    ∀ i,i≤depth → frame.region i=before.region i ∧ frame.header i=before.header i := by
  obtain ⟨d,entry,childRegion⟩ := selfcore_original_node_child_region_is_exact_original_hierarchy_child state node q different fat
  obtain ⟨next,other,otherEntry,region,value⟩ := original_tower_child_node_exists state node q different fat
  have same : d=other := Option.some.inj (entry.symm.trans otherEntry)
  have nextEntry : next.entry.val=d.val := value.trans (congrArg Subtype.val same.symm)
  have path := next.descent
  rw [nextEntry,region] at path
  have rootHierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have cert := descent_hierarchy rootHierarchy path
  have member := hierarchy_root_in cert
  have inside : ChildRegion state.relation node.region node.entry.val d.val d.val := childRegion ▸ member
  have oldMember : before.region depth d.val := parentRegion.symm ▸ d.property
  have oldNe : d.val≠before.header depth := parentHeader.symm ▸ inside.2.1
  have oldInside : ChildRegion state.relation (before.region depth) (before.header depth) d.val d.val := by
    rw [parentRegion,parentHeader]
    exact inside
  have oldCert : EntryHierarchy state.relation
      (ChildRegion state.relation (before.region depth) (before.header depth) d.val) d.val := by
    rw [parentRegion,parentHeader,← childRegion]
    exact cert
  refine ⟨d,towerAncestorAppend state before d.val d.val oldMember oldNe oldInside oldCert,entry,?_,?_,?_,?_,?_⟩
  · simpa only [towerAncestorAppend,Nat.le_refl,ite_true] using parentRegion
  · simpa only [towerAncestorAppend,Nat.le_refl,ite_true] using parentHeader
  · simp only [towerAncestorAppend,ite_eq_right (show ¬ depth+1≤depth by omega),parentRegion,parentHeader,childRegion]
  · simp only [towerAncestorAppend,ite_eq_right (show ¬ depth+1≤depth by omega)]
  · intro i bounded
    simp only [towerAncestorAppend,ite_eq_left bounded]
    exact ⟨trivial,trivial⟩

theorem selfcore_original_node_actual_child_canonical_ancestor_frame_EXISTS
    (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (q : MarkedLevelVertex (node.returnState state))
    (different : q≠markedLevelLabel (node.returnState state) (node.returnState state).header)
    (fat : MarkedLevelFatChild (node.returnState state) q) :
  ∃ depth,∃ d : {v // node.region v},∃ frame : TowerPhysicalAncestorFrame state (depth+1),
    markedLevelEntry (node.returnState state) q=some d ∧
    frame.region depth=node.region ∧ frame.header depth=node.entry.val ∧
    frame.region (depth+1)=originalTowerChildRegion state node q ∧ frame.header (depth+1)=d.val := by
  obtain ⟨depth,before,region,header⟩ := tower_canonical_ancestor_frame_exists state node.descent
  obtain ⟨d,frame,entry,parentRegion,parentHeader,childRegion,childHeader,_prefix⟩ :=
    selfcore_original_node_actual_child_ancestor_extension_ALL_prefix_coordinates
      state node q different fat depth before region header
  exact ⟨depth,d,frame,entry,parentRegion,parentHeader,childRegion,childHeader⟩

end ReducibleFlow.Formal

