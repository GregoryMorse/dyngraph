module
public import SelfcoreOriginalTerminalSeeds

@[expose] public section

/-! Every proper prefix of the canonical least-fat frame is an actual
original node. Adjacent selected cells are genuine marked-fat cells. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def selfcoreOriginalAncestorNode (state : MarkedStrongState.{0})
    {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth) (i : Nat)
    (positive : 0<i) (bounded : i≤depth) : OriginalTowerReturnNode state := by
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have path := tower_ancestor_frame_node state frame i bounded
  refine ⟨frame.region i,⟨frame.header i,descent_header_in hierarchy path⟩,path,?_⟩
  intro member
  have first := tower_ancestor_frame_nested state frame 1 i (by omega) bounded state.header member
  rw [frame.nextRegion 0 (by omega)] at first
  exact first.2.1 (frame.initialHeader.symm)

public theorem physicalChildRegion (state : MarkedStrongState.{0})
    (node : OriginalTowerReturnNode state) (m : {a : state.carrier // node.region a})
    (different : m≠node.entry) :
    originalTowerChildRegion state node (markedLevelLabel (node.returnState state) (some m))=
      ChildRegion state.relation node.region node.entry.val m.val := by
  let parent := node.returnState state
  have nonroot : (some m : parent.carrier)≠parent.header := fun same => different (Option.some.inj same)
  have fiber := marked_level_child_fiber parent (some m) nonroot
  funext v
  apply propext
  constructor
  · rintro ⟨a,value,member⟩
    have augmented := (Iff.of_eq (congrFun fiber (some a))).mp member
    have physical := (return_deleted_header_old_scc node.entry m (some a)).mp augmented
    obtain ⟨b,same,notEntry,forward,backward⟩ := physical
    have ab : a=b := Option.some.inj same
    subst b
    subst v
    exact ⟨a.property,fun same => notEntry (Subtype.ext same),
      (deleted_reach_induced_iff node.entry m a).mp forward,
      (deleted_reach_induced_iff node.entry a m).mp backward⟩
  · rintro ⟨member,notEntry,forward,backward⟩
    let a : {v : state.carrier // node.region v} := ⟨v,member⟩
    have physical : DeletedSCC (inducedRelation state.relation node.region) node.entry m a :=
      ⟨fun same => notEntry (congrArg Subtype.val same),
        (deleted_reach_induced_iff node.entry m a).mpr forward,
        (deleted_reach_induced_iff node.entry a m).mpr backward⟩
    refine ⟨a,rfl,?_⟩
    exact (Iff.of_eq (congrFun fiber (some a))).mpr
      ((return_deleted_header_old_scc node.entry m (some a)).mpr ⟨a,rfl,physical⟩)

section
variable (state : MarkedStrongState.{0}) (shape : CoreSelfcoreShape state)
    (m : state.carrier) (marked : state.marks m)
    (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
    (terminal : OriginalTowerReturnNode state)
    (least : OriginalLeastFatMarkNode state m terminal.region terminal.entry.val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame state depth)
    (finalRegion : frame.region depth=terminal.region)
    (i : Nat) (positive : 0<i) (before : i<depth)

include least finalRegion before in
public theorem markNext : frame.region (i+1) m :=
  tower_ancestor_frame_nested state frame (i+1) depth (by omega) (by omega) m
    (finalRegion.symm ▸ least.2.1)

include least finalRegion before in
public theorem markParent : frame.region i m :=
  tower_ancestor_frame_nested state frame i depth (by omega) (by omega) m
    (finalRegion.symm ▸ least.2.1)

include least finalRegion before in
public theorem markNotHeader : m≠frame.header i := by
  have inside := markNext state m terminal least frame finalRegion i before
  rw [frame.nextRegion i before] at inside
  exact inside.2.1

noncomputable def selfcoreOriginalAncestorSelectedChild :
    MarkedLevelVertex ((selfcoreOriginalAncestorNode state frame i positive (by omega)).returnState state) :=
  markedLevelLabel ((selfcoreOriginalAncestorNode state frame i positive (by omega)).returnState state)
    (some ⟨m,markParent state m terminal least frame finalRegion i before⟩)

theorem selfcore_original_ancestor_selected_child_proper :
    selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i positive before≠
      markedLevelLabel ((selfcoreOriginalAncestorNode state frame i positive (by omega)).returnState state)
        ((selfcoreOriginalAncestorNode state frame i positive (by omega)).returnState state).header := by
  intro same
  have physical := (marked_level_root_fiber _ _).mp same
  exact markNotHeader state m terminal least frame finalRegion i before
    (congrArg Subtype.val (Option.some.inj physical))

theorem selfcore_original_ancestor_selected_child_ENTIRE_next_region :
    originalTowerChildRegion state (selfcoreOriginalAncestorNode state frame i positive (by omega))
      (selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i positive before)=frame.region (i+1) := by
  let node := selfcoreOriginalAncestorNode state frame i positive (by omega)
  let mark : {a : state.carrier // node.region a} := ⟨m,markParent state m terminal least frame finalRegion i before⟩
  have different : mark≠node.entry := fun same =>
    markNotHeader state m terminal least frame finalRegion i before (congrArg Subtype.val same)
  have physical := physicalChildRegion state node mark different
  have shared : ChildRegion state.relation (frame.region i) (frame.header i) (frame.representative i) m := by
    have member := markNext state m terminal least frame finalRegion i before
    rw [frame.nextRegion i before] at member
    exact member
  have self : ChildRegion state.relation (frame.region i) (frame.header i) m m :=
    ⟨markParent state m terminal least frame finalRegion i before,
      markNotHeader state m terminal least frame finalRegion i before,sameSCC_refl _ _⟩
  exact physical.trans ((overlapping_children_eq self shared).trans (frame.nextRegion i before).symm)

include marked in
theorem selfcore_original_ancestor_selected_child_actual_fat :
    MarkedLevelFatChild ((selfcoreOriginalAncestorNode state frame i positive (by omega)).returnState state)
      (selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i positive before) := by
  let node := selfcoreOriginalAncestorNode state frame i positive (by omega)
  let parent := node.returnState state
  let q := selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i positive before
  let mark : {a : state.carrier // node.region a} := ⟨m,markParent state m terminal least frame finalRegion i before⟩
  have region := selfcore_original_ancestor_selected_child_ENTIRE_next_region state m terminal least frame finalRegion i positive before
  obtain ⟨a,inside,different⟩ := least.2.2.1
  have nextIn : frame.region (i+1) a := tower_ancestor_frame_nested state frame (i+1) depth (by omega) (by omega) a (finalRegion.symm ▸ inside)
  have physical : originalTowerChildRegion state node q a := region.symm ▸ nextIn
  obtain ⟨other,coordinate,otherLabel⟩ := physical
  have oldDifferent : (some other : parent.carrier)≠some mark := by
    intro same
    have value := congrArg Subtype.val (Option.some.inj same)
    exact different (coordinate.trans value)
  refine ⟨⟨some other,some mark,otherLabel,rfl,oldDifferent⟩,some mark,?_,rfl⟩
  exact ⟨marked,fun same => markNotHeader state m terminal least frame finalRegion i before (congrArg Subtype.val same)⟩

include shape marks in
theorem selfcore_original_ancestor_ALL_other_cells_singleton
    (r : MarkedLevelVertex ((selfcoreOriginalAncestorNode state frame i positive (by omega)).returnState state))
    (other : r≠selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i positive before)
    (a : ((selfcoreOriginalAncestorNode state frame i positive (by omega)).returnState state).carrier)
    (member : markedLevelLabel ((selfcoreOriginalAncestorNode state frame i positive (by omega)).returnState state) a=r) :
    a=markedLevelEntry ((selfcoreOriginalAncestorNode state frame i positive (by omega)).returnState state) r := by
  let node := selfcoreOriginalAncestorNode state frame i positive (by omega)
  let parent := node.returnState state
  let q := selfcoreOriginalAncestorSelectedChild state m terminal least frame finalRegion i positive before
  by_cases root : r=markedLevelLabel parent parent.header
  · have aRoot := (marked_level_root_fiber parent a).mp (member.trans root)
    have entryRoot := (marked_level_root_fiber parent (markedLevelEntry parent r)).mp ((marked_level_entry_spec parent r).1.trans root)
    exact aRoot.trans entryRoot.symm
  · have unmarked : ¬ MarkedLevelRoots parent r := by
      rintro ⟨b,mark,bLabel⟩
      cases b with
      | none => exact mark
      | some b =>
        have same : b.val=m := (marks b.val mark.1).resolve_left
          (fun same => node.outsideHeader (same ▸ b.property))
        have physical : b=(⟨m,markParent state m terminal least frame finalRegion i before⟩ : {v : state.carrier // node.region v}) := Subtype.ext same
        exact other (bLabel.symm.trans (congrArg (markedLevelLabel parent) (congrArg some physical)))
    exact (original_tower_core_unmarked_fiber_singleton state shape node r root unmarked a).mp member

include before in
theorem selfcore_original_ancestor_adjacent_WHOLE_physical_size_strict :
    (subtypeListing state.vertices (frame.region (i+1))).elements.length<
      (subtypeListing state.vertices (frame.region i)).elements.length := by
  let parent := subtypeListing state.vertices (frame.region i)
  let child := subtypeListing state.vertices (frame.region (i+1))
  let selected := subtypeListing parent (fun a => frame.region (i+1) a.val)
  have subset : ∀ a,frame.region (i+1) a → frame.region i a := by
    intro a member
    rw [frame.nextRegion i before] at member
    exact member.1
  let forward : {a : {v : state.carrier // frame.region i v} // frame.region (i+1) a.val} →
      {v : state.carrier // frame.region (i+1) v} := fun a => ⟨a.val.val,a.property⟩
  let backward : {v : state.carrier // frame.region (i+1) v} →
      {a : {v : state.carrier // frame.region i v} // frame.region (i+1) a.val} := fun a => ⟨⟨a.val,subset a.val a.property⟩,a.property⟩
  have same := bijection_listing_length selected child forward backward (fun _ => rfl) (fun _ => rfl)
  have hierarchy := (hierarchy_characterization state.vertices.elements state.vertices.complete (state.strong state.header)).mp state.headerValid
  have entry : frame.region i (frame.header i) := descent_header_in hierarchy (tower_ancestor_frame_node state frame i (by omega))
  have outside : ¬ frame.region (i+1) (frame.header i) := by
    intro member
    rw [frame.nextRegion i before] at member
    exact member.2.1 rfl
  have positive := finite_listing_positive (subtypeListing parent (fun a => ¬ frame.region (i+1) a.val)) ⟨⟨frame.header i,entry⟩,outside⟩
  have split := subset_and_complement_size parent (fun a => frame.region (i+1) a.val)
  change selected.elements.length+(subtypeListing parent (fun a => ¬ frame.region (i+1) a.val)).elements.length=parent.elements.length at split
  change child.elements.length<parent.elements.length
  omega

end
end ReducibleFlow.Formal

