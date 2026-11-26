module
public import OriginalTowerReturnNodes

@[expose] public section

/-! Canonical marked-fat children of ANY original physical hierarchy-node
return state recover original hierarchy nodes. No top-level escape premise. -/
namespace ReducibleFlow.Formal
universe u

def originalTowerChildRegion (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (q : MarkedLevelVertex (node.returnState state)) (v : state.carrier) : Prop :=
  ∃ a : {v // node.region v}, v = a.val ∧ markedLevelLabel (node.returnState state) (some a) = q

theorem original_tower_return_fresh_fiber (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (v : (node.returnState state).carrier) :
    markedLevelLabel (node.returnState state) v = markedLevelLabel (node.returnState state) none ↔ v = none := by
  constructor
  · intro same
    have scc := sameSCC_symm (component_eq_iff.mp same)
    exact deleted_sink_reach_eq (return_deleted_header_sink node.entry) scc.1
  · intro same
    exact congrArg (markedLevelLabel (node.returnState state)) same

theorem original_tower_child_physical_scc (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (q : MarkedLevelVertex (node.returnState state))
    (different : q ≠ markedLevelLabel (node.returnState state) (node.returnState state).header)
    (fat : MarkedLevelFatChild (node.returnState state) q) :
    ∃ d : {v // node.region v}, markedLevelEntry (node.returnState state) q = some d ∧ d ≠ node.entry ∧
      ∀ v, markedLevelLabel (node.returnState state) v = q ↔
        ∃ a : {v // node.region v}, v = some a ∧
          DeletedSCC (inducedRelation state.relation node.region) node.entry d a := by
  let child := node.returnState state
  have noFresh : q ≠ markedLevelLabel child none := by
    intro same
    obtain ⟨a, b, first, second, ne⟩ := fat.1
    have aNone := (original_tower_return_fresh_fiber state node a).mp (first.trans same)
    have bNone := (original_tower_return_fresh_fiber state node b).mp (second.trans same)
    exact ne (aNone.trans bNone.symm)
  have entry := (marked_level_entry_spec child q).1
  have region := marked_level_child_region child q different
  cases physical : markedLevelEntry child q with
  | none => exact False.elim (noFresh (physical ▸ entry).symm)
  | some d =>
    refine ⟨d, rfl, ?_, ?_⟩
    · intro same
      exact (marked_level_child_entry_different child q different) (physical.trans (congrArg some same))
    · intro v
      have original := Iff.of_eq (congrFun region v)
      rw [physical] at original
      exact original.trans (return_deleted_header_old_scc node.entry d v)

/-- Original physical recovery and certificate derivation at EVERY node,
so the constructor can be iterated along arbitrary actual return paths. -/
theorem original_tower_child_node_exists (state : MarkedStrongState.{u}) (node : OriginalTowerReturnNode state)
    (q : MarkedLevelVertex (node.returnState state))
    (different : q ≠ markedLevelLabel (node.returnState state) (node.returnState state).header)
    (fat : MarkedLevelFatChild (node.returnState state) q) :
    ∃ next : OriginalTowerReturnNode state, ∃ d : {v // node.region v},
      markedLevelEntry (node.returnState state) q = some d ∧
      next.region = originalTowerChildRegion state node q ∧ next.entry.val = d.val := by
  let child := node.returnState state
  obtain ⟨d, entry, ne, fibers⟩ := original_tower_child_physical_scc state node q different fat
  let C := originalTowerChildRegion state node q
  have region : C = ChildRegion state.relation node.region node.entry.val d.val := by
    funext v
    apply propext
    constructor
    · rintro ⟨a, same, member⟩
      obtain ⟨z, equal, oldNe, first, second⟩ := (fibers (some a)).mp member
      have az : a = z := Option.some.inj equal
      subst z
      subst v
      exact ⟨a.property, (fun eq => oldNe (Subtype.ext eq)),
        (deleted_reach_induced_iff node.entry d a).mp first,
        (deleted_reach_induced_iff node.entry a d).mp second⟩
    · rintro ⟨member, oldNe, first, second⟩
      let a : {v // node.region v} := ⟨v, member⟩
      have old : DeletedSCC (inducedRelation state.relation node.region) node.entry d a :=
        ⟨(fun eq => oldNe (congrArg Subtype.val eq)),
          (deleted_reach_induced_iff node.entry d a).mpr first,
          (deleted_reach_induced_iff node.entry a d).mpr second⟩
      exact ⟨a, rfl, (fibers (some a)).mpr ⟨a, rfl, old⟩⟩
  have childMember : C d.val := ⟨d, rfl, (fibers (some d)).mpr ⟨d, rfl, ne, sameSCC_refl _ d⟩⟩
  have root := (hierarchy_characterization state.vertices.elements state.vertices.complete
    (state.strong state.header)).mp state.headerValid
  have parentHierarchy := descent_hierarchy root node.descent
  have parentAmbient := entry_from_child parentHierarchy
  have ambient : ∀ a b, ¬ C a → C b → state.relation a b → b = d.val := by
    intro a b outside inside edge
    obtain ⟨target, targetEq, targetLabel⟩ := inside
    subst b
    by_cases parentA : node.region a
    · have sourceOutside : ¬ markedLevelLabel child (some ⟨a, parentA⟩) = q :=
        fun label => outside ⟨⟨a, parentA⟩, rfl, label⟩
      have found := (marked_level_entry_spec child q).2.1 (some ⟨a, parentA⟩) (some target)
        sourceOutside targetLabel edge
      rw [entry] at found
      exact congrArg Subtype.val (Option.some.inj found)
    · have same := parentAmbient a target.val parentA target.property edge
      have inside : ChildRegion state.relation node.region node.entry.val d.val target.val :=
        region ▸ ⟨target, rfl, targetLabel⟩
      exact False.elim (inside.2.1 same)
  cases parentHierarchy with
  | node rootIn parentEntry headers headersIn children =>
    have oldNe : d.val ≠ node.entry.val := fun same => ne (Subtype.ext same)
    have certificate := children d.val d.property oldNe
    have originalMember : ChildRegion state.relation node.region node.entry.val d.val d.val := region ▸ childMember
    have same : d.val = headers d.val := common_entry_unique
      (fun member => node.outsideHeader member.1) originalMember (state.strong state.header d.val)
      (by rw [← region]; exact ambient) (entry_from_child certificate)
    rw [← same] at certificate
    have path : HierarchyDescent state.relation (fun _ => True) state.header
        (ChildRegion state.relation node.region node.entry.val d.val) d.val :=
      .child node.descent d.property oldNe originalMember certificate
    rw [← region] at path
    let next : OriginalTowerReturnNode state := {
      region := C
      entry := ⟨d.val, childMember⟩
      descent := path
      outsideHeader := by
        rintro ⟨a, same, _⟩
        exact node.outsideHeader (same ▸ a.property) }
    exact ⟨next, d, entry, rfl, rfl⟩

end ReducibleFlow.Formal

