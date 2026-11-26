module
public import CanonicalInflationLabelProfiles
public import TerminalSelectedBlocks

@[expose] public section

/-! Genuine hierarchy nodes and singleton-clean positions are invariant
under graph relabeling with exact header and physical-mark transport.
Needed to count canonical cores by their surviving original labels. -/
namespace ReducibleFlow.Formal

universe u v

theorem marked_core_hierarchy_descent_relabel
    (first : MarkedStrongState.{u}) (second : MarkedStrongState.{v})
    (iso : GraphIso first.relation second.relation)
    (roots : iso.forward first.header = second.header)
    (S : first.carrier → Prop) (e : first.carrier)
    (descent : HierarchyDescent first.relation (fun _ => True) first.header S e) :
    HierarchyDescent second.relation (fun _ => True) second.header
      (fun a => S (iso.backward a)) (iso.forward e) := by
  have oldHierarchy := (hierarchy_characterization first.vertices.elements first.vertices.complete
    (first.strong first.header)).mp first.headerValid
  have hierarchy := (hierarchy_characterization second.vertices.elements second.vertices.complete
    (second.strong second.header)).mp second.headerValid
  rw [← roots] at hierarchy ⊢
  induction descent with
  | self => exact .self
  | @child P p t e parent member different entry childCertificate ih =>
    have oldParent := descent_hierarchy oldHierarchy parent
    have newParent := descent_hierarchy hierarchy ih
    have newMember : P (iso.backward (iso.forward t)) := by simpa only [iso.left_inverse] using member
    have newDifferent : iso.forward t ≠ iso.forward p := fun eq => different (iso_injective iso eq)
    have oldGlobal := child_region_global_scc (entry_from_child oldParent) member
    have newGlobal := child_region_global_scc (entry_from_child newParent) newMember
    have regionEq : (fun a => ChildRegion first.relation P p t (iso.backward a)) =
        ChildRegion second.relation (fun a => P (iso.backward a)) (iso.forward p) (iso.forward t) := by
      rw [oldGlobal, newGlobal]
      funext a
      apply propext
      exact (graph_iso_deleted_scc_backward iso p t a).symm
    have newEntry : ChildRegion second.relation (fun a => P (iso.backward a))
        (iso.forward p) (iso.forward t) (iso.forward e) := by
      rw [← regionEq]
      simpa only [iso.left_inverse] using entry
    have ports : ∀ a b, ¬ ChildRegion second.relation (fun a => P (iso.backward a))
        (iso.forward p) (iso.forward t) a →
        ChildRegion second.relation (fun a => P (iso.backward a))
          (iso.forward p) (iso.forward t) b → second.relation a b → b = iso.forward e := by
      intro a b outside insideB edge
      rw [← regionEq] at outside insideB
      have target := (entry_from_child childCertificate) (iso.backward a) (iso.backward b)
        outside insideB ((iso.symm.edge_iff a b).mp edge)
      exact (iso.right_inverse b).symm.trans (congrArg iso.forward target)
    cases newParent with
    | node rootIn parentEntry header headerIn children =>
      have chosen := children (iso.forward t) newMember newDifferent
      have headerEq : iso.forward e = header (iso.forward t) :=
        common_entry_unique (fun h => h.2.1 rfl) newEntry (second.strong _ _)
          ports (entry_from_child chosen)
      rw [← headerEq] at chosen
      rw [regionEq]
      exact .child ih newMember newDifferent newEntry chosen

theorem marked_core_inflatable_position_relabel
    (first : MarkedStrongState.{u}) (second : MarkedStrongState.{v})
    (iso : GraphIso first.relation second.relation)
    (roots : iso.forward first.header = second.header)
    (marks : ∀ q, first.marks q ↔ second.marks (iso.forward q))
    (q : first.carrier) (position : CanonicalInflatablePosition first q) :
    CanonicalInflatablePosition second (iso.forward q) := by
  have descent := marked_core_hierarchy_descent_relabel first second iso roots (fun r => r = q) q position.2.2
  have singletonEq : (fun a => iso.backward a = q) = (fun a => a = iso.forward q) := by
    funext a
    apply propext
    exact ⟨fun same => (iso.right_inverse a).symm.trans (congrArg iso.forward same),
      fun same => (congrArg iso.backward same).trans (iso.left_inverse q)⟩
  rw [singletonEq] at descent
  refine ⟨?_, fun marked => position.2.1 ((marks q).mpr marked), descent⟩
  intro same
  exact position.1 (iso_injective iso (same.trans roots.symm))

theorem marked_core_selfcore_shape_relabel
    (first : MarkedStrongState.{u}) (second : MarkedStrongState.{v})
    (iso : GraphIso first.relation second.relation)
    (roots : iso.forward first.header = second.header)
    (marks : ∀ q, first.marks q ↔ second.marks (iso.forward q))
    (shape : CoreSelfcoreShape first) : CoreSelfcoreShape second := by
  intro P p descent proper clean
  have backwardRoots : iso.backward second.header = first.header :=
    (congrArg iso.backward roots).symm.trans (iso.left_inverse first.header)
  have oldDescent := marked_core_hierarchy_descent_relabel second first iso.symm backwardRoots P p descent
  have oldProper : ¬ P (iso.forward first.header) := by simpa only [roots] using proper
  have oldClean : ∀ q, P (iso.forward q) → ¬ first.marks q :=
    fun q member marked => clean (iso.forward q) member ((marks q).mp marked)
  obtain ⟨q, oldEq⟩ := shape (fun a => P (iso.forward a)) (iso.backward p) oldDescent oldProper oldClean
  refine ⟨iso.forward q, ?_⟩
  funext a
  have same := congrFun oldEq (iso.backward a)
  apply propext
  constructor
  · intro member
    have eq : iso.backward a = q := (Iff.of_eq same).mp (by simpa only [iso.right_inverse] using member)
    exact (iso.right_inverse a).symm.trans (congrArg iso.forward eq)
  · intro eq
    have original : P (iso.forward (iso.backward a)) :=
      (Iff.of_eq same).mpr ((congrArg iso.backward eq).trans (iso.left_inverse q))
    simpa only [iso.right_inverse] using original

theorem marked_state_root_validity_relabel
    (first : MarkedStrongState.{u}) (second : MarkedStrongState.{v})
    (iso : GraphIso first.relation second.relation) (q : first.carrier) :
    T1T2Collapse first.relation q ↔ T1T2Collapse second.relation (iso.forward q) :=
  (finite_collapse_iff_hu first.vertices.elements first.vertices.complete (first.strong q)).trans
    ((iso_hu_iff iso).trans
      (finite_collapse_iff_hu second.vertices.elements second.vertices.complete
        (second.strong (iso.forward q))).symm)

theorem marked_state_joint_validity_relabel
    (first : MarkedStrongState.{u}) (second : MarkedStrongState.{v})
    (iso : GraphIso first.relation second.relation)
    (marks : ∀ q, first.marks q ↔ second.marks (iso.forward q)) :
    first.AllMarksValid ↔ second.AllMarksValid := by
  constructor
  · intro valid q marked
    have imageMarked : second.marks (iso.forward (iso.backward q)) :=
      (iso.right_inverse q).symm ▸ marked
    have original := valid (iso.backward q) ((marks (iso.backward q)).mpr imageMarked)
    have moved := (marked_state_root_validity_relabel first second iso (iso.backward q)).mp original
    rw [iso.right_inverse q] at moved
    exact moved
  · intro valid q marked
    exact (marked_state_root_validity_relabel first second iso q).mpr
      (valid (iso.forward q) ((marks q).mp marked))

end ReducibleFlow.Formal

