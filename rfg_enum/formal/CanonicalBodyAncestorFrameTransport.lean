module
public import SelfcoreWholeChainFinalACanonicalHierarchyRecovery

@[expose] public section

/-! Exact adjacent ancestor frames when a genuine old body becomes the
canonical child of the next actual physical graph. -/
namespace ReducibleFlow.Formal
universe u v
open Classical

noncomputable def canonicalBodyRegionImage {C : Type u} {V : Type v}
    {E : C → C → Prop} {F : V → V → Prop} {S : V → Prop}
    (iso : GraphIso E (inducedRelation F S)) (P : C → Prop) (a : V) : Prop :=
  ∃ old : C,P old ∧ a=(iso.forward old).val

public theorem portPrivate_CanonicalBodyAncestorFrameTransport_imageAt {C : Type u} {V : Type v}
    {E : C → C → Prop} {F : V → V → Prop} {S : V → Prop}
    (iso : GraphIso E (inducedRelation F S)) (P : C → Prop) (a : {a // S a}) :
    canonicalBodyRegionImage iso P a.val ↔ P (iso.backward a) := by
  constructor
  · rintro ⟨old,inside,same⟩
    have equal : a=iso.forward old := Subtype.ext same
    rw [equal,iso.left_inverse]
    exact inside
  · intro inside
    exact ⟨iso.backward a,inside,(congrArg Subtype.val (iso.right_inverse a)).symm⟩

public theorem portPrivate_CanonicalBodyAncestorFrameTransport_nativeChild {V : Type v} {F : V → V → Prop} {S P : V → Prop}
    (subset : ∀ a,P a → S a) (p t a : {v // S v}) :
    ChildRegion (inducedRelation F S) (fun a => P a.val) p t a ↔ ChildRegion F P p.val t.val a.val := by
  have nested : inside (inside F P) S=inside F P := by
    funext a b
    exact propext ⟨fun edge => edge.2.2,fun edge => ⟨subset a edge.1,subset b edge.2.1,edge⟩⟩
  have relation : inside (inducedRelation F S) (fun a => P a.val)=inducedRelation (inside F P) S := rfl
  unfold ChildRegion DeletedSCC SameSCC
  rw [relation]
  simp only [ne_eq,Subtype.ext_iff,deleted_reach_induced_iff,nested]

theorem canonical_body_region_ALL_adjacent_children_exact
    {C : Type u} {V : Type v} {E : C → C → Prop} {F : V → V → Prop} {S : V → Prop}
    (iso : GraphIso E (inducedRelation F S)) (P : C → Prop) (p t : C) :
    canonicalBodyRegionImage iso (ChildRegion E P p t)=
      ChildRegion F (canonicalBodyRegionImage iso P) (iso.forward p).val (iso.forward t).val := by
  let nativeP := fun a : {a // S a} => P (iso.backward a)
  let inner : GraphIso (inside E P) (inside (inducedRelation F S) nativeP) := {
    forward := iso.forward
    backward := iso.backward
    left_inverse := iso.left_inverse
    right_inverse := iso.right_inverse
    edge_iff := fun a b => by
      change (P a ∧ P b ∧ E a b) ↔ (P (iso.backward (iso.forward a)) ∧ P (iso.backward (iso.forward b)) ∧ _)
      simp only [iso.left_inverse]
      exact and_congr Iff.rfl (and_congr Iff.rfl (iso.edge_iff a b)) }
  have nativeEq : (fun a : {a // S a} => canonicalBodyRegionImage iso P a.val)=nativeP := by
    funext a; exact propext (portPrivate_CanonicalBodyAncestorFrameTransport_imageAt iso P a)
  have native : ∀ a : {a // S a},
      ChildRegion F (canonicalBodyRegionImage iso P) (iso.forward p).val (iso.forward t).val a.val ↔
        ChildRegion E P p t (iso.backward a) := by
    intro a
    have moved := portPrivate_CanonicalBodyAncestorFrameTransport_nativeChild (F := F) (S := S) (P := canonicalBodyRegionImage iso P)
      (fun a ⟨old,_,same⟩ => same ▸ (iso.forward old).property) (iso.forward p) (iso.forward t) a
    rw [nativeEq] at moved
    exact moved.symm.trans (and_congr Iff.rfl (graph_iso_deleted_scc_backward inner p t a))
  funext a
  apply propext
  constructor
  · rintro ⟨old,member,same⟩
    have moved := (native (iso.forward old)).mpr (by simpa only [iso.left_inverse] using member)
    exact same.symm ▸ moved
  · intro member
    have inBody : S a := by
      obtain ⟨old,_,same⟩ := member.1
      exact same ▸ (iso.forward old).property
    exact ⟨iso.backward ⟨a,inBody⟩,(native ⟨a,inBody⟩).mp member,
      (congrArg Subtype.val (iso.right_inverse ⟨a,inBody⟩)).symm⟩

noncomputable def canonicalBodyAncestorFramePrepend
    (old : MarkedStrongState.{u}) (next : MarkedStrongState.{v}) (S : next.carrier → Prop)
    (iso : GraphIso old.relation (inducedRelation next.relation S))
    (child : S=ChildRegion next.relation (fun _ => True) next.header (iso.forward old.header).val)
    (nodeLift : ∀ P e,HierarchyDescent old.relation (fun _ => True) old.header P e →
      HierarchyDescent next.relation (fun _ => True) next.header (canonicalBodyRegionImage iso P) (iso.forward e).val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame old depth) : TowerPhysicalAncestorFrame next (depth+1) := by
  have whole : canonicalBodyRegionImage iso (fun _ => True)=S := by
    funext a
    apply propext
    constructor
    · rintro ⟨old,_,same⟩; exact same ▸ (iso.forward old).property
    · intro member
      exact ⟨iso.backward ⟨a,member⟩,trivial,(congrArg Subtype.val (iso.right_inverse ⟨a,member⟩)).symm⟩
  have hierarchy := (hierarchy_characterization next.vertices.elements next.vertices.complete
    (next.strong next.header)).mp next.headerValid
  let region := fun i : Nat => if i=0 then (fun _ => True) else canonicalBodyRegionImage iso (frame.region (i-1))
  let header := fun i : Nat => if i=0 then next.header else (iso.forward (frame.header (i-1))).val
  let representative := fun i : Nat => if i=0 then (iso.forward old.header).val else (iso.forward (frame.representative (i-1))).val
  refine ⟨region,header,representative,?_,?_,?_,?_,?_,?_⟩
  · simp only [region,ite_true]
  · simp only [header,ite_true]
  · intro i bound
    cases i with
    | zero =>
      have member := (iso.forward old.header).property
      have moved := (Iff.of_eq (congrFun child (iso.forward old.header).val)).mp member
      exact ⟨trivial,fun same => moved.2.1 same⟩
    | succ j =>
      have before : j<depth := by omega
      obtain ⟨member,different⟩ := frame.proper j before
      refine ⟨⟨frame.representative j,member,?_⟩,?_⟩
      · simp only [representative,Nat.add_sub_cancel,Nat.succ_ne_zero,ite_false]
      · intro same
        have values : (iso.forward (frame.representative j)).val=(iso.forward (frame.header j)).val := same
        exact different (iso_injective iso (Subtype.ext values))
  · intro i bound
    cases i with
    | zero =>
      change canonicalBodyRegionImage iso (frame.region 0)=ChildRegion next.relation (fun _ => True) next.header (iso.forward old.header).val
      rw [frame.initial]
      exact whole.trans child
    | succ j =>
      have before : j<depth := by omega
      change canonicalBodyRegionImage iso (frame.region (j+1))=
        ChildRegion next.relation (canonicalBodyRegionImage iso (frame.region j))
          (iso.forward (frame.header j)).val (iso.forward (frame.representative j)).val
      rw [frame.nextRegion j before,canonical_body_region_ALL_adjacent_children_exact]
  · intro i bound
    cases i with
    | zero =>
      change ChildRegion next.relation (fun _ => True) next.header (iso.forward old.header).val (iso.forward (frame.header 0)).val
      rw [frame.initialHeader]
      exact (Iff.of_eq (congrFun child (iso.forward old.header).val)).mp (iso.forward old.header).property
    | succ j =>
      have before : j<depth := by omega
      change ChildRegion next.relation (canonicalBodyRegionImage iso (frame.region j))
        (iso.forward (frame.header j)).val (iso.forward (frame.representative j)).val (iso.forward (frame.header (j+1))).val
      rw [← canonical_body_region_ALL_adjacent_children_exact]
      exact ⟨frame.header (j+1),frame.nextEntry j before,rfl⟩
  · intro i bound
    cases i with
    | zero =>
      change EntryHierarchy next.relation (ChildRegion next.relation (fun _ => True) next.header (iso.forward old.header).val)
        (iso.forward (frame.header 0)).val
      rw [frame.initialHeader]
      exact Eq.mp (congrArg (fun region => EntryHierarchy next.relation region (iso.forward old.header).val)
        (whole.trans child)) (descent_hierarchy hierarchy (nodeLift (fun _ => True) old.header .self))
    | succ j =>
      have before : j<depth := by omega
      change EntryHierarchy next.relation
        (ChildRegion next.relation (canonicalBodyRegionImage iso (frame.region j))
          (iso.forward (frame.header j)).val (iso.forward (frame.representative j)).val) (iso.forward (frame.header (j+1))).val
      rw [← canonical_body_region_ALL_adjacent_children_exact,← frame.nextRegion j before]
      exact descent_hierarchy hierarchy (nodeLift (frame.region (j+1)) (frame.header (j+1))
        (tower_ancestor_frame_node old frame (j+1) (by omega)))

theorem canonical_body_ancestor_frame_prepend_ALL_regions_and_entries
    (old : MarkedStrongState.{u}) (next : MarkedStrongState.{v}) (S : next.carrier → Prop)
    (iso : GraphIso old.relation (inducedRelation next.relation S))
    (child : S=ChildRegion next.relation (fun _ => True) next.header (iso.forward old.header).val)
    (nodeLift : ∀ P e,HierarchyDescent old.relation (fun _ => True) old.header P e →
      HierarchyDescent next.relation (fun _ => True) next.header (canonicalBodyRegionImage iso P) (iso.forward e).val)
    {depth : Nat} (frame : TowerPhysicalAncestorFrame old depth) (i : Nat) :
    (canonicalBodyAncestorFramePrepend old next S iso child nodeLift frame).region (i+1)=canonicalBodyRegionImage iso (frame.region i) ∧
    (canonicalBodyAncestorFramePrepend old next S iso child nodeLift frame).header (i+1)=(iso.forward (frame.header i)).val := by
  simp only [canonicalBodyAncestorFramePrepend,Nat.add_sub_cancel,Nat.add_one_ne_zero,ite_false]
  exact ⟨trivial,trivial⟩

end ReducibleFlow.Formal

