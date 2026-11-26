module
public import SelfcoreLiteralChainCanonicalHierarchyNodes

@[expose] public section

/-! Lift standalone subtype descents back into a genuine containing ambient
hierarchy. Every child entry is checked against actual parent-region paths. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

def nativeHierarchyRegionImage (S : V → Prop) (P : {a // S a} → Prop) (a : V) : Prop :=
  ∃ member : S a, P ⟨a,member⟩

public theorem portPrivate_NativeHierarchyDescentAmbientLift_imageAt (S : V → Prop) (P : {a // S a} → Prop) (a : {a // S a}) :
    nativeHierarchyRegionImage S P a.val ↔ P a := by
  exact ⟨fun ⟨_,inside⟩ => inside,fun inside => ⟨a.property,inside⟩⟩

public theorem portPrivate_NativeHierarchyDescentAmbientLift_nativeChild {E : V → V → Prop} {S P : V → Prop}
    (subset : ∀ a,P a → S a) (p t a : {v // S v}) :
    ChildRegion (inducedRelation E S) (fun a => P a.val) p t a ↔ ChildRegion E P p.val t.val a.val := by
  have nested : inside (inside E P) S=inside E P := by
    funext a b
    exact propext ⟨fun edge => edge.2.2,fun edge => ⟨subset a edge.1,subset b edge.2.1,edge⟩⟩
  have relation : inside (inducedRelation E S) (fun a => P a.val)=inducedRelation (inside E P) S := rfl
  unfold ChildRegion DeletedSCC SameSCC
  rw [relation]
  simp only [ne_eq,Subtype.ext_iff,deleted_reach_induced_iff,nested]

public theorem imageChild {E : V → V → Prop} {S : V → Prop}
    (P : {a // S a} → Prop) (p t : {a // S a}) :
    nativeHierarchyRegionImage S (ChildRegion (inducedRelation E S) P p t)=
      ChildRegion E (nativeHierarchyRegionImage S P) p.val t.val := by
  have originalP : (fun a : {a // S a} => nativeHierarchyRegionImage S P a.val)=P := by
    funext a; exact propext (portPrivate_NativeHierarchyDescentAmbientLift_imageAt S P a)
  have equivalent : ∀ a : {a // S a},
      ChildRegion (inducedRelation E S) P p t a ↔
        ChildRegion E (nativeHierarchyRegionImage S P) p.val t.val a.val := by
    intro a
    have native := portPrivate_NativeHierarchyDescentAmbientLift_nativeChild (E := E) (S := S) (P := nativeHierarchyRegionImage S P) (fun _ member => member.choose) p t a
    rw [originalP] at native
    exact native
  funext a
  apply propext
  constructor
  · rintro ⟨member,inside⟩; exact (equivalent ⟨a,member⟩).mp inside
  · intro inside
    exact ⟨inside.1.choose,(equivalent ⟨a,inside.1.choose⟩).mpr inside⟩

theorem original_native_subtype_hierarchy_descent_ambient_lift
    {E : V → V → Prop} {S : V → Prop} (root : {a // S a})
    (hierarchy : EntryHierarchy E S root.val) (flow : FlowOn E S root.val)
    (P : {a // S a} → Prop) (e : {a // S a})
    (descent : HierarchyDescent (inducedRelation E S) (fun _ => True) root P e) :
    HierarchyDescent E S root.val (nativeHierarchyRegionImage S P) e.val := by
  induction descent with
  | self =>
    have whole : nativeHierarchyRegionImage S (fun _ => True)=S := by
      funext a; exact propext ⟨fun ⟨member,_⟩ => member,fun member => ⟨member,trivial⟩⟩
    rw [whole]; exact .self
  | @child P p t d parent member different entry certificate ih =>
    let region := nativeHierarchyRegionImage S P
    let child := ChildRegion E region p.val t.val
    have liftedMember : region t.val := (portPrivate_NativeHierarchyDescentAmbientLift_imageAt S P t).mpr member
    have liftedEntry : child d.val := by
      change ChildRegion E (nativeHierarchyRegionImage S P) p.val t.val d.val
      rw [← imageChild P p t]
      exact ⟨d.property,entry⟩
    have differentVal : t.val≠p.val := fun same => different (Subtype.ext same)
    have parentHierarchy := descent_hierarchy hierarchy ih
    cases parentHierarchy with
    | node rootIn ambient headers headersIn children =>
      have chosen := children t.val liftedMember differentVal
      have ports : ∀ a b,¬ child a → child b → inside E region a b → b=d.val := by
        intro a b outside inside edge
        let na : {a // S a} := ⟨a,edge.1.choose⟩
        let nb : {a // S a} := ⟨b,edge.2.1.choose⟩
        have absent : ¬ ChildRegion (inducedRelation E S) P p t na := by
          intro original
          apply outside
          change ChildRegion E (nativeHierarchyRegionImage S P) p.val t.val a
          rw [← imageChild P p t]
          exact ⟨na.property,original⟩
        have present : ChildRegion (inducedRelation E S) P p t nb := by
          have native : nativeHierarchyRegionImage S (ChildRegion (inducedRelation E S) P p t) b := by
            rw [imageChild P p t]; exact inside
          exact (portPrivate_NativeHierarchyDescentAmbientLift_imageAt S (ChildRegion (inducedRelation E S) P p t) nb).mp native
        exact congrArg Subtype.val ((entry_from_child certificate) na nb absent present edge.2.2)
      have same := common_entry_unique (E := inside E region) (S := child) (root := p.val)
        (d := d.val) (e := headers t.val) (fun inside => inside.2.1 rfl) liftedEntry
        (descent_flow flow ih d.val liftedEntry.1) ports
        (fun a b outside inside edge => (entry_from_child chosen) a b outside inside edge.2.2)
      rw [← same] at chosen
      have result : HierarchyDescent E S root.val child d.val :=
        .child ih liftedMember differentVal liftedEntry chosen
      rw [imageChild P p t]
      exact result

end ReducibleFlow.Formal

