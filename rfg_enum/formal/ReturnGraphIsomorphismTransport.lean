module
public import SelfcoreNativeChainCorePreservation

@[expose] public section

/-! Return augmentation commutes with a genuine full-graph isomorphism.
Every physical child label and every outgoing exit source is transported. -/
namespace ReducibleFlow.Formal
universe u v
variable {V : Type u} {W : Type v}

noncomputable def returnGraphCellTransportLabels {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (S : V → Prop) :
    LabelIso {a : V // S a} {a : W // S (iso.backward a)} where
  forward := fun a => ⟨iso.forward a.val,by simpa only [iso.left_inverse] using a.property⟩
  backward := fun a => ⟨iso.backward a.val,a.property⟩
  left_inverse := fun a => Subtype.ext (iso.left_inverse a.val)
  right_inverse := fun a => Subtype.ext (iso.right_inverse a.val)

noncomputable def returnGraphIsomorphismTransport {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) (S : V → Prop) (point : {a : V // S a}) :
    GraphIso (returnRelation E S point)
      (returnRelation F (fun a => S (iso.backward a)) ((returnGraphCellTransportLabels iso S).forward point)) := by
  let labels := returnGraphCellTransportLabels iso S
  refine ⟨Option.map labels.forward,Option.map labels.backward,?_,?_,?_⟩
  · intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.left_inverse]
  · intro a; cases a <;> simp only [Option.map_none,Option.map_some,labels.right_inverse]
  · intro a b
    cases a with
    | none =>
      cases b with
      | none => exact Iff.rfl
      | some b => exact ⟨congrArg labels.forward,label_iso_injective labels⟩
    | some a =>
      cases b with
      | some b => exact iso.edge_iff a.val b.val
      | none =>
        constructor
        · rintro ⟨b,outside,edge⟩
          exact ⟨iso.forward b,by simpa only [iso.left_inverse] using outside,(iso.edge_iff a.val b).mp edge⟩
        · rintro ⟨b,outside,edge⟩
          exact ⟨iso.backward b,outside,(iso.edge_iff a.val (iso.backward b)).mpr
            (by simpa only [labels,returnGraphCellTransportLabels,iso.right_inverse] using edge)⟩

theorem graph_isomorphism_ALL_whole_child_regions_transport
    {E : V → V → Prop} {F : W → W → Prop} (iso : GraphIso E F) (h t : V) (a : W) :
    ChildRegion F (fun _ => True) (iso.forward h) (iso.forward t) a ↔
      ChildRegion E (fun _ => True) h t (iso.backward a) := by
  simp only [ChildRegion,inside_true_eq,true_and,DeletedSCC]
  have same := (iso_scc_iff (iso.deleted h) (a := t) (b := iso.backward a))
  simp only [GraphIso.deleted,iso.right_inverse] at same
  have different : a≠iso.forward h ↔ iso.backward a≠h := by
    constructor
    · intro absent equal
      exact absent ((iso.right_inverse a).symm.trans (congrArg iso.forward equal))
    · intro absent equal
      exact absent ((congrArg iso.backward equal).trans (iso.left_inverse h))
  exact and_congr different same.symm

end ReducibleFlow.Formal

