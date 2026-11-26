module
public import SelfcoreActualNestedAReturnRecovery

@[expose] public section

/-! Physical full-return realizations compose by genuine inner extraction.
Both carrier inverses and the original/fresh coordinates are retained. -/
namespace ReducibleFlow.Formal
open Classical

structure PhysicalReturnRealization {C V : Type} (point : C)
    (R : Option C → Option C → Prop) (E : V → V → Prop) where
  region : V → Prop
  labels : LabelIso C {v // region v}
  graphIso : GraphIso R (returnRelation E region (labels.forward point))
  fresh : graphIso.forward none=none
  physical : ∀ a,graphIso.forward (some a)=some (labels.forward a)

noncomputable def physicalReturnSubregionBodyLabels {C V : Type} (S : V → Prop)
    (labels : LabelIso C {v // S v}) (P : C → Prop) :
  LabelIso {a // P a} {v // physicalReturnSubregionImage S labels P v} := by
  have inOuter : ∀ v,physicalReturnSubregionImage S labels P v → S v := by
    rintro v ⟨a,_,same⟩
    exact same ▸ (labels.forward a).property
  let back := fun v : {v // physicalReturnSubregionImage S labels P v} =>
    labels.backward ⟨v.val,inOuter v.val v.property⟩
  have backInside : ∀ v,P (back v) := by
    intro v
    obtain ⟨a,inside,same⟩ := v.property
    have equal : labels.forward a=⟨v.val,inOuter v.val v.property⟩ := Subtype.ext same
    have recovered := congrArg labels.backward equal
    rw [labels.left_inverse] at recovered
    change P (labels.backward ⟨v.val,inOuter v.val v.property⟩)
    exact recovered ▸ inside
  refine ⟨fun a => ⟨(labels.forward a.val).val,⟨a.val,a.property,rfl⟩⟩,
    fun v => ⟨back v,backInside v⟩,?_,?_⟩
  · intro a
    apply Subtype.ext
    exact labels.left_inverse a.val
  · intro v
    apply Subtype.ext
    change (labels.forward (back v)).val=v.val
    exact congrArg Subtype.val (labels.right_inverse ⟨v.val,inOuter v.val v.property⟩)

noncomputable def physicalReturnRealizationDescend {C D V : Type}
    (point : C) (R : Option C → Option C → Prop)
    (nextPoint : D) (nextR : Option D → Option D → Prop) (E : V → V → Prop)
    (outer : PhysicalReturnRealization nextPoint nextR E)
    (P : D → Prop) (childLabels : LabelIso C {a // P a})
    (childIso : GraphIso R (returnRelation nextR (fun a => Option.elim a False P)
      ⟨some (childLabels.forward point).val,(childLabels.forward point).property⟩))
    (childFresh : childIso.forward none=none)
    (childPhysical : ∀ a,childIso.forward (some a)=
      some ⟨some (childLabels.forward a).val,(childLabels.forward a).property⟩) :
    PhysicalReturnRealization point R E := by
  let imageLabels := physicalReturnSubregionBodyLabels outer.region outer.labels P
  let labels : LabelIso C {v // physicalReturnSubregionImage outer.region outer.labels P v} := {
    forward := fun a => imageLabels.forward (childLabels.forward a)
    backward := fun v => childLabels.backward (imageLabels.backward v)
    left_inverse := fun a => by rw [imageLabels.left_inverse,childLabels.left_inverse]
    right_inverse := fun v => by rw [childLabels.right_inverse,imageLabels.right_inverse] }
  let lifted := physicalReturnSubregionGraphIso nextR E outer.region (outer.labels.forward nextPoint)
    outer.labels outer.graphIso outer.fresh outer.physical P (childLabels.forward point)
  let iso := childIso.trans lifted
  have coordinates := physical_return_subregion_ALL_original_physical_coordinates nextR E outer.region
    (outer.labels.forward nextPoint) outer.labels outer.graphIso outer.fresh outer.physical P (childLabels.forward point)
  refine ⟨_,labels,iso,?_,?_⟩
  · change lifted.forward (childIso.forward none)=none
    rw [childFresh,coordinates.1]
  · intro a
    change lifted.forward (childIso.forward (some a))=some (labels.forward a)
    rw [childPhysical a,coordinates.2 (childLabels.forward a).val (childLabels.forward a).property]
    rfl

end ReducibleFlow.Formal

