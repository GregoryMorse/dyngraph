module
public import SelfcoreCountedMNormalizedReturnRecovery

@[expose] public section

/-! An actual full return isomorphism with physical vertex coordinates lifts
EVERY inner return extraction to the original ambient graph. The outer fresh
return contributes exactly the exits outside the enclosing physical region. -/
namespace ReducibleFlow.Formal
open Classical

noncomputable def physicalReturnSubregionImage {C V : Type} (S : V → Prop)
    (labels : LabelIso C {v // S v}) (P : C → Prop) (v : V) : Prop :=
  ∃ a, P a ∧ (labels.forward a).val=v

noncomputable def physicalReturnSubregionGraphIso {C V : Type}
    (R : Option C → Option C → Prop) (E : V → V → Prop)
    (S : V → Prop) (root : {v // S v}) (labels : LabelIso C {v // S v})
    (iso : GraphIso R (returnRelation E S root))
    (fresh : iso.forward none=none)
    (physical : ∀ a,iso.forward (some a)=some (labels.forward a))
    (P : C → Prop) (point : {a // P a}) :
  GraphIso (returnRelation R (fun a => Option.elim a False P) ⟨some point.val,point.property⟩)
    (returnRelation E (physicalReturnSubregionImage S labels P)
      ⟨(labels.forward point.val).val,⟨point.val,point.property,rfl⟩⟩) := by
  let image := physicalReturnSubregionImage S labels P
  have subset : ∀ v,image v → S v := by
    rintro v ⟨a,_,same⟩
    exact same ▸ (labels.forward a).property
  let finalPoint : {v // image v} := ⟨(labels.forward point.val).val,⟨point.val,point.property,rfl⟩⟩
  let inner := fun a : Option C => Option.elim a False P
  let innerPoint : {a // inner a} := ⟨some point.val,point.property⟩
  let transported := returnGraphIsomorphismTransport iso inner innerPoint
  have backwardsFresh : iso.backward none=none := by
    exact (congrArg iso.backward fresh).symm.trans (iso.left_inverse none)
  have backwardsPhysical : ∀ v,iso.backward (some v)=some (labels.backward v) := by
    intro v
    have same := physical (labels.backward v)
    rw [labels.right_inverse] at same
    exact (congrArg iso.backward same).symm.trans (iso.left_inverse (some (labels.backward v)))
  let pulled := fun a => inner (iso.backward a)
  let normalized := fun a : Option {v // S v} => Option.elim a False (fun v => image v.val)
  have regions : ∀ a,pulled a ↔ normalized a := by
    intro a
    cases a with
    | none => change inner (iso.backward none) ↔ False; rw [backwardsFresh]; exact Iff.rfl
    | some v =>
      change inner (iso.backward (some v)) ↔ image v.val
      rw [backwardsPhysical]
      change P (labels.backward v) ↔ ∃ a,P a ∧ (labels.forward a).val=v.val
      constructor
      · intro member
        exact ⟨labels.backward v,member,congrArg Subtype.val (labels.right_inverse v)⟩
      · rintro ⟨a,member,same⟩
        have equal : labels.forward a=v := Subtype.ext same
        have back := congrArg labels.backward equal
        rw [labels.left_inverse] at back
        exact back ▸ member
  let nested := independentNestedReturnGraphIso E S image subset root finalPoint
  let nestedPoint := (independentNestedReturnBodyLabels S image subset).forward finalPoint
  let transportedPoint := (returnGraphCellTransportLabels iso inner).forward innerPoint
  have points : transportedPoint.val=nestedPoint.val := by
    change iso.forward (some point.val)=some ⟨(labels.forward point.val).val,subset _ ⟨point.val,point.property,rfl⟩⟩
    exact (physical point.val).trans (congrArg some (Subtype.ext rfl))
  let normalizeTo := fun {T : Option {v // S v} → Prop} (second : {a // T a})
    (sameRegions : ∀ a,pulled a ↔ T a) (samePoint : transportedPoint.val=second.val) =>
      returnRegionPredicateGraphIso (returnRelation E S root) pulled T sameRegions transportedPoint second samePoint
  let normalization := normalizeTo nestedPoint (by
    intro a
    cases a with
    | none => exact regions none
    | some a => exact regions (some a)) points
  exact (transported.trans normalization).trans nested.symm

theorem physical_return_subregion_ALL_original_physical_coordinates {C V : Type}
    (R : Option C → Option C → Prop) (E : V → V → Prop)
    (S : V → Prop) (root : {v // S v}) (labels : LabelIso C {v // S v})
    (iso : GraphIso R (returnRelation E S root))
    (fresh : iso.forward none=none)
    (physical : ∀ a,iso.forward (some a)=some (labels.forward a))
    (P : C → Prop) (point : {a // P a}) :
  (physicalReturnSubregionGraphIso R E S root labels iso fresh physical P point).forward none=none ∧
    ∀ (a : C) (inside : P a),
      (physicalReturnSubregionGraphIso R E S root labels iso fresh physical P point).forward (some ⟨some a,inside⟩)=
        some ⟨(labels.forward a).val,⟨a,inside,rfl⟩⟩ := by
  constructor
  · rfl
  · intro a inside
    apply congrArg some
    apply Subtype.ext
    simp only [returnGraphCellTransportLabels,returnRegionPredicateLabels,independentNestedReturnBodyLabels,physical]


end ReducibleFlow.Formal

