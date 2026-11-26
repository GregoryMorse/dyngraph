module
public import PhysicalCoreWholeFamilyCounts

@[expose] public section

/-! Physical owner frames correspond exactly to assignments of the
complement of the surviving labels to genuine inflatable positions.
Their full cells contain one retained entry plus the assigned labels. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def physicalCoreAddedLabelListing {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) : FiniteListing {a // ¬ core.survivors a} :=
  subtypeListing vertices _

abbrev PhysicalCorePositionTags {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) :=
  {a // ¬ core.survivors a} → {q : {a // core.survivors a} // CanonicalInflatablePosition core.state q}

def physicalCoreOwnerToTags {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    {core : PhysicalCoreDescriptor vertices h marks} (owner : PhysicalCoreOwner core) :
    PhysicalCorePositionTags core := fun a => ⟨owner.val a.val, by
      classical
      apply Classical.byContradiction
      intro absent
      have same := owner.property.2 (owner.val a.val) absent a.val rfl
      exact a.property (same.symm ▸ (owner.val a.val).property)⟩

noncomputable def physicalCoreTagsToOwner {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    {core : PhysicalCoreDescriptor vertices h marks} (tags : PhysicalCorePositionTags core) : PhysicalCoreOwner core := by
  classical
  let owner : V → {a // core.survivors a} := fun a =>
    if member : core.survivors a then ⟨a, member⟩ else (tags ⟨a, member⟩).val
  refine ⟨owner, ?_, ?_⟩
  · intro q
    exact dite_eq_left q.property
  · intro q absent a same
    by_cases member : core.survivors a
    · have original : (⟨a, member⟩ : {a // core.survivors a}) = q := by
        simpa only [owner, dite_eq_left member] using same
      exact congrArg Subtype.val original
    · have original : (tags ⟨a, member⟩).val = q := by
        simpa only [owner, dite_eq_right member] using same
      exact False.elim (absent (original ▸ (tags ⟨a, member⟩).property))

theorem physical_core_owner_tags_roundtrip {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    {core : PhysicalCoreDescriptor vertices h marks} (owner : PhysicalCoreOwner core) :
    physicalCoreTagsToOwner (physicalCoreOwnerToTags owner) = owner := by
  classical
  apply Subtype.ext
  funext a
  by_cases member : core.survivors a
  · change (if member : core.survivors a then (⟨a, member⟩ : {a // core.survivors a})
      else (physicalCoreOwnerToTags owner ⟨a, member⟩).val) = owner.val a
    rw [dite_eq_left member]
    exact (owner.property.1 ⟨a, member⟩).symm
  · change (if member : core.survivors a then (⟨a, member⟩ : {a // core.survivors a})
      else (physicalCoreOwnerToTags owner ⟨a, member⟩).val) = owner.val a
    rw [dite_eq_right member]
    rfl

theorem physical_core_tags_owner_roundtrip {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    {core : PhysicalCoreDescriptor vertices h marks} (tags : PhysicalCorePositionTags core) :
    physicalCoreOwnerToTags (physicalCoreTagsToOwner tags) = tags := by
  classical
  funext a
  apply Subtype.ext
  change (if member : core.survivors a.val then (⟨a.val, member⟩ : {a // core.survivors a})
    else (tags ⟨a.val, member⟩).val) = (tags a).val
  rw [dite_eq_right a.property]

noncomputable def physicalCoreOwnerTagLabels {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) : LabelIso (PhysicalCoreOwner core) (PhysicalCorePositionTags core) where
  forward := physicalCoreOwnerToTags
  backward := physicalCoreTagsToOwner
  left_inverse := physical_core_owner_tags_roundtrip
  right_inverse := physical_core_tags_owner_roundtrip

noncomputable def physicalCoreOwnerCellLabels {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) (owner : PhysicalCoreOwner core) (q : core.state.carrier) :
    LabelIso (InflationPhysicalCell (physicalCoreOwnerFrame core owner) q)
      (Option {a : {a // ¬ core.survivors a} // (physicalCoreOwnerToTags owner a).val = q}) := by
  classical
  refine ⟨(fun a => if member : core.survivors a.val then none else some ⟨⟨a.val, member⟩, a.property⟩),
    (fun a => match a with | none => ⟨q.val, owner.property.1 q⟩ | some a => ⟨a.val.val, a.property⟩), ?_, ?_⟩
  · intro a
    by_cases member : core.survivors a.val
    · have same : (⟨a.val, member⟩ : {a // core.survivors a}) = q :=
        (owner.property.1 ⟨a.val, member⟩).symm.trans a.property
      apply Subtype.ext
      simpa only [dite_eq_left member] using (congrArg Subtype.val same).symm
    · rw [dite_eq_right member]
      rfl
  · intro a
    cases a with
    | none => exact dite_eq_left q.property
    | some a => rw [dite_eq_right a.val.property]

theorem physical_core_owner_cell_size {vertices : FiniteListing V} {h : V} {marks : V → Prop}
    (core : PhysicalCoreDescriptor vertices h marks) (owner : PhysicalCoreOwner core) (q : core.state.carrier) :
    (inflationPhysicalCellListing (physicalCoreOwnerFrame core owner) q).elements.length =
      1 + (tagFiberListing (physicalCoreAddedLabelListing core)
        (fun a => (physicalCoreOwnerToTags owner a).val) q).elements.length := by
  let labels := physicalCoreOwnerCellLabels core owner q
  have size := bijection_listing_length (inflationPhysicalCellListing (physicalCoreOwnerFrame core owner) q)
    (optionListing (tagFiberListing (physicalCoreAddedLabelListing core)
      (fun a => (physicalCoreOwnerToTags owner a).val) q))
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact size.trans ((option_listing_size _).trans (Nat.add_comm _ _))

end ReducibleFlow.Formal

