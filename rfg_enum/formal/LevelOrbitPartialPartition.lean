module
public import LevelPartialPartition
public import LevelOrbitGraftMarkedLabels

@[expose] public section

/-! The actual marked-orbit decomposition determines a partial pointed
partition on the fixed original labels, with exact roots/fibers/frees. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def levelOrbitPartialOwner (E : V → V → Prop) (h : V) (seeds : V → Prop) (v : V) : Option V :=
  match levelOrbitAssemblyCollapse E h seeds v with
  | some (.inl x) => some x.val
  | _ => none

theorem level_orbit_partial_owner_cone_iff {E : V → V → Prop} {h v c : V} {seeds : V → Prop}
    (flow : Flow E h) : levelOrbitPartialOwner E h seeds v = some c ↔
      ∃ x : LevelOrbitConeRoot E h seeds, x.val = c ∧ DominatorCone E h x.val v := by
  constructor
  · intro owned
    have fiber := level_orbit_assembly_collapse_fiber E h seeds v
    cases image : levelOrbitAssemblyCollapse E h seeds v with
    | none => simp only [levelOrbitPartialOwner, image, reduceCtorEq] at owned
    | some node =>
        cases node with
        | inr f => simp only [levelOrbitPartialOwner, image, reduceCtorEq] at owned
        | inl x =>
            have same : x.val = c := by
              simpa only [levelOrbitPartialOwner, image, Option.some.injEq] using owned
            refine ⟨x, same, ?_⟩
            simpa only [image, LevelOrbitAssemblyFiber] using fiber
  · rintro ⟨x, same, member⟩
    rw [levelOrbitPartialOwner, level_orbit_assembly_collapse_cone flow x member]
    exact congrArg some same

theorem level_orbit_partial_owner_root (E : V → V → Prop) (h : V) (seeds : V → Prop) :
    levelOrbitPartialOwner E h seeds h = none := by
  rw [levelOrbitPartialOwner, level_orbit_assembly_collapse_root]

theorem level_orbit_partial_owner_free {E : V → V → Prop} {h : V} {seeds : V → Prop}
    (f : LevelOrbitFreeLabel E h seeds) : levelOrbitPartialOwner E h seeds f.val = none := by
  rw [levelOrbitPartialOwner, level_orbit_assembly_collapse_free f]

theorem level_orbit_partial_owner_none_iff {E : V → V → Prop} {h v : V} {seeds : V → Prop} :
    levelOrbitPartialOwner E h seeds v = none ↔ v = h ∨ LevelOrbitFree E h seeds v := by
  constructor
  · intro unowned
    have fiber := level_orbit_assembly_collapse_fiber E h seeds v
    cases image : levelOrbitAssemblyCollapse E h seeds v with
    | none => exact Or.inl (level_orbit_assembly_collapse_none_iff.mp image)
    | some node =>
        cases node with
        | inl x => simp only [levelOrbitPartialOwner, image, reduceCtorEq] at unowned
        | inr f =>
            have same : v = f.val := by simpa only [image, LevelOrbitAssemblyFiber] using fiber
            exact Or.inr (same.symm ▸ f.property)
  · rintro (same | free)
    · subst v
      exact level_orbit_partial_owner_root E h seeds
    · exact level_orbit_partial_owner_free ⟨v, free⟩

theorem level_orbit_partial_owner_assigned {E : V → V → Prop} {h : V} {seeds : V → Prop}
    (flow : Flow E h) (v c : V) (owned : levelOrbitPartialOwner E h seeds v = some c) :
    c ≠ h ∧ levelOrbitPartialOwner E h seeds c = some c := by
  obtain ⟨x, same, _⟩ := (level_orbit_partial_owner_cone_iff flow).mp owned
  refine ⟨same ▸ x.property.1.1, ?_⟩
  apply (level_orbit_partial_owner_cone_iff flow).mpr
  exact ⟨x, same, same ▸ dominator_cone_self E h x.val⟩

noncomputable def levelOrbitPartialPartition {E : V → V → Prop} {h : V} {seeds : V → Prop}
    (flow : Flow E h) : LevelPartialPartition V h where
  owner := levelOrbitPartialOwner E h seeds
  entry := level_orbit_partial_owner_root E h seeds
  assigned := level_orbit_partial_owner_assigned flow

theorem level_orbit_partial_root_iff {E : V → V → Prop} {h c : V} {seeds : V → Prop}
    (flow : Flow E h) : (levelOrbitPartialPartition (seeds := seeds) flow).owner c = some c ↔
      LevelMaximalOrbitCone E h seeds c := by
  constructor
  · intro owned
    obtain ⟨x, same, _⟩ := (level_orbit_partial_owner_cone_iff flow).mp owned
    exact same ▸ x.property
  · intro selected
    exact (level_orbit_partial_owner_cone_iff flow).mpr
      ⟨⟨c, selected⟩, rfl, dominator_cone_self E h c⟩

theorem level_orbit_partial_fiber_iff {E : V → V → Prop} {h v : V} {seeds : V → Prop}
    (flow : Flow E h) (x : LevelOrbitConeRoot E h seeds) :
    (levelOrbitPartialPartition (seeds := seeds) flow).owner v = some x.val ↔ DominatorCone E h x.val v := by
  constructor
  · intro owned
    obtain ⟨y, same, member⟩ := (level_orbit_partial_owner_cone_iff flow).mp owned
    exact same ▸ member
  · intro member
    exact (level_orbit_partial_owner_cone_iff flow).mpr ⟨x, rfl, member⟩

theorem level_orbit_partial_free_iff {E : V → V → Prop} {h v : V} {seeds : V → Prop}
    (flow : Flow E h) :
    (v ≠ h ∧ (levelOrbitPartialPartition (seeds := seeds) flow).owner v = none) ↔ LevelOrbitFree E h seeds v := by
  constructor
  · rintro ⟨nonroot, unowned⟩
    rcases level_orbit_partial_owner_none_iff.mp unowned with same | free
    · exact False.elim (nonroot same)
    · exact free
  · intro free
    exact ⟨free.1, level_orbit_partial_owner_free ⟨v, free⟩⟩

theorem level_orbit_partial_seed_assigned (vertices : List V) (complete : ∀ v, v ∈ vertices)
    {E : V → V → Prop} {h : V} {seeds : V → Prop} (flow : Flow E h)
    (seedNonroot : ∀ s, seeds s → s ≠ h) {v : V} (seed : seeds v) :
    (levelOrbitPartialPartition (seeds := seeds) flow).owner v ≠ none := by
  obtain ⟨x, selected, member⟩ := level_orbit_seed_covered vertices complete flow seedNonroot seed
  have assigned := (level_orbit_partial_owner_cone_iff flow).mpr ⟨⟨x, selected⟩, rfl, member⟩
  intro unowned
  have impossible := unowned.symm.trans assigned
  cases impossible

noncomputable def levelOrbitPartialRootLabels {E : V → V → Prop} {h : V} {seeds : V → Prop}
    (flow : Flow E h) : LabelIso (LevelOrbitConeRoot E h seeds) (LevelPartialRoot (levelOrbitPartialPartition (seeds := seeds) flow)) where
  forward := fun x => ⟨x.val, (level_orbit_partial_root_iff flow).mpr x.property⟩
  backward := fun c => ⟨c.val, (level_orbit_partial_root_iff flow).mp c.property⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext rfl

noncomputable def levelOrbitPartialContentLabels {E : V → V → Prop} {h : V} {seeds : V → Prop}
    (flow : Flow E h) (x : LevelOrbitConeRoot E h seeds) :
    LabelIso (LevelConeContentVertex E h x.val)
      (LevelPartialFiber (levelOrbitPartialPartition (seeds := seeds) flow) ((levelOrbitPartialRootLabels (seeds := seeds) flow).forward x)) where
  forward := fun a => ⟨a.val, (level_orbit_partial_fiber_iff flow x).mpr a.property⟩
  backward := fun a => ⟨a.val, (level_orbit_partial_fiber_iff flow x).mp a.property⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext rfl

noncomputable def levelOrbitPartialFreeLabels {E : V → V → Prop} {h : V} {seeds : V → Prop}
    (flow : Flow E h) : LabelIso (LevelOrbitFreeLabel E h seeds) (LevelPartialFree (levelOrbitPartialPartition (seeds := seeds) flow)) where
  forward := fun f => ⟨f.val, (level_orbit_partial_free_iff flow).mpr f.property⟩
  backward := fun f => ⟨f.val, (level_orbit_partial_free_iff flow).mp f.property⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext rfl

end ReducibleFlow.Formal

