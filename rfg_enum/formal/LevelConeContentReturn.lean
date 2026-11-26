module
public import LevelConeContentValidity

@[expose] public section

/-! An absorbed physical return remains the actual return vertex in the
recursive content: it targets that content's entry, and deleting it leaves
a strong old graph. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem level_cone_content_projection_ne_return {E : V → V → Prop} {h x v : V}
    (r : LevelConeContentVertex E h x) (nonroot : r.val ≠ x) (different : v ≠ r.val) :
    levelConeContentProjection E h x v ≠ r := by
  classical
  by_cases member : DominatorCone E h x v
  · rw [level_cone_content_projection_inside ⟨v, member⟩]
    intro same
    exact different (congrArg Subtype.val same)
  · rw [level_cone_content_projection_outside member]
    intro same
    exact nonroot (congrArg Subtype.val same).symm

theorem level_cone_content_without_return_strong {E : V → V → Prop} {h x e : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    (r : LevelConeContentVertex E h x) (nonroot : r.val ≠ x)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r.val))) :
    Strong (inducedRelation (levelConeContentRelation E h x e) (fun v => v ≠ r)) := by
  intro a b
  have actualA : a.val.val ≠ r.val := fun same => a.property (Subtype.ext same)
  have actualB : b.val.val ≠ r.val := fun same => b.property (Subtype.ext same)
  have original := (reach_induced_iff (⟨a.val.val, actualA⟩ : {v : V // v ≠ r.val})
    ⟨b.val.val, actualB⟩).mp (oldStrong ⟨a.val.val, actualA⟩ ⟨b.val.val, actualB⟩)
  have projected : Reach (inside (levelConeContentRelation E h x e) (fun v => v ≠ r))
      (levelConeContentProjection E h x a.val.val) (levelConeContentProjection E h x b.val.val) := by
    apply reach_map_skipping (levelConeContentProjection E h x) ?_ original
    intro p q edge
    rcases level_cone_content_projection_edge strong flat focus edge.2.2 with same | arc
    · exact Or.inl same
    · exact Or.inr ⟨level_cone_content_projection_ne_return r nonroot edge.1,
        level_cone_content_projection_ne_return r nonroot edge.2.1, arc⟩
  apply (reach_induced_iff a b).mpr
  simpa only [level_cone_content_projection_inside] using projected

theorem level_cone_content_return_only_entry {E : V → V → Prop} {h x e : V}
    (focus : ConeFocus E h x e) (r : LevelConeContentVertex E h x) (nonroot : r.val ≠ x)
    (returnOnlyRoot : ∀ v, v ≠ h → ¬ E r.val v) (returnEdge : E r.val h)
    (b : LevelConeContentVertex E h x) :
    levelConeContentRelation E h x e r b ↔ b = levelConeContentRoot E h x := by
  constructor
  · rintro (original | escape)
    · exact False.elim (returnOnlyRoot b.val (level_cone_content_vertex_nonroot focus.1 b) original.2)
    · exact Subtype.ext escape.1
  · intro same
    subst b
    apply (level_cone_content_root_edge_iff r).mpr
    have target : h = e := focus.2.2.2 r.val h r.property
      (dominator_cone_excludes_root focus.1) returnEdge
    exact ⟨nonroot, target ▸ returnEdge⟩

theorem level_orbit_selected_cone_root_not_return {E : V → V → Prop} {h r : V}
    {seeds : V → Prop} (rootSurvives : h ≠ r)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r)))
    (seedNotReturn : ∀ s, seeds s → s ≠ r) (x : LevelOrbitConeRoot E h seeds) : x.val ≠ r := by
  intro same
  apply level_orbit_return_not_selected rootSurvives oldStrong seedNotReturn
  simpa only [same] using x.property

variable (vertices : List V) (complete : ∀ v, v ∈ vertices)
  {E : V → V → Prop} {h : V} {seeds : V → Prop}
  (strong : Strong E) (flat : Acyclic (deleteVertex E h))
  (seedValid : ∀ s, seeds s → T1T2Collapse E s)

local notation "content" => levelOrbitConeContentRelation vertices complete strong flat seedValid

theorem level_orbit_cone_content_return_only_entry (x : LevelOrbitConeRoot E h seeds)
    (r : LevelConeContentVertex E h x.val) (rootSurvives : h ≠ r.val)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r.val)))
    (seedNotReturn : ∀ s, seeds s → s ≠ r.val)
    (returnOnlyRoot : ∀ v, v ≠ h → ¬ E r.val v) (returnEdge : E r.val h)
    (b : LevelConeContentVertex E h x.val) :
    content x r b ↔ b = levelConeContentRoot E h x.val :=
  level_cone_content_return_only_entry
    (level_orbit_selected_focus_spec vertices complete strong flat seedValid x) r
    (Ne.symm (level_orbit_selected_cone_root_not_return rootSurvives oldStrong seedNotReturn x))
    returnOnlyRoot returnEdge b

theorem level_orbit_cone_content_without_return_strong (x : LevelOrbitConeRoot E h seeds)
    (r : LevelConeContentVertex E h x.val) (rootSurvives : h ≠ r.val)
    (oldStrong : Strong (inducedRelation E (fun v => v ≠ r.val)))
    (seedNotReturn : ∀ s, seeds s → s ≠ r.val) :
    Strong (inducedRelation (content x) (fun v => v ≠ r)) :=
  level_cone_content_without_return_strong strong flat
    (level_orbit_selected_focus_spec vertices complete strong flat seedValid x) r
    (Ne.symm (level_orbit_selected_cone_root_not_return rootSurvives oldStrong seedNotReturn x)) oldStrong

end ReducibleFlow.Formal

