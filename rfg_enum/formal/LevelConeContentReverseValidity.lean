module
public import LevelConeContentReversePaths
public import LevelConeContentValidity
public import SinkHop

@[expose] public section

/-! Normalized marked-root validity returns to the actual cone when its
entry is valid. Cycle images are strong sets, including singleton images. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem level_cone_content_cycle_focus_member {E : V → V → Prop} {h x e a : V}
    {xs : List V} (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    (cycle : SimpleCycle E a xs) (meets : ∃ v, v ∈ xs ∧ DominatorCone E h x v) : e ∈ xs := by
  obtain ⟨v, hit, member⟩ := meets
  have oldRoot := flat_cycle_contains_root flat cycle
  have outsideRoot : ¬ DominatorCone E h x h := dominator_cone_excludes_root focus.1
  obtain ⟨p, q, notOutside, outside, edge, _⟩ := first_entry
    (S := fun w => ¬ DominatorCone E h x w)
    (cycle_vertices_strong cycle v h hit oldRoot) (fun bad => bad member) outsideRoot
  have source : DominatorCone E h x p := Classical.byContradiction notOutside
  have same := focus.2.2.2 p q source outside edge.2.2
  exact same ▸ edge.2.1

theorem level_cone_content_hu_backward_nonroot (listing : FiniteListing V)
    {E : V → V → Prop} {h x e : V} (strong : Strong E)
    (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    (atFocus : T1T2Collapse E e) (r : LevelConeContentVertex E h x) (nonroot : r.val ≠ x)
    (valid : T1T2Collapse (levelConeContentRelation E h x e) r) : HUreducible E r.val := by
  classical
  apply cycle_headers_hu
  intro a xs cycle
  by_cases meets : ∃ v, v ∈ xs ∧ DominatorCone E h x v
  · let image := imageSet (levelConeContentProjection E h x) (fun v => v ∈ xs)
    have nonempty : ∃ v, image v :=
      ⟨levelConeContentProjection E h x a, a,
        walk_start_mem_of_nonempty cycle.walk cycle.nonempty, rfl⟩
    have imageStrong := strong_image (levelConeContentProjection E h x)
      (fun _ _ edge => level_cone_content_projection_edge strong flat focus edge)
      (cycle_vertices_strong cycle)
    obtain ⟨d, member, _, dominates⟩ := reducible_strong_set_header
      (levelConeContentListing listing E h x).elements
      (levelConeContentListing listing E h x).complete valid nonempty imageStrong
    by_cases entry : d.val = x
    · have same : d = levelConeContentRoot E h x := Subtype.ext entry
      refine ⟨e, level_cone_content_cycle_focus_member flat focus cycle meets, ?_⟩
      intro w hit
      by_cases insideCone : DominatorCone E h x w
      · have actualDom := dominates (levelConeContentProjection E h x w) ⟨w, hit, rfl⟩
        rw [same, level_cone_content_projection_inside ⟨w, insideCone⟩] at actualDom
        exact level_cone_content_root_dominates_focus_lift strong flat focus r
          ⟨w, insideCone⟩ nonroot actualDom
      · exact sink_exit_dominates r.property insideCone focus.2.2.2
    · obtain ⟨v, hit, projected⟩ := member
      have same := level_cone_content_projection_nonroot_preimage d entry projected
      refine ⟨d.val, same ▸ hit, ?_⟩
      intro w hit
      exact level_cone_content_nonroot_dominates_lift strong flat focus r d entry
        (dominates (levelConeContentProjection E h x w) ⟨w, hit, rfl⟩)
  · obtain ⟨d, member, dominates⟩ := hu_has_cycle_headers (collapse_hu atFocus) a xs cycle
    refine ⟨d, member, ?_⟩
    intro w hit
    have outside : ¬ DominatorCone E h x w := fun member => meets ⟨w, hit, member⟩
    exact dominates_after_gate (sink_exit_dominates r.property outside focus.2.2.2)
      (dominates w hit)

theorem level_cone_content_valid_backward (listing : FiniteListing V)
    {E : V → V → Prop} {h x e : V} (strong : Strong E)
    (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    (atEntry : T1T2Collapse E x) (r : LevelConeContentVertex E h x)
    (valid : T1T2Collapse (levelConeContentRelation E h x e) r) : T1T2Collapse E r.val := by
  classical
  by_cases entry : r.val = x
  · exact entry.symm ▸ atEntry
  · obtain ⟨f, actualFocus, atFocus⟩ := valid_header_has_valid_focus listing.elements
      listing.complete strong flat focus.1 atEntry
    have same := cone_focus_unique actualFocus focus
    have focusValid : T1T2Collapse E e := same ▸ atFocus
    exact (finite_collapse_iff_hu listing.elements listing.complete (strong r.val)).mpr
      (level_cone_content_hu_backward_nonroot listing strong flat focus focusValid r entry valid)

theorem level_cone_content_valid_iff (listing : FiniteListing V)
    {E : V → V → Prop} {h x e : V} (strong : Strong E)
    (flat : Acyclic (deleteVertex E h)) (focus : ConeFocus E h x e)
    (atEntry : T1T2Collapse E x) (r : LevelConeContentVertex E h x) :
    T1T2Collapse (levelConeContentRelation E h x e) r ↔ T1T2Collapse E r.val :=
  ⟨level_cone_content_valid_backward listing strong flat focus atEntry r,
    level_cone_content_valid_forward listing strong flat focus r⟩

end ReducibleFlow.Formal

