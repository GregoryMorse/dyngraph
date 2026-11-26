module
public import LevelMarkedDecorationGraft

@[expose] public section

/-! Canonical extraction maps the actual graph family to independent
decorations, including the absorbed return's complete local conditions. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {seeds : V → Prop} {ret : Option V}

variable (listing : FiniteListing V) (E : V → V → Prop) (spec : LevelMarkedFlatSpec E h seeds ret)

local notation "partition" => levelOrbitPartialPartition (seeds := seeds) (spec.strong h)
local notation "data" => levelOrbitFixedGraftData listing.elements listing.complete spec.strong spec.flat spec.marked
local notation "rootLabels" => levelOrbitPartialRootLabels (seeds := seeds) (spec.strong h)

theorem level_marked_graph_extracted_physical : LevelPartialPhysicalReturnSpec partition data ret := by
  intro r returned c member
  have proper := spec.properReturn r returned
  have physical := spec.physical r returned
  have seedNotReturn : ∀ s, seeds s → s ≠ r := by
    intro s seed same
    exact proper.2 (same ▸ seed)
  let x := (rootLabels).backward c
  let labels := levelOrbitFixedContentLabels spec.strong c
  let actualReturn := labels.backward (⟨r, member⟩ : LevelPartialFiber partition c)
  have cone : DominatorCone E h x.val r :=
    (level_orbit_partial_fiber_iff (spec.strong h) x).mp member
  have returnEdge : E r h := (physical.2 h).mpr rfl
  have oldFocus : levelOrbitSelectedFocus listing.elements listing.complete spec.strong spec.flat spec.marked x = none :=
    level_orbit_return_absorbed_focus_exit listing.elements listing.complete spec.strong spec.flat spec.marked x cone returnEdge
  refine ⟨?_, ?_, level_orbit_fixed_graft_old_content_spec listing.elements listing.complete spec.strong spec.flat spec.marked
    r proper.1 physical.1 seedNotReturn⟩
  · change Option.map (rootLabels).forward
      (levelOrbitSelectedFocus listing.elements listing.complete spec.strong spec.flat spec.marked x) = none
    rw [oldFocus, Option.map_none]
  · intro b
    have nonroot : actualReturn.val ≠ x.val :=
      Ne.symm (level_orbit_selected_cone_root_not_return proper.1 physical.1 seedNotReturn x)
    have original := level_cone_content_return_only_entry
      (level_orbit_selected_focus_spec listing.elements listing.complete spec.strong spec.flat spec.marked x)
      actualReturn nonroot (fun v notRoot edge => notRoot ((physical.2 v).mp edge)) returnEdge (labels.backward b)
    constructor
    · intro edge
      have same := original.mp edge
      have value : b.val = c.val := congrArg (fun a : LevelConeContentVertex E h x.val => a.val) same
      exact Subtype.ext value
    · intro same
      subst b
      exact original.mpr rfl

theorem level_marked_graph_decoration_spec : LevelMarkedDecorationSpec listing partition data seeds ret where
  seedNonroot := spec.seedNonroot
  properReturn := spec.properReturn
  roots := level_orbit_fixed_graft_roots listing.elements listing.complete spec.strong spec.flat spec.marked
  covered := fun _ seed => level_orbit_partial_seed_assigned listing.elements listing.complete
    (spec.strong h) spec.seedNonroot seed
  contents := level_orbit_fixed_graft_content_spec listing.elements listing.complete spec.strong spec.flat spec.marked
  assembly := by
    have checked := level_orbit_fixed_graft_assembly_spec listing.elements listing.complete spec.strong spec.flat spec.marked ret
      (fun r returned v notRoot edge => notRoot (((spec.physical r returned).2 v).mp edge))
    rw [level_orbit_fixed_return_flag spec.strong ret] at checked
    exact checked
  freeEscape := level_orbit_fixed_graft_free_escape_rule listing.elements listing.complete spec.strong spec.flat spec.marked listing ret
    (fun r returned => ⟨(spec.properReturn r returned).1, (spec.physical r returned).1,
      fun v notRoot edge => notRoot (((spec.physical r returned).2 v).mp edge)⟩)
  marked := level_orbit_fixed_graft_seed_valid listing.elements listing.complete spec.strong spec.flat spec.marked listing
  physical := level_marked_graph_extracted_physical listing E spec

noncomputable def levelMarkedGraphDecoration (graph : LevelMarkedFlatGraph V h seeds ret) :
    LevelMarkedDecoration listing h seeds ret :=
  ⟨levelOrbitPartialPartition (seeds := seeds) (graph.property.strong h),
    levelOrbitFixedGraftData listing.elements listing.complete graph.property.strong graph.property.flat graph.property.marked,
    level_marked_graph_decoration_spec listing graph.val graph.property⟩

end ReducibleFlow.Formal

