module
public import LevelPartialGraftValidity

@[expose] public section

/-! Actual cone focuses and marked-orbit maxima commute with graph label
isomorphisms. This transports canonical recovery to fixed original labels. -/
namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {W : Type v}

theorem iso_cone_focus_forward {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {h x e : V} (focus : ConeFocus E h x e) :
    ConeFocus F (iso.forward h) (iso.forward x) (iso.forward e) := by
  refine ⟨fun same => focus.1 (iso_injective iso same), ?_, ?_, ?_⟩
  · intro member
    exact focus.2.1 ((iso_dominates_iff iso).mpr member)
  · obtain ⟨a, member, edge⟩ := focus.2.2.1
    exact ⟨iso.forward a, (iso_dominates_iff iso).mp member, (iso.edge_iff a e).mp edge⟩
  · intro a b member outside edge
    have oldMember : DominatorCone E h x (iso.backward a) := by
      apply (iso_dominates_iff iso).mpr
      change Dominates F (iso.forward h) (iso.forward x) a at member
      simpa only [iso.right_inverse] using member
    have oldOutside : ¬ DominatorCone E h x (iso.backward b) := by
      intro hit
      have mapped := (iso_dominates_iff iso).mp hit
      simp only [iso.right_inverse] at mapped
      exact outside mapped
    have oldEdge := (iso.symm.edge_iff a b).mp edge
    have same := focus.2.2.2 (iso.backward a) (iso.backward b) oldMember oldOutside oldEdge
    have mapped := congrArg iso.forward same
    simpa only [iso.right_inverse] using mapped

theorem iso_cone_focus_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {h x e : V} :
    ConeFocus E h x e ↔ ConeFocus F (iso.forward h) (iso.forward x) (iso.forward e) := by
  refine ⟨iso_cone_focus_forward iso, ?_⟩
  intro focus
  have original := iso_cone_focus_forward iso.symm focus
  simpa only [GraphIso.symm, iso.left_inverse] using original

theorem iso_level_marked_orbit_forward {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {h x : V} {seeds : V → Prop} {marks : W → Prop}
    (seedMap : ∀ s, seeds s → marks (iso.forward s)) (orbit : LevelMarkedOrbit E h seeds x) :
    LevelMarkedOrbit F (iso.forward h) marks (iso.forward x) := by
  obtain ⟨nonroot, s, seed, path⟩ := orbit
  exact ⟨fun same => nonroot (iso_injective iso same), iso.forward s, seedMap s seed,
    reach_map iso.forward (fun _ _ step => iso_cone_focus_forward iso step) path⟩

theorem iso_level_marked_orbit_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {h x : V} {seeds : V → Prop} {marks : W → Prop}
    (seedMap : ∀ s, marks (iso.forward s) ↔ seeds s) :
    LevelMarkedOrbit E h seeds x ↔ LevelMarkedOrbit F (iso.forward h) marks (iso.forward x) := by
  refine ⟨iso_level_marked_orbit_forward iso (fun s => (seedMap s).mpr), ?_⟩
  intro orbit
  have inverseSeeds : ∀ s, marks s → seeds (iso.backward s) := by
    intro s seed
    apply (seedMap (iso.backward s)).mp
    simpa only [iso.right_inverse] using seed
  have original := iso_level_marked_orbit_forward iso.symm inverseSeeds orbit
  simpa only [GraphIso.symm, iso.left_inverse] using original

theorem iso_level_maximal_marked_orbit_iff {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) {h x : V} {seeds : V → Prop} {marks : W → Prop}
    (seedMap : ∀ s, marks (iso.forward s) ↔ seeds s) :
    LevelMaximalOrbitCone E h seeds x ↔
      LevelMaximalOrbitCone F (iso.forward h) marks (iso.forward x) := by
  constructor
  · intro selected
    refine ⟨(iso_level_marked_orbit_iff iso seedMap).mp selected.1, ?_⟩
    intro y orbit dominates
    have originalOrbit : LevelMarkedOrbit E h seeds (iso.backward y) := by
      apply (iso_level_marked_orbit_iff iso seedMap).mpr
      simpa only [iso.right_inverse] using orbit
    have originalDom : Dominates E h (iso.backward y) x := by
      apply (iso_dominates_iff iso).mpr
      simpa only [iso.right_inverse] using dominates
    have same := congrArg iso.forward (selected.2 (iso.backward y) originalOrbit originalDom)
    simpa only [iso.right_inverse] using same
  · intro selected
    refine ⟨(iso_level_marked_orbit_iff iso seedMap).mpr selected.1, ?_⟩
    intro y orbit dominates
    apply iso_injective iso
    exact selected.2 (iso.forward y) ((iso_level_marked_orbit_iff iso seedMap).mp orbit)
      ((iso_dominates_iff iso).mp dominates)

end ReducibleFlow.Formal

