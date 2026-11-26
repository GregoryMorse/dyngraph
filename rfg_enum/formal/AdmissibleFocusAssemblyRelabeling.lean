module
public import FocusMarkedShapeAssemblyCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

def transportAdmissibleFocusAssembly (labels : LabelIso C C) (first second : RootedFocusForest C)
    (carried : transportForest labels first = second) (allowed : C → Prop) (ret : Option F)
    (targetPortals : ∀ c, ¬ allowed c → FocusHasChild second c)
    (assembly : FixedFocusLevelAssembly first allowed ret) : FixedFocusLevelAssembly second allowed ret := by
  let moved := transportLevelAssemblyData labels assembly.val.val
  have focus : moved.focus = second.val := by
    funext c
    change Option.map labels.forward (assembly.val.val.focus (labels.backward c)) = second.val c
    rw [assembly.property]
    exact congrArg (fun tree => tree.val c) carried
  have portals : ∀ c, ¬ allowed c → ∃ a, moved.focus a = some c := by
    intro c forbidden
    obtain ⟨a, edge⟩ := targetPortals c forbidden
    exact ⟨a, by rw [focus]; exact edge⟩
  exact ⟨⟨moved, level_transport_spec labels assembly.val.val allowed allowed ret assembly.val.property portals⟩, focus⟩

def admissibleFocusAssemblyLabels (labels : LabelIso C C) (first second : RootedFocusForest C)
    (carried : transportForest labels first = second) (allowed : C → Prop) (ret : Option F)
    (sourcePortals : ∀ c, ¬ allowed c → FocusHasChild first c)
    (targetPortals : ∀ c, ¬ allowed c → FocusHasChild second c) :
    LabelIso (FixedFocusLevelAssembly first allowed ret) (FixedFocusLevelAssembly second allowed ret) where
  forward := transportAdmissibleFocusAssembly labels first second carried allowed ret targetPortals
  backward := transportAdmissibleFocusAssembly labels.symm second first
    (focus_transport_reverse labels first second carried) allowed ret sourcePortals
  left_inverse := fun assembly => Subtype.ext (Subtype.ext (level_transport_roundtrip labels assembly.val.val))
  right_inverse := fun assembly => Subtype.ext (Subtype.ext (level_transport_roundtrip labels.symm assembly.val.val))

theorem admissible_focus_transport_orbit_key (cones : FiniteListing C) (frees : FiniteListing F)
    (labels : LabelIso C C) (first second : RootedFocusForest C)
    (carried : transportForest labels first = second) (allowed : C → Prop) (ret : Option F)
    (targetPortals : ∀ c, ¬ allowed c → FocusHasChild second c)
    (sameUp : ∀ c, FocusIsUp first c ↔ FocusIsUp second c)
    (assembly : FixedFocusLevelAssembly first allowed ret) :
    levelAssemblyOrbitKey cones frees
      (transportAdmissibleFocusAssembly labels first second carried allowed ret targetPortals assembly).val.val ret =
        levelAssemblyOrbitKey cones frees assembly.val.val ret := by
  apply level_assembly_orbit_key_ext
  · funext c
    apply propext
    change (transportAdmissibleFocusAssembly labels first second carried allowed ret targetPortals assembly).val.val.focus c = none ↔
      assembly.val.val.focus c = none
    rw [(transportAdmissibleFocusAssembly labels first second carried allowed ret targetPortals assembly).property,
      assembly.property]
    exact (sameUp c).symm
  · exact level_transport_direct_count cones cones frees labels assembly.val.val
  · cases ret with
    | none => rfl
    | some r => exact level_transport_return_indegree frees labels assembly.val.val r
  · cases ret <;> rfl

/-- Literal targeted sets may differ. The family sum is nevertheless
unchanged when both pass the portal filter and UP is fixed. -/
theorem admissible_focus_level_mass_relabel (cones : FiniteListing C) (frees : FiniteListing F)
    (labels : LabelIso C C) (first second : RootedFocusForest C)
    (carried : transportForest labels first = second) (allowed : C → Prop) (ret : Option F)
    (sourcePortals : ∀ c, ¬ allowed c → FocusHasChild first c)
    (targetPortals : ∀ c, ¬ allowed c → FocusHasChild second c)
    (sameUp : ∀ c, FocusIsUp first c ↔ FocusIsUp second c)
    (weight : LevelAssemblyOrbitKey C → Nat) :
    fixedFocusLevelKeyMass cones frees first allowed ret weight =
      fixedFocusLevelKeyMass cones frees second allowed ret weight := by
  apply weighted_sum_relabel _ _
    (admissibleFocusAssemblyLabels labels first second carried allowed ret sourcePortals targetPortals)
  intro assembly
  change weight (levelAssemblyOrbitKey cones frees assembly.val.val ret) *
    levelAssemblyEscapeMultiplicity cones frees assembly.val.val ret =
      weight (levelAssemblyOrbitKey cones frees
        (transportAdmissibleFocusAssembly labels first second carried allowed ret targetPortals assembly).val.val ret) *
      levelAssemblyEscapeMultiplicity cones frees
        (transportAdmissibleFocusAssembly labels first second carried allowed ret targetPortals assembly).val.val ret
  rw [admissible_focus_transport_orbit_key cones frees labels first second carried allowed ret targetPortals sameUp]
  change _ * levelAssemblyEscapeMultiplicity cones frees assembly.val.val ret =
    _ * levelAssemblyEscapeMultiplicity cones frees (transportLevelAssemblyData labels assembly.val.val) ret
  unfold levelAssemblyEscapeMultiplicity
  rw [level_transport_escape_multiplicity cones cones frees labels assembly.val.val ret]

theorem admissible_focus_level_mass_natural (cones : FiniteListing C) (frees : FiniteListing F)
    (labels : LabelIso C C) (first second : RootedFocusForest C)
    (carried : transportForest labels first = second) (allowed : C → Prop) (ret : Option F)
    (sourcePortals : ∀ c, ¬ allowed c → FocusHasChild first c)
    (targetPortals : ∀ c, ¬ allowed c → FocusHasChild second c)
    (sourceWeight targetWeight : LevelAssemblyOrbitKey C → Nat)
    (natural : ∀ key, sourceWeight key = targetWeight (transportLevelAssemblyOrbitKey labels key)) :
    fixedFocusLevelKeyMass cones frees first allowed ret sourceWeight =
      fixedFocusLevelKeyMass cones frees second allowed ret targetWeight := by
  apply weighted_sum_relabel _ _
    (admissibleFocusAssemblyLabels labels first second carried allowed ret sourcePortals targetPortals)
  intro assembly
  change sourceWeight (levelAssemblyOrbitKey cones frees assembly.val.val ret) *
    levelAssemblyEscapeMultiplicity cones frees assembly.val.val ret =
      targetWeight (levelAssemblyOrbitKey cones frees (transportLevelAssemblyData labels assembly.val.val) ret) *
        levelAssemblyEscapeMultiplicity cones frees (transportLevelAssemblyData labels assembly.val.val) ret
  rw [level_transport_orbit_key_natural, ← natural]
  unfold levelAssemblyEscapeMultiplicity
  rw [level_transport_escape_multiplicity cones cones frees labels assembly.val.val ret]

end ReducibleFlow.Formal

