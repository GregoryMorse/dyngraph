module
public import LevelAssemblyKeyRelabeling
public import FocusForestRelabelingLaws

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

abbrev FixedFocusLevelAssembly (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :=
  {assembly : LevelAssembly C F allowed ret // assembly.val.focus = forest.val}

noncomputable def fixedFocusLevelAssemblyListing (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :
    FiniteListing (FixedFocusLevelAssembly forest allowed ret) :=
  subtypeListing (levelAssemblyListing cones frees allowed ret) (fun assembly => assembly.val.focus = forest.val)

def transportFixedFocusLevelAssembly (labels : LabelIso C C) (first second : RootedFocusForest C)
    (carried : transportForest labels first = second) (allowed : C → Prop) (ret : Option F)
    (sameTargeted : ∀ c, FocusHasChild first c ↔ FocusHasChild second c)
    (assembly : FixedFocusLevelAssembly first allowed ret) : FixedFocusLevelAssembly second allowed ret := by
  let moved := transportLevelAssemblyData labels assembly.val.val
  have focus : moved.focus = second.val := by
    funext c
    change Option.map labels.forward (assembly.val.val.focus (labels.backward c)) = second.val c
    rw [assembly.property]
    exact congrArg (fun tree => tree.val c) carried
  have portals : ∀ c, ¬ allowed c → ∃ a, moved.focus a = some c := by
    intro c forbidden
    obtain ⟨a, edge⟩ := assembly.val.property.2.2.2.1 c forbidden
    have oldChild : FocusHasChild first c := by
      refine ⟨a, ?_⟩
      change first.val a = some c
      rw [← assembly.property]
      exact edge
    obtain ⟨b, target⟩ := (sameTargeted c).mp oldChild
    refine ⟨b, ?_⟩
    rw [focus]
    exact target
  exact ⟨⟨moved, level_transport_spec labels assembly.val.val allowed allowed ret assembly.val.property portals⟩, focus⟩

theorem focus_transport_reverse (labels : LabelIso C C) (first second : RootedFocusForest C)
    (carried : transportForest labels first = second) : transportForest labels.symm second = first := by
  rw [← carried, transport_forest_roundtrip]

def fixedFocusLevelAssemblyLabels (labels : LabelIso C C) (first second : RootedFocusForest C)
    (carried : transportForest labels first = second) (allowed : C → Prop) (ret : Option F)
    (sameTargeted : ∀ c, FocusHasChild first c ↔ FocusHasChild second c) :
    LabelIso (FixedFocusLevelAssembly first allowed ret) (FixedFocusLevelAssembly second allowed ret) where
  forward := transportFixedFocusLevelAssembly labels first second carried allowed ret sameTargeted
  backward := transportFixedFocusLevelAssembly labels.symm second first
    (focus_transport_reverse labels first second carried) allowed ret (fun c => (sameTargeted c).symm)
  left_inverse := fun assembly => Subtype.ext (Subtype.ext (level_transport_roundtrip labels assembly.val.val))
  right_inverse := fun assembly => Subtype.ext (Subtype.ext (level_transport_roundtrip labels.symm assembly.val.val))

/-- UP is retained as an actual labeled set, not merely as its size. -/
structure LevelAssemblyOrbitKey (C : Type u) where
  up : C → Prop
  directSize : Nat
  returnIndegree : Nat
  returnDirect : Bool

open Classical

noncomputable def levelAssemblyOrbitKey (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : LevelAssemblyOrbitKey C where
  up := fun c => data.focus c = none
  directSize := selectionSize (sumListing cones frees).elements data.direct
  returnIndegree := match ret with
    | none => 0
    | some r => selectionSize frees.elements (fun f => data.freeEdges f (.inr r))
  returnDirect := match ret with
    | none => false
    | some r => decide (data.direct (.inr r))

theorem level_assembly_orbit_key_ext {first second : LevelAssemblyOrbitKey C}
    (up : first.up = second.up) (direct : first.directSize = second.directSize)
    (indegree : first.returnIndegree = second.returnIndegree)
    (returnDirect : first.returnDirect = second.returnDirect) : first = second := by
  cases first
  cases second
  cases up
  cases direct
  cases indegree
  cases returnDirect
  rfl

theorem fixed_focus_transport_orbit_key (cones : FiniteListing C) (frees : FiniteListing F)
    (labels : LabelIso C C) (first second : RootedFocusForest C)
    (carried : transportForest labels first = second) (allowed : C → Prop) (ret : Option F)
    (sameTargeted : ∀ c, FocusHasChild first c ↔ FocusHasChild second c)
    (sameUp : ∀ c, FocusIsUp first c ↔ FocusIsUp second c)
    (assembly : FixedFocusLevelAssembly first allowed ret) :
    levelAssemblyOrbitKey cones frees
      (transportFixedFocusLevelAssembly labels first second carried allowed ret sameTargeted assembly).val.val ret =
        levelAssemblyOrbitKey cones frees assembly.val.val ret := by
  apply level_assembly_orbit_key_ext
  · funext c
    apply propext
    change (transportFixedFocusLevelAssembly labels first second carried allowed ret sameTargeted assembly).val.val.focus c = none ↔
      assembly.val.val.focus c = none
    rw [(transportFixedFocusLevelAssembly labels first second carried allowed ret sameTargeted assembly).property,
      assembly.property]
    exact (sameUp c).symm
  · exact level_transport_direct_count cones cones frees labels assembly.val.val
  · cases ret with
    | none => rfl
    | some r => exact level_transport_return_indegree frees labels assembly.val.val r
  · cases ret <;> rfl

noncomputable def levelAssemblyEscapeMultiplicity (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : Nat :=
  2 ^ selectionSize frees.elements (fun f => levelNonReturnDegree cones frees data ret f ≠ 0)

def transportLevelAssemblyOrbitKey (labels : LabelIso C C) (key : LevelAssemblyOrbitKey C) : LevelAssemblyOrbitKey C where
  up := fun c => key.up (labels.backward c)
  directSize := key.directSize
  returnIndegree := key.returnIndegree
  returnDirect := key.returnDirect

/-- No fixed-UP premise is needed for naturality: the exit-set key
is carried along the labeling and every scalar key is unchanged. -/
theorem level_transport_orbit_key_natural (cones : FiniteListing C) (frees : FiniteListing F)
    (labels : LabelIso C C) (data : LevelAssemblyData C F) (ret : Option F) :
    levelAssemblyOrbitKey cones frees (transportLevelAssemblyData labels data) ret =
      transportLevelAssemblyOrbitKey labels (levelAssemblyOrbitKey cones frees data ret) := by
  apply level_assembly_orbit_key_ext
  · funext c
    apply propext
    change Option.map labels.forward (data.focus (labels.backward c)) = none ↔ data.focus (labels.backward c) = none
    cases data.focus (labels.backward c) <;> simp
  · exact level_transport_direct_count cones cones frees labels data
  · cases ret with
    | none => rfl
    | some r => exact level_transport_return_indegree frees labels data r
  · cases ret <;> rfl

/-- The mass is the actual family sum with the exact free-exit-bit
multiplicity; arbitrary key weights include every keyed coefficient. -/
noncomputable def fixedFocusLevelKeyMass (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyOrbitKey C → Nat) : Nat :=
  ((fixedFocusLevelAssemblyListing cones frees forest allowed ret).elements.map (fun assembly =>
    weight (levelAssemblyOrbitKey cones frees assembly.val.val ret) *
      levelAssemblyEscapeMultiplicity cones frees assembly.val.val ret)).sum

theorem fixed_focus_level_key_mass_relabel (cones : FiniteListing C) (frees : FiniteListing F)
    (labels : LabelIso C C) (first second : RootedFocusForest C)
    (carried : transportForest labels first = second) (allowed : C → Prop) (ret : Option F)
    (sameTargeted : ∀ c, FocusHasChild first c ↔ FocusHasChild second c)
    (sameUp : ∀ c, FocusIsUp first c ↔ FocusIsUp second c)
    (weight : LevelAssemblyOrbitKey C → Nat) :
    fixedFocusLevelKeyMass cones frees first allowed ret weight =
      fixedFocusLevelKeyMass cones frees second allowed ret weight := by
  apply weighted_sum_relabel _ _
    (fixedFocusLevelAssemblyLabels labels first second carried allowed ret sameTargeted)
  intro assembly
  change weight (levelAssemblyOrbitKey cones frees assembly.val.val ret) *
    levelAssemblyEscapeMultiplicity cones frees assembly.val.val ret =
      weight (levelAssemblyOrbitKey cones frees
        (transportFixedFocusLevelAssembly labels first second carried allowed ret sameTargeted assembly).val.val ret) *
      levelAssemblyEscapeMultiplicity cones frees
        (transportFixedFocusLevelAssembly labels first second carried allowed ret sameTargeted assembly).val.val ret
  rw [fixed_focus_transport_orbit_key cones frees labels first second carried allowed ret sameTargeted sameUp]
  change _ * levelAssemblyEscapeMultiplicity cones frees assembly.val.val ret =
    _ * levelAssemblyEscapeMultiplicity cones frees (transportLevelAssemblyData labels assembly.val.val) ret
  unfold levelAssemblyEscapeMultiplicity
  rw [level_transport_escape_multiplicity cones cones frees labels assembly.val.val ret]

end ReducibleFlow.Formal

