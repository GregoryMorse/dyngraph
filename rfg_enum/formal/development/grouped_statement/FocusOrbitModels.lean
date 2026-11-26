module
public import FocusRefinedOrbitCompression
public import PopulationSums

/-! Rooted focus shapes, actual automorphisms and physical assembly sums.
No assembly counter or coefficient table is supplied as an input. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u v

/-- Actual parent-preserving permutations of the nonroot labels; extending
by a fixed external exit gives precisely the rooted-tree automorphisms. -/
abbrev FocusAutomorphisms {C : Type u} (shape : RootedFocusForest C) :=
  {labels : LabelIso C C // FocusForestAutomorphism shape labels}

/-- Four color factorials divided by the actual rooted-shape automorphism
order. The colors are parent-is-exit and nonempty-child, not branching. -/
def focusMultiplicity {C : Type u} (shape : RootedFocusForest C) : Nat :=
  populationProduct (fun color : Bool × Bool =>
    (Nat.card {c // focusChartTag shape c = color}).factorial) / Nat.card (FocusAutomorphisms shape)

theorem focus_forests_finite {C : Type u} (cones : FiniteListing C) : Finite (RootedFocusForest C) := by
  let listing := forestListing cones
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

theorem focus_images_finite {C : Type u} (cones : FiniteListing C) :
    Finite (FiniteTagImage (@focusOrbitTag C)) := by
  let listing := finiteTagImageListing (forestListing cones) (@focusOrbitTag C)
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

theorem focus_assemblies_finite {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :
    Finite (FixedFocusEscapeAssembly cones frees forest allowed ret) := by
  let listing := fixedFocusEscapeAssemblyListing cones frees forest allowed ret
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

theorem focus_shape_finite {C : Type u} (cones : FiniteListing C)
    (shape : RootedFocusForest C) (tag : C → Bool × Bool) : Finite (FocusMarkedShapeFamily shape tag) := by
  let listing := focusMarkedShapeListing cones shape tag
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

theorem focus_portals_finite {C : Type u} (cones : FiniteListing C)
    (up portals : C → Prop) (inside outside : Nat) : Finite (PortalTargetSet cones up portals inside outside) := by
  let listing := portalTargetSetListing cones up portals inside outside
  letI := Fintype.ofList listing.elements listing.complete
  infer_instance

/-- The physical observation, with both optional-return branches explicit.
Option.elim avoids depending on a compiler-shared project match helper. -/
def focusAssemblyKey {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : LevelAssemblyOrbitKey C where
  up := fun c => data.focus c = none
  directSize := selectionSize (sumListing cones frees).elements data.direct
  returnIndegree := ret.elim 0 (fun r => selectionSize frees.elements (fun f => data.freeEdges f (.inr r)))
  returnDirect := ret.elim false (fun r => decide (data.direct (.inr r)))

/-- Full physical degree and return-shot coordinates in the fixed free-label
order. Any multiset observation may be applied without losing multiplicity. -/
def focusFreeProfile {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) : List (Nat × Bool) :=
  frees.elements.map (fun f => (levelFreeBaseDegree cones frees data escape ret f,
    ret.elim false (fun r => decide (data.freeEdges f (.inr r)))))

/-- Sum actual well-formed level assemblies and own-escape bits. The weight
may observe every retained root/direct/return statistic and every free's
physical degree/return-shot pair. It is not an assumed invariant counter. -/
def focusAssemblyMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : Nat :=
  letI := focus_assemblies_finite cones frees forest allowed ret
  populationSum (fun assembly : FixedFocusEscapeAssembly cones frees forest allowed ret =>
    weight (focusAssemblyKey cones frees assembly.val.1.val.val ret,
      focusFreeProfile cones frees assembly.val.1.val.val assembly.val.2 ret))

/-- All labeled acyclic focus maps, including the empty map. -/
def focusWholeMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : Nat :=
  letI := focus_forests_finite cones
  populationSum (fun forest : RootedFocusForest C => focusAssemblyMass cones frees forest allowed ret weight)

/-- One actual representative per nonempty rooted-shape/two-bit-tag fiber.
Its mass is multiplied by the full factorial/automorphism fiber size. -/
def focusCompressedMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : Nat :=
  letI := focus_images_finite cones
  populationSum (fun image : FiniteTagImage (@focusOrbitTag C) =>
    let forest := finiteTagImageRepresentative (@focusOrbitTag C) image
    focusMultiplicity forest * focusAssemblyMass cones frees forest allowed ret weight)

/-- All labelings of one actual rooted shape with the prescribed four tags. -/
def focusShapeMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (shape : RootedFocusForest C) (tag : C → Bool × Bool) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : Nat :=
  letI := focus_shape_finite cones shape tag
  populationSum (fun forest : FocusMarkedShapeFamily shape tag =>
    focusAssemblyMass cones frees forest.val allowed ret weight)

/-- Two forced-subset choices, one within UP and one in its complement.
Impossible lower indices are explicitly zero. -/
def focusPortalFactor {C : Type u} (up portals : C → Prop) (inside outside : Nat) : Nat :=
  let upCount := Nat.card {c // up c}
  let otherCount := Nat.card {c // ¬ up c}
  let upForced := Nat.card {c : {c // up c} // portals c.val}
  let otherForced := Nat.card {c : {c // ¬ up c} // portals c.val}
  (if upForced ≤ inside then (upCount-upForced).choose (inside-upForced) else 0) *
    (if otherForced ≤ outside then (otherCount-otherForced).choose (outside-otherForced) else 0)

/-- Sum all targeted sets passing the portal constraint, and ALL compatible
labelings of a rooted shape, retaining the same complete physical mass. -/
def focusPortalMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (up allowed : C → Prop) (inside outside : Nat) (shape : RootedFocusForest C)
    (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : Nat :=
  letI := focus_portals_finite cones up (fun c => ¬ allowed c) inside outside
  populationSum (fun targeted : PortalTargetSet cones up (fun c => ¬ allowed c) inside outside =>
    focusShapeMass cones frees shape (portalTargetTag up targeted.val) allowed ret weight)

/-- Rooted-tree bijection, exact four-factorial fibers, physical weighted
compression with no invariance premise, and the two-binomial portal filter. -/
structure FocusOrbitSpecification : Prop where
  graft : ∀ {C : Type u} (cones : FiniteListing C) (forest : RootedFocusForest C),
    ∃ tree : RootedParentTree (Sum Unit C) (.inl ()), tree.parent = focusGraftParent forest
  inverse : ∀ {C : Type u} (cones : FiniteListing C) (tree : RootedParentTree (Sum Unit C) (.inl ())),
    ∃! forest : RootedFocusForest C, focusGraftParent forest = tree.parent
  factorial : ∀ {C : Type u} (cones : FiniteListing C) (shape : RootedFocusForest C) (tag : C → Bool × Bool),
    (∀ color, Nat.card {c // focusChartTag shape c = color} = Nat.card {c // tag c = color}) →
      Nat.card (FocusMarkedShapeFamily shape tag) = focusMultiplicity shape
  weighted : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (shape : RootedFocusForest C) (tag : C → Bool × Bool) (base : FocusMarkedShapeFamily shape tag)
    (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat),
    (∀ color, Nat.card {c // focusChartTag shape c = color} = Nat.card {c // tag c = color}) →
      focusShapeMass cones frees shape tag allowed ret weight =
        focusMultiplicity shape * focusAssemblyMass cones frees base.val allowed ret weight
  complete : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat),
    focusWholeMass cones frees allowed ret weight = focusCompressedMass cones frees allowed ret weight
  portals : ∀ {C : Type u} (cones : FiniteListing C) (up portals : C → Prop) (inside outside : Nat),
    Nat.card (PortalTargetSet cones up portals inside outside) = focusPortalFactor up portals inside outside
  portalWeighted : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (up allowed : C → Prop) (inside outside : Nat)
    (base : PortalTargetSet cones up (fun c => ¬ allowed c) inside outside)
    (shape : RootedFocusForest C) (tags : ∀ c, focusChartTag shape c = portalTargetTag up base.val c)
    (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat),
    focusPortalMass cones frees up allowed inside outside shape ret weight =
      focusPortalFactor up (fun c => ¬ allowed c) inside outside * focusMultiplicity shape *
        focusAssemblyMass cones frees shape allowed ret weight

end ReducibleFlow.Statement
