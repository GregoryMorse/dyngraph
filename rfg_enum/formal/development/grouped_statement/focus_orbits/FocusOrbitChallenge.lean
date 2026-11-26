module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Init.GrindInstances.Ring.Fin

/-! Independent mathematical interface under development; not a whole-paper release. -/
@[expose] public section
noncomputable section
section NativeArithmeticInstances
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
namespace ReducibleFlow.Formal
open Classical
section
universe u
variable {V : Type u}
noncomputable def portalTargetTag (up targeted : V → Prop) (v : V) : Bool × Bool :=
  (decide (up v), decide (targeted v))

noncomputable def selectionSize (labels : List V) (selected : V → Prop) : Nat := by
  classical
  exact (labels.filter (fun v => decide (selected v))).length

end

section
universe u w
variable {A : Type u} {B : Type w}
structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

end

section
universe u
variable {V : Type u}
noncomputable def subtypeVertices (S : V → Prop) (vertices : List V) :
    List {v : V // S v} := by
  classical
  exact vertices.filterMap (fun v => if h : S v then some ⟨v, h⟩ else none)

end

section
universe u w
variable {A : Type u} {B : Type w}
noncomputable def uniqueList (xs : List A) : List A := by
  classical
  exact xs.foldr (fun a tail => if a ∈ tail then tail else a :: tail) []

theorem uniqueList_nodup (xs : List A) : (uniqueList xs).Nodup := by sorry

end

section
universe u
variable {V : Type u}
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

def Acyclic (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

def RootedFocusForest (V : Type u) :=
  {focus : V → Option V // Acyclic (fun a b => focus a = some b)}

def ForestArc (forest : RootedFocusForest V) (a b : V) : Prop :=
  forest.val a = some b

def FocusHasChild (forest : RootedFocusForest V) (v : V) : Prop :=
  ∃ c, ForestArc forest c v

def FocusIsUp (forest : RootedFocusForest V) (v : V) : Prop := forest.val v = none

noncomputable def focusChartTag (forest : RootedFocusForest V) (v : V) : Bool × Bool :=
  (decide (FocusIsUp forest v), decide (FocusHasChild forest v))

end

section
universe u w
variable {V : Type u} {W : Type w}
structure LabelIso (V : Type u) (W : Type w) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w

def transportedFocus (iso : LabelIso V W) (forest : RootedFocusForest V) (w : W) : Option W :=
  Option.map iso.forward (forest.val (iso.backward w))

end

section
universe u w
variable {C : Type u} {F : Type w}
structure LevelAssemblyOrbitKey (C : Type u) where
  up : C → Prop
  directSize : Nat
  returnIndegree : Nat
  returnDirect : Bool

structure LevelAssemblyData (C : Type u) (F : Type w) where
  focus : C → Option C
  freeEdges : F → Sum C F → Prop
  direct : Sum C F → Prop

end

section
universe u
variable {V : Type u}
def Flow (E : V → V → Prop) (root : V) : Prop := ∀ v, Reach E root v


def deleteVertex (E : V → V → Prop) (x : V) (a b : V) : Prop :=
  a ≠ x ∧ b ≠ x ∧ E a b


def ConeAvoidCoverage (E : V → V → Prop) (root : V) (cones : V → Prop) : Prop :=
  Flow E root ∧ ∀ i, cones i → ∀ v, v ≠ i → Reach (deleteVertex E i) root v

end

section
universe u w
variable {C : Type u} {F : Type w}
def LevelConeNode : Option (Sum C F) → Prop
  | some (.inl _) => True
  | _ => False


def levelFreeRelation (data : LevelAssemblyData C F) (a b : F) : Prop :=
  data.freeEdges a (.inr b)

def levelFocusRelation (data : LevelAssemblyData C F) (a b : C) : Prop :=
  data.focus a = some b

def levelInternalRelation (data : LevelAssemblyData C F) :
    Sum C F → Sum C F → Prop
  | .inl a, .inl b => levelFocusRelation data a b
  | .inl _, .inr _ => False
  | .inr a, b => data.freeEdges a b

def levelFedRelation (data : LevelAssemblyData C F) :
    Option (Sum C F) → Option (Sum C F) → Prop
  | none, some b => data.direct b
  | some a, some b => levelInternalRelation data a b
  | _, none => False

def LevelAssemblySpec (data : LevelAssemblyData C F) (allowed : C → Prop)
    (ret : Option F) : Prop :=
  Acyclic (levelFocusRelation data) ∧
  Acyclic (levelFreeRelation data) ∧
  (∀ r, ret = some r → ∀ v, ¬ data.freeEdges r v) ∧
  (∀ c, ¬ allowed c → ∃ a, data.focus a = some c) ∧
  ConeAvoidCoverage (levelFedRelation data) none LevelConeNode

abbrev LevelAssembly (C : Type u) (F : Type w) (allowed : C → Prop) (ret : Option F) :=
  {data : LevelAssemblyData C F // LevelAssemblySpec data allowed ret}

abbrev FixedFocusLevelAssembly (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :=
  {assembly : LevelAssembly C F allowed ret // assembly.val.focus = forest.val}

def LevelPhysicalNode (ret : Option F) : Sum C F → Prop
  | .inl _ => True
  | .inr f => ret ≠ some f

def levelFreePhysicalEdges (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) :
    F → Option {v : Sum C F // LevelPhysicalNode ret v} → Prop
  | f, none => escape f = true
  | f, some v => data.freeEdges f v.val

end

section
universe u w q
variable {R : Type u} {T : Type w} {F : Type w} {M : Type q}
noncomputable def bipartiteOutDegree (targets : FiniteListing T) (edges : R → T → Prop) (r : R) : Nat :=
  selectionSize targets.elements (edges r)

end

section
universe u
variable {V : Type u}
def FocusForestAutomorphism (forest : RootedFocusForest V) (labels : LabelIso V V) : Prop :=
  ∀ v, Option.map labels.forward (forest.val v) = forest.val (labels.forward v)

end

section
universe u w v z
variable {X : Type u} {Y : Type w} {A : Type v} {B : Type z}
abbrev FiniteTagImage (tag : X → A) := {a : A // ∃ x, tag x = a}

end

section
universe u w
variable {X : Type u} {A : Type w}
noncomputable def finiteTagImageRepresentative (tag : X → A) (image : FiniteTagImage tag) : X :=
  Classical.choose image.property

end

section
universe u
variable {V : Type u}
structure RootedParentTree (V : Type u) (h : V) where
  parent : V → V
  root : parent h = h
  acyclic : Acyclic (fun a b => b ≠ h ∧ a = parent b)
  flow : Flow (fun a b => b ≠ h ∧ a = parent b) h

def focusGraftParent (forest : RootedFocusForest V) : Sum Unit V → Sum Unit V
  | .inl _ => .inl ()
  | .inr v => match forest.val v with
    | none => .inl ()
    | some p => .inr p

end

section
universe u w
variable {A : Type u} {B : Type w}
theorem mem_uniqueList {a : A} {xs : List A} : a ∈ uniqueList xs ↔ a ∈ xs := by sorry

noncomputable def listingFromCover (xs : List A) (complete : ∀ a, a ∈ xs) : FiniteListing A :=
  ⟨uniqueList xs, uniqueList_nodup xs, fun a => mem_uniqueList.mpr (complete a)⟩

noncomputable def optionListing (listing : FiniteListing A) : FiniteListing (Option A) :=
  listingFromCover (none :: listing.elements.map some) (by
    intro value
    cases value with
    | none => exact List.mem_cons_self
    | some a => exact List.mem_cons.mpr (Or.inr
        (List.mem_map.mpr ⟨a, listing.complete a, rfl⟩)))

end

section
universe u
variable {V : Type u}
theorem subtypeVertices_complete {S : V → Prop} (vertices : List V)
    (cover : ∀ v, S v → v ∈ vertices) :
    ∀ w : {v : V // S v}, w ∈ subtypeVertices S vertices := by sorry

end

section
universe u w
variable {A : Type u} {B : Type w}
noncomputable def subtypeListing (listing : FiniteListing A) (P : A → Prop) :
    FiniteListing {a // P a} :=
  listingFromCover (subtypeVertices P listing.elements)
    (subtypeVertices_complete listing.elements (fun a _ => listing.complete a))

end

section
universe u
variable {V : Type u}
def PortalTargetSet (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat) :=
  {targeted : V → Prop // (∀ v, portals v → targeted v) ∧
    selectionSize (subtypeListing vertices up).elements (fun v => targeted v.val) = inside ∧
    selectionSize (subtypeListing vertices (fun v => ¬ up v)).elements (fun v => targeted v.val) = outside}

end

section
universe u w
variable {A : Type u} {B : Type w}
theorem nodup_map_on {xs : List A} {f : A → B} (nodup : xs.Nodup)
    (injective : ∀ a, a ∈ xs → ∀ b, b ∈ xs → f a = f b → a = b) :
    (xs.map f).Nodup := by sorry

def sumListing (first : FiniteListing A) (second : FiniteListing B) : FiniteListing (Sum A B) where
  elements := first.elements.map Sum.inl ++ second.elements.map Sum.inr
  nodup := by
    apply List.nodup_append.mpr
    refine ⟨nodup_map_on first.nodup (fun _ _ _ _ same => Sum.inl.inj same),
      nodup_map_on second.nodup (fun _ _ _ _ same => Sum.inr.inj same), ?_⟩
    intro x left y right same
    obtain ⟨a, _, aEq⟩ := List.mem_map.mp left
    obtain ⟨b, _, bEq⟩ := List.mem_map.mp right
    have impossible := aEq.trans (same.trans bEq.symm)
    cases impossible
  complete := by
    intro value
    cases value with
    | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a, first.complete a, rfl⟩)
    | inr b => exact List.mem_append_right _ (List.mem_map.mpr ⟨b, second.complete b, rfl⟩)

end

section
universe u w
variable {C : Type u} {F : Type w}
noncomputable def levelPhysicalNodeListing (cones : FiniteListing C) (frees : FiniteListing F)
    (ret : Option F) : FiniteListing {v : Sum C F // LevelPhysicalNode ret v} :=
  subtypeListing (sumListing cones frees) (LevelPhysicalNode ret)

noncomputable def levelNonReturnDegree (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (f : F) : Nat :=
  selectionSize (levelPhysicalNodeListing cones frees ret).elements (fun v => data.freeEdges f v.val)

def LevelFreeEscapeRule (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) (escape : F → Bool) : Prop :=
  ∀ f, levelNonReturnDegree cones frees data ret f = 0 → escape f = true

abbrev FixedFocusEscapeAssembly (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :=
  {pair : FixedFocusLevelAssembly forest allowed ret × (F → Bool) //
    LevelFreeEscapeRule cones frees pair.1.val.val ret pair.2}

noncomputable def levelFreeBaseDegree (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) (f : F) : Nat :=
  bipartiteOutDegree (optionListing (levelPhysicalNodeListing cones frees ret))
    (levelFreePhysicalEdges data escape ret) f

end

section
universe u w
variable {V : Type u} {W : Type w}
theorem transported_focus_some_iff (iso : LabelIso V W) (forest : RootedFocusForest V) (a b : W) :
    transportedFocus iso forest a = some b ↔ ForestArc forest (iso.backward a) (iso.backward b) := by sorry

theorem reach_map {E : V → V → Prop} {F : W → W → Prop}
    (f : V → W) (edgeMap : ∀ a b, E a b → F (f a) (f b))
    {a b : V} (path : Reach E a b) : Reach F (f a) (f b) := by sorry

def transportForest (iso : LabelIso V W) (forest : RootedFocusForest V) : RootedFocusForest W :=
  ⟨transportedFocus iso forest, by
    intro a b edge back
    exact forest.property _ _ ((transported_focus_some_iff iso forest a b).mp edge)
      (reach_map iso.backward (fun x y e => (transported_focus_some_iff iso forest x y).mp e) back)⟩

def FocusShapeWithTags (shape : RootedFocusForest V) (targetTag : W → Bool × Bool)
    (forest : RootedFocusForest W) : Prop :=
  (∃ labels : LabelIso V W, transportForest labels shape = forest) ∧
    ∀ w, focusChartTag forest w = targetTag w

abbrev FocusMarkedShapeFamily (shape : RootedFocusForest V) (targetTag : W → Bool × Bool) :=
  {forest : RootedFocusForest W // FocusShapeWithTags shape targetTag forest}

end

section
universe u
variable {V : Type u}
def LabelIso.identity (V : Type u) : LabelIso V V where
  forward := id
  backward := id
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

end

section
universe u w z
variable {V : Type u} {W : Type w} {U : Type z}
theorem transport_forest_identity (forest : RootedFocusForest V) :
    transportForest (LabelIso.identity V) forest = forest := by sorry

end

section
universe u w
variable {V : Type u} {W : Type w}
def LabelIso.symm (iso : LabelIso V W) : LabelIso W V where
  forward := iso.backward
  backward := iso.forward
  left_inverse := iso.right_inverse
  right_inverse := iso.left_inverse

end

section
universe u w
variable {C : Type u} {F : Type w}
theorem focus_transport_reverse (labels : LabelIso C C) (first second : RootedFocusForest C)
    (carried : transportForest labels first = second) : transportForest labels.symm second = first := by sorry

end

section
universe u w z
variable {V : Type u} {W : Type w} {U : Type z}
def LabelIso.trans (first : LabelIso V W) (second : LabelIso W U) : LabelIso V U where
  forward := fun v => second.forward (first.forward v)
  backward := fun v => first.backward (second.backward v)
  left_inverse := by
    intro v
    rw [second.left_inverse, first.left_inverse]
  right_inverse := by
    intro v
    rw [first.right_inverse, second.right_inverse]

theorem transport_forest_composition (first : LabelIso V W) (second : LabelIso W U)
    (forest : RootedFocusForest V) :
    transportForest (first.trans second) forest = transportForest second (transportForest first forest) := by sorry

end

section
universe u w
variable {C : Type u} {F : Type w}
def focusShapeSetoid (C : Type u) : Setoid (RootedFocusForest C) where
  r first second := ∃ labels : LabelIso C C, transportForest labels first = second
  iseqv := {
    refl := fun forest => ⟨LabelIso.identity C, transport_forest_identity forest⟩
    symm := by
      rintro first second ⟨labels, carried⟩
      exact ⟨labels.symm, focus_transport_reverse labels first second carried⟩
    trans := by
      rintro first second third ⟨left, firstImage⟩ ⟨right, secondImage⟩
      exact ⟨left.trans right, (transport_forest_composition left right first).trans
        ((congrArg (transportForest right) firstImage).trans secondImage)⟩
  }

abbrev UnlabeledFocusShape (C : Type u) := Quotient (focusShapeSetoid C)

def focusShapeClass (forest : RootedFocusForest C) : UnlabeledFocusShape C := Quotient.mk _ forest

noncomputable def focusOrbitTag (forest : RootedFocusForest C) : UnlabeledFocusShape C × (C → Bool × Bool) :=
  (focusShapeClass forest, focusChartTag forest)

end

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
section
universe u v
def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

theorem focus_shape_finite {C : Type u} (cones : FiniteListing C)
    (shape : RootedFocusForest C) (tag : C → Bool × Bool) : Finite (FocusMarkedShapeFamily shape tag) := by sorry

def focusFreeProfile {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (escape : F → Bool) (ret : Option F) : List (Nat × Bool) :=
  frees.elements.map (fun f => (levelFreeBaseDegree cones frees data escape ret f,
    ret.elim false (fun r => decide (data.freeEdges f (.inr r)))))


theorem focus_assemblies_finite {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :
    Finite (FixedFocusEscapeAssembly cones frees forest allowed ret) := by sorry

def focusAssemblyKey {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (data : LevelAssemblyData C F) (ret : Option F) : LevelAssemblyOrbitKey C where
  up := fun c => data.focus c = none
  directSize := selectionSize (sumListing cones frees).elements data.direct
  returnIndegree := ret.elim 0 (fun r => selectionSize frees.elements (fun f => data.freeEdges f (.inr r)))
  returnDirect := ret.elim false (fun r => decide (data.direct (.inr r)))


def focusAssemblyMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : Nat :=
  letI := focus_assemblies_finite cones frees forest allowed ret
  populationSum (fun assembly : FixedFocusEscapeAssembly cones frees forest allowed ret =>
    weight (focusAssemblyKey cones frees assembly.val.1.val.val ret,
      focusFreeProfile cones frees assembly.val.1.val.val assembly.val.2 ret))


def focusShapeMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (shape : RootedFocusForest C) (tag : C → Bool × Bool) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : Nat :=
  letI := focus_shape_finite cones shape tag
  populationSum (fun forest : FocusMarkedShapeFamily shape tag =>
    focusAssemblyMass cones frees forest.val allowed ret weight)


abbrev FocusAutomorphisms {C : Type u} (shape : RootedFocusForest C) :=
  {labels : LabelIso C C // FocusForestAutomorphism shape labels}


def populationProduct {A : Type u} [Finite A] {R : Type v} [CommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∏ a, weight a

def focusMultiplicity {C : Type u} (shape : RootedFocusForest C) : Nat :=
  populationProduct (fun color : Bool × Bool =>
    (Nat.card {c // focusChartTag shape c = color}).factorial) / Nat.card (FocusAutomorphisms shape)

theorem focus_images_finite {C : Type u} (cones : FiniteListing C) :
    Finite (FiniteTagImage (@focusOrbitTag C)) := by sorry

def focusCompressedMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : Nat :=
  letI := focus_images_finite cones
  populationSum (fun image : FiniteTagImage (@focusOrbitTag C) =>
    let forest := finiteTagImageRepresentative (@focusOrbitTag C) image
    focusMultiplicity forest * focusAssemblyMass cones frees forest allowed ret weight)


theorem focus_forests_finite {C : Type u} (cones : FiniteListing C) : Finite (RootedFocusForest C) := by sorry

def focusWholeMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : Nat :=
  letI := focus_forests_finite cones
  populationSum (fun forest : RootedFocusForest C => focusAssemblyMass cones frees forest allowed ret weight)


def focusPortalFactor {C : Type u} (up portals : C → Prop) (inside outside : Nat) : Nat :=
  let upCount := Nat.card {c // up c}
  let otherCount := Nat.card {c // ¬ up c}
  let upForced := Nat.card {c : {c // up c} // portals c.val}
  let otherForced := Nat.card {c : {c // ¬ up c} // portals c.val}
  (if upForced ≤ inside then (upCount-upForced).choose (inside-upForced) else 0) *
    (if otherForced ≤ outside then (otherCount-otherForced).choose (outside-otherForced) else 0)


theorem focus_portals_finite {C : Type u} (cones : FiniteListing C)
    (up portals : C → Prop) (inside outside : Nat) : Finite (PortalTargetSet cones up portals inside outside) := by sorry

def focusPortalMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (up allowed : C → Prop) (inside outside : Nat) (shape : RootedFocusForest C)
    (ret : Option F) (weight : LevelAssemblyOrbitKey C × List (Nat × Bool) → Nat) : Nat :=
  letI := focus_portals_finite cones up (fun c => ¬ allowed c) inside outside
  populationSum (fun targeted : PortalTargetSet cones up (fun c => ¬ allowed c) inside outside =>
    focusShapeMass cones frees shape (portalTargetTag up targeted.val) allowed ret weight)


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

theorem focus_orbit_package : FocusOrbitSpecification.{u, v} := by sorry

end

end ReducibleFlow.Statement
