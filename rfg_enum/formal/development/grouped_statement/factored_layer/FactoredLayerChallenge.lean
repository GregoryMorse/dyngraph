module
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Init.GrindInstances.Ring.Fin

/-! Independent mathematical interface under development; not a whole-paper release. -/
@[expose] public section
noncomputable section
universe u v w q

section NativeArithmeticInstances
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
namespace ReducibleFlow.Formal
open Classical
section
variable {V : Type u}
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

def Acyclic (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

noncomputable def subtypeVertices (S : V → Prop) (vertices : List V) :
    List {v : V // S v} := by
  classical
  exact vertices.filterMap (fun v => if h : S v then some ⟨v, h⟩ else none)

def Flow (E : V → V → Prop) (root : V) : Prop := ∀ v, Reach E root v


def deleteVertex (E : V → V → Prop) (x : V) (a b : V) : Prop :=
  a ≠ x ∧ b ≠ x ∧ E a b


def ConeAvoidCoverage (E : V → V → Prop) (root : V) (cones : V → Prop) : Prop :=
  Flow E root ∧ ∀ i, cones i → ∀ v, v ≠ i → Reach (deleteVertex E i) root v

def RootedFocusForest (V : Type u) :=
  {focus : V → Option V // Acyclic (fun a b => focus a = some b)}

theorem subtypeVertices_complete {S : V → Prop} (vertices : List V)
    (cover : ∀ v, S v → v ∈ vertices) :
    ∀ w : {v : V // S v}, w ∈ subtypeVertices S vertices := by sorry

end

section
variable {C : Type u} {F : Type w}
structure LayerPrefixPlan (C : Type u) (F : Type w) where
  focus : C → Option C
  acyclic : Acyclic (fun a b => focus a = some b)
  position : Sum C F → Nat
  depth : Nat
  bounded : ∀ v, position v ≤ depth
  ret : Option F
  focusEarlier : ∀ a c, focus a = some c → 0 < position (.inl c) →
    0 < position (.inl a) ∧ position (.inl a) < position (.inl c)

abbrev LayerPlacedNode (plan : LayerPrefixPlan C F) := {v : Sum C F // 0 < plan.position v}

structure LayerIncomingProfile (C : Type u) (F : Type w) where
  forced : C → Prop
  previousCones : C → Prop
  previousFrees : F → Prop
  eligibleFrees : F → Prop
  first : Bool

def layerPrefixForced (plan : LayerPrefixPlan C F) (target : LayerPlacedNode plan) (c : C) : Prop :=
  match target.val with
  | .inl t => plan.focus c = some t
  | .inr _ => False

noncomputable def layerPrefixProfile (plan : LayerPrefixPlan C F) (target : LayerPlacedNode plan) :
    LayerIncomingProfile C F where
  forced := layerPrefixForced plan target
  previousCones := fun c => 0 < plan.position (.inl c) ∧
    plan.position (.inl c) + 1 = plan.position target.val
  previousFrees := fun f => 0 < plan.position (.inr f) ∧
    plan.position (.inr f) + 1 = plan.position target.val
  eligibleFrees := fun f => 0 < plan.position (.inr f) ∧
    plan.position (.inr f) < plan.position target.val ∧ plan.ret ≠ some f
  first := decide (plan.position target.val = 1)

def LayerForcedPrevious (profile : LayerIncomingProfile C F) : Prop :=
  ∃ c, profile.forced c ∧ profile.previousCones c

structure LevelAssemblyData (C : Type u) (F : Type w) where
  focus : C → Option C
  freeEdges : F → Sum C F → Prop
  direct : Sum C F → Prop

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

def LayerPrefixGraphSpec (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) : Prop :=
  (∀ source, ¬ E source none) ∧
    ∀ source target : LayerPlacedNode plan, match source.val with
    | .inl c => E (some source) (some target) ↔ layerPrefixForced plan target c
    | .inr f => E (some source) (some target) → (layerPrefixProfile plan target).eligibleFrees f

abbrev LayerPrefixGraphFamily (plan : LayerPrefixPlan C F) :=
  {E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop // LayerPrefixGraphSpec plan E}

def LayerPrefixOnlyRoot (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop)
    (target : LayerPlacedNode plan) : Prop :=
  ∀ source, E source (some target) ↔ source = none

def LayerPrefixHasPrevious (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop)
    (target : LayerPlacedNode plan) : Prop :=
  ∃ source : LayerPlacedNode plan,
    plan.position source.val + 1 = plan.position target.val ∧ E (some source) (some target)

def LayerPrefixOnlyCone (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop)
    (target : LayerPlacedNode plan) : Prop :=
  ∃ c, ∃ active : 0 < plan.position (.inl c),
    E (some ⟨.inl c, active⟩) (some target) ∧
      ∀ source, E source (some target) → source = some ⟨.inl c, active⟩


def LayerPrefixGraphGood (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) : Prop :=
  ∀ target, if plan.position target.val = 1 then LayerPrefixOnlyRoot plan E target else
    LayerPrefixHasPrevious plan E target ∧ ¬ LayerPrefixOnlyCone plan E target

end

section
variable {F : Type w} {V : Type q}
structure LayerOptionalEdges (F : Type w) (V : Type q) where
  freeEdges : F → V → Prop
  direct : V → Bool

end

section
variable {C : Type u} {F : Type w} {V : Type q}
def LayerOptionalEdgesEligible (profiles : V → LayerIncomingProfile C F)
    (data : LayerOptionalEdges F V) : Prop :=
  ∀ f v, data.freeEdges f v → (profiles v).eligibleFrees f

abbrev LayerEligibleOptionalEdges (profiles : V → LayerIncomingProfile C F) :=
  {data : LayerOptionalEdges F V // LayerOptionalEdgesEligible profiles data}

end

section
variable {F : Type w}
structure LayerIncomingBits (F : Type w) where
  direct : Bool
  freeSources : F → Prop


end

section
variable {C : Type u} {F : Type w}
def LayerColumnEligible (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  ∀ f, bits.freeSources f → profile.eligibleFrees f

abbrev LayerEligibleColumn (profile : LayerIncomingProfile C F) :=
  {bits : LayerIncomingBits F // LayerColumnEligible profile bits}

def layerPrefixGraphFromOptional (plan : LayerPrefixPlan C F)
    (data : LayerEligibleOptionalEdges (layerPrefixProfile plan)) :
    Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop
  | _, none => False
  | none, some target => data.val.direct target = true
  | some source, some target => match source.val with
    | .inl c => layerPrefixForced plan target c
    | .inr f => data.val.freeEdges f target


def LayerOnlyRootIncoming (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  bits.direct = true ∧ (∀ c, ¬ profile.forced c) ∧ ∀ f, ¬ bits.freeSources f

def layerIncomingNeighborhood (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) :
    Option (Sum C F) → Prop
  | none => bits.direct = true
  | some (.inl c) => profile.forced c
  | some (.inr f) => bits.freeSources f

def LayerOnlyConeIncoming (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  ∃ c, layerIncomingNeighborhood profile bits (some (.inl c)) ∧
    ∀ source, layerIncomingNeighborhood profile bits source → source = some (.inl c)

def LayerChosenPrevious (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  ∃ f, bits.freeSources f ∧ profile.previousFrees f

def LayerColumnGood (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  if profile.first then LayerOnlyRootIncoming profile bits else
    (LayerForcedPrevious profile ∨ LayerChosenPrevious profile bits) ∧ ¬ LayerOnlyConeIncoming profile bits

end

section
variable {C : Type u} {F : Type w} {V : Type q}
abbrev LayerIncomingConfiguration (profiles : V → LayerIncomingProfile C F) :=
  ∀ v, LayerEligibleColumn (profiles v)

def LayerConfigurationGood (profiles : V → LayerIncomingProfile C F)
    (config : LayerIncomingConfiguration profiles) : Prop := ∀ v, LayerColumnGood (profiles v) (config v).val

end

section
variable {V : Type u} {W : Type w}
structure LabelIso (V : Type u) (W : Type w) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w

end

section
variable {C : Type u} {F : Type w} {V : Type q}
def layerIncomingOptionalEdgeLabels (profiles : V → LayerIncomingProfile C F) :
    LabelIso (LayerIncomingConfiguration profiles) (LayerEligibleOptionalEdges profiles) where
  forward := fun config => ⟨⟨fun f v => (config v).val.freeSources f, fun v => (config v).val.direct⟩,
    fun f v edge => (config v).property f edge⟩
  backward := fun data v => ⟨⟨data.val.direct v, fun f => data.val.freeEdges f v⟩,
    fun f edge => data.property f v edge⟩
  left_inverse := fun _ => funext (fun _ => Subtype.ext rfl)
  right_inverse := fun _ => Subtype.ext rfl

end

section
variable {A : Type u}
structure FiniteListing (A : Type u) where
  elements : List A
  nodup : elements.Nodup
  complete : ∀ a, a ∈ elements

noncomputable def uniqueList (xs : List A) : List A := by
  classical
  exact xs.foldr (fun a tail => if a ∈ tail then tail else a :: tail) []

theorem uniqueList_nodup (xs : List A) : (uniqueList xs).Nodup := by sorry

theorem mem_uniqueList {a : A} {xs : List A} : a ∈ uniqueList xs ↔ a ∈ xs := by sorry

noncomputable def listingFromCover (xs : List A) (complete : ∀ a, a ∈ xs) : FiniteListing A :=
  ⟨uniqueList xs, uniqueList_nodup xs, fun a => mem_uniqueList.mpr (complete a)⟩

noncomputable def subtypeListing (listing : FiniteListing A) (P : A → Prop) :
    FiniteListing {a // P a} :=
  listingFromCover (subtypeVertices P listing.elements)
    (subtypeVertices_complete listing.elements (fun a _ => listing.complete a))

noncomputable def optionListing (listing : FiniteListing A) : FiniteListing (Option A) :=
  listingFromCover (none :: listing.elements.map some) (by
    intro value
    cases value with
    | none => exact List.mem_cons_self
    | some a => exact List.mem_cons.mpr (Or.inr
        (List.mem_map.mpr ⟨a, listing.complete a, rfl⟩)))

end

section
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
variable {C : Type u} {F : Type w}
noncomputable def layerPlacedNodeListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) : FiniteListing (LayerPlacedNode plan) :=
  subtypeListing (sumListing cones frees) (fun v => 0 < plan.position v)

noncomputable def fullLayerDepth (cones : FiniteListing C) (frees : FiniteListing F) : Nat :=
  (optionListing (sumListing cones frees)).elements.length

def FullLayerPositionSpec (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C)
    (position : Sum C F → Fin (fullLayerDepth cones frees + 1)) : Prop :=
  (∀ v, 0 < (position v).val) ∧
    (∀ a c, forest.val a = some c → (position (.inl a)).val < (position (.inl c)).val)

abbrev FullLayerPosition (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) :=
  {position : Sum C F → Fin (fullLayerDepth cones frees + 1) //
    FullLayerPositionSpec cones frees forest position}


noncomputable def fullLayerPositionPlan (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F)
    (position : FullLayerPosition cones frees forest) : LayerPrefixPlan C F where
  focus := forest.val
  acyclic := forest.property
  position := fun v => (position.val v).val
  depth := fullLayerDepth cones frees
  bounded := fun v => by have bound := (position.val v).isLt; omega
  ret := ret
  focusEarlier := fun a c edge _ => ⟨position.property.1 (.inl a), position.property.2 a c edge⟩

def fullLayerRawAssemblyData (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F)
    (position : FullLayerPosition cones frees forest)
    (E : Option (LayerPlacedNode (fullLayerPositionPlan cones frees forest ret position)) →
      Option (LayerPlacedNode (fullLayerPositionPlan cones frees forest ret position)) → Prop) :
    LevelAssemblyData C F where
  focus := forest.val
  freeEdges := fun f v => E (some ⟨.inr f, position.property.1 (.inr f)⟩)
    (some ⟨v, position.property.1 v⟩)
  direct := fun v => E none (some ⟨v, position.property.1 v⟩)


end

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
def layerBooleanFactor {C : Type u} {F : Type v}
    (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Int :=
  if profile.first then (if LayerOnlyRootIncoming profile bits then 1 else 0) else
    (1-(if ¬LayerForcedPrevious profile ∧ ¬LayerChosenPrevious profile bits then 1 else 0))*
      (1-(if LayerOnlyConeIncoming profile bits then 1 else 0))

def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

theorem layer_all_rows_finite {C : Type u} {F : Type v} {V : Type w}
    (vertices : FiniteListing V) (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F) :
    Finite (LayerEligibleOptionalEdges profiles) := by sorry

def factoredLayerRows {C : Type u} {F : Type v} {V : Type w}
    (vertices : FiniteListing V) (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F)
    (weight : LayerIncomingConfiguration profiles → Int) : Int :=
  letI := layer_all_rows_finite vertices frees profiles
  populationSum (fun rows : LayerEligibleOptionalEdges profiles =>
    let config := (layerIncomingOptionalEdgeLabels profiles).backward rows
    (vertices.elements.map (fun target => layerBooleanFactor (profiles target) (config target).val)).prod*weight config)

def factoredLayerRowPrefix {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int) : Int :=
  factoredLayerRows (layerPlacedNodeListing cones frees plan) frees (layerPrefixProfile plan)
    (fun config => weight (layerPrefixGraphFromOptional plan
      ((layerIncomingOptionalEdgeLabels (layerPrefixProfile plan)).forward config)))

theorem layer_assemblies_finite {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :
    Finite (FixedFocusLevelAssembly forest allowed ret) := by sorry

def layerAssemblyMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyData C F → Int) : Int :=
  letI := layer_assemblies_finite cones frees forest allowed ret
  populationSum (fun assembly : FixedFocusLevelAssembly forest allowed ret => weight assembly.val.val)


theorem layer_all_columns_finite {C : Type u} {F : Type v} {V : Type w}
    (vertices : FiniteListing V) (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F) :
    Finite (LayerIncomingConfiguration profiles) := by sorry

def factoredLayerKernel {C : Type u} {F : Type v} {V : Type w}
    (vertices : FiniteListing V) (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F)
    (weight : LayerIncomingConfiguration profiles → Int) : Int :=
  letI := layer_all_columns_finite vertices frees profiles
  populationSum (fun config : LayerIncomingConfiguration profiles =>
    (vertices.elements.map (fun target => layerBooleanFactor (profiles target) (config target).val)).prod*weight config)


def factoredLayerPrefix {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int) : Int :=
  factoredLayerKernel (layerPlacedNodeListing cones frees plan) frees (layerPrefixProfile plan)
    (fun config => weight (layerPrefixGraphFromOptional plan
      ((layerIncomingOptionalEdgeLabels (layerPrefixProfile plan)).forward config)))

theorem layer_positions_finite {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) : Finite (FullLayerPosition cones frees forest) := by sorry

def factoredLayerWhole {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F) (weight : LevelAssemblyData C F → Int) : Int :=
  letI := layer_positions_finite cones frees forest
  populationSum (fun position : FullLayerPosition cones frees forest =>
    factoredLayerPrefix cones frees (fullLayerPositionPlan cones frees forest ret position)
      (fun graph => weight (fullLayerRawAssemblyData cones frees forest ret position graph)))

def factoredLayerEvaluator {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int) : Int :=
  if ∀ c, ¬allowed c → ∃ a, forest.val a=some c then factoredLayerWhole cones frees forest ret weight else 0


theorem layer_good_finite {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V)
    (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F) :
    Finite {config : LayerIncomingConfiguration profiles // LayerConfigurationGood profiles config} := by sorry

def layerGoodMass {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (weight : LayerIncomingConfiguration profiles → Int) : Int :=
  letI := layer_good_finite vertices frees profiles
  populationSum (fun config : {config : LayerIncomingConfiguration profiles // LayerConfigurationGood profiles config} =>
    weight config.val)


theorem layer_prefix_finite {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) : Finite {graph : LayerPrefixGraphFamily plan // LayerPrefixGraphGood plan graph.val} := by sorry

def layerPrefixMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int) : Int :=
  letI := layer_prefix_finite cones frees plan
  populationSum (fun graph : {graph : LayerPrefixGraphFamily plan // LayerPrefixGraphGood plan graph.val} =>
    weight graph.val.val)


structure FactoredLayerSpecification : Prop where
  column : ∀ {C : Type u} {F : Type v} (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F),
    layerBooleanFactor profile bits=if LayerColumnGood profile bits then 1 else 0
  configurations : ∀ {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (weight : LayerIncomingConfiguration profiles → Int),
    factoredLayerKernel vertices frees profiles weight=layerGoodMass vertices frees profiles weight
  prefixGraphs : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int),
    factoredLayerPrefix cones frees plan weight=layerPrefixMass cones frees plan weight
  sourceRows : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int),
    factoredLayerRowPrefix cones frees plan weight=factoredLayerPrefix cones frees plan weight
  whole : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int),
    (∀ c, ¬allowed c → ∃ a, forest.val a=some c) →
      factoredLayerWhole cones frees forest ret weight=layerAssemblyMass cones frees forest allowed ret weight
  invalid : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int),
    (¬∀ c, ¬allowed c → ∃ a, forest.val a=some c) → layerAssemblyMass cones frees forest allowed ret weight=0
  evaluator : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int),
    factoredLayerEvaluator cones frees forest allowed ret weight=layerAssemblyMass cones frees forest allowed ret weight
  count : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F),
    factoredLayerEvaluator cones frees forest allowed ret (fun _ => 1)=(Nat.card (FixedFocusLevelAssembly forest allowed ret) : Int)

theorem factored_layer_package : FactoredLayerSpecification.{u,v,w} := by sorry

end ReducibleFlow.Statement
