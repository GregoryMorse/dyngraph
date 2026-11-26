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
universe u w
variable {C : Type u} {F : Type w}
structure LevelAssemblyData (C : Type u) (F : Type w) where
  focus : C → Option C
  freeEdges : F → Sum C F → Prop
  direct : Sum C F → Prop

end

section
universe u
variable {V : Type u}
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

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

end

section
universe u
variable {V : Type u}
def Acyclic (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

end

section
universe u w
variable {C : Type u} {F : Type w}
def LevelAssemblySpec (data : LevelAssemblyData C F) (allowed : C → Prop)
    (ret : Option F) : Prop :=
  Acyclic (levelFocusRelation data) ∧
  Acyclic (levelFreeRelation data) ∧
  (∀ r, ret = some r → ∀ v, ¬ data.freeEdges r v) ∧
  (∀ c, ¬ allowed c → ∃ a, data.focus a = some c) ∧
  ConeAvoidCoverage (levelFedRelation data) none LevelConeNode

abbrev LevelAssembly (C : Type u) (F : Type w) (allowed : C → Prop) (ret : Option F) :=
  {data : LevelAssemblyData C F // LevelAssemblySpec data allowed ret}

end

section
universe u
variable {V : Type u}
def RootedFocusForest (V : Type u) :=
  {focus : V → Option V // Acyclic (fun a b => focus a = some b)}

end

section
universe u w
variable {C : Type u} {F : Type w}
abbrev FixedFocusLevelAssembly (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :=
  {assembly : LevelAssembly C F allowed ret // assembly.val.focus = forest.val}

end

section
universe u w q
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

end

section
universe u w
variable {C : Type u} {F : Type w}
inductive LayerIncomingRegime where
  | first
  | unconstrained (direct : Bool)
  | pinned (direct : Bool)
  | singleton
  deriving DecidableEq

def layerIncomingRegimeSign : LayerIncomingRegime → Int
  | .first => 1
  | .unconstrained _ => 1
  | .pinned _ => -1
  | .singleton => -1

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
universe u w q
variable {C : Type u} {F : Type w} {V : Type q}
def layerRegimeAssignmentSign (vertices : FiniteListing V) (regimes : V → LayerIncomingRegime) : Int :=
  (vertices.elements.map (fun v => layerIncomingRegimeSign (regimes v))).prod

end

section
universe u w
variable {C : Type u} {F : Type w}
structure LayerIncomingProfile (C : Type u) (F : Type w) where
  forced : C → Prop
  previousCones : C → Prop
  previousFrees : F → Prop
  eligibleFrees : F → Prop
  first : Bool

def LayerForcedPrevious (profile : LayerIncomingProfile C F) : Prop :=
  ∃ c, profile.forced c ∧ profile.previousCones c

def LayerSingletonForced (profile : LayerIncomingProfile C F) : Prop :=
  ∃ c, profile.forced c ∧ ∀ a, profile.forced a → a = c

def LayerIncomingRegimeEnabled (profile : LayerIncomingProfile C F) : LayerIncomingRegime → Prop
  | .first => profile.first = true
  | .unconstrained _ => profile.first = false
  | .pinned _ => profile.first = false ∧ ¬ LayerForcedPrevious profile
  | .singleton => profile.first = false ∧ LayerForcedPrevious profile ∧ LayerSingletonForced profile

end

section
universe u w q
variable {C : Type u} {F : Type w} {V : Type q}
def LayerRegimeAssignmentEnabled (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime) : Prop :=
  ∀ v, LayerIncomingRegimeEnabled (profiles v) (regimes v)

end

section
universe u w
variable {C : Type u} {F : Type w}
structure LayerIncomingBits (F : Type w) where
  direct : Bool
  freeSources : F → Prop


def LayerColumnEligible (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  ∀ f, bits.freeSources f → profile.eligibleFrees f

def LayerOnlyRootIncoming (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  bits.direct = true ∧ (∀ c, ¬ profile.forced c) ∧ ∀ f, ¬ bits.freeSources f

def LayerIncomingRegimeMatches (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) :
    LayerIncomingRegime → Prop
  | .first => LayerOnlyRootIncoming profile bits
  | .unconstrained direct => bits.direct = direct
  | .pinned direct => bits.direct = direct ∧ ∀ f, profile.previousFrees f → ¬ bits.freeSources f
  | .singleton => bits.direct = false ∧ ∀ f, ¬ bits.freeSources f

end

section
universe u w q
variable {C : Type u} {F : Type w} {V : Type q}
abbrev LayerEligibleColumn (profile : LayerIncomingProfile C F) :=
  {bits : LayerIncomingBits F // LayerColumnEligible profile bits}

abbrev LayerIncomingConfiguration (profiles : V → LayerIncomingProfile C F) :=
  ∀ v, LayerEligibleColumn (profiles v)

def LayerRegimeConfigurationCompatible (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime) (config : LayerIncomingConfiguration profiles) : Prop :=
  ∀ v, LayerIncomingRegimeEnabled (profiles v) (regimes v) ∧
    LayerIncomingRegimeMatches (profiles v) (config v).val (regimes v)

end

section
universe u w
variable {C : Type u} {F : Type w}
noncomputable def layerIncomingRegimeWeight (profile : LayerIncomingProfile C F)
    (bits : LayerIncomingBits F) (regime : LayerIncomingRegime) : Int :=
  if LayerIncomingRegimeEnabled profile regime ∧ LayerIncomingRegimeMatches profile bits regime
  then layerIncomingRegimeSign regime else 0

def LayerChosenPrevious (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  ∃ f, bits.freeSources f ∧ profile.previousFrees f

def layerIncomingNeighborhood (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) :
    Option (Sum C F) → Prop
  | none => bits.direct = true
  | some (.inl c) => profile.forced c
  | some (.inr f) => bits.freeSources f

def LayerOnlyConeIncoming (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  ∃ c, layerIncomingNeighborhood profile bits (some (.inl c)) ∧
    ∀ source, layerIncomingNeighborhood profile bits source → source = some (.inl c)

def LayerColumnGood (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  if profile.first then LayerOnlyRootIncoming profile bits else
    (LayerForcedPrevious profile ∨ LayerChosenPrevious profile bits) ∧ ¬ LayerOnlyConeIncoming profile bits

end

section
universe u w q
variable {C : Type u} {F : Type w} {V : Type q}
def LayerConfigurationGood (profiles : V → LayerIncomingProfile C F)
    (config : LayerIncomingConfiguration profiles) : Prop := ∀ v, LayerColumnGood (profiles v) (config v).val

end

section
universe u w q
variable {C : Type u} {F : Type w}
abbrev LayerPlacedNode (plan : LayerPrefixPlan C F) := {v : Sum C F // 0 < plan.position v}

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
universe u w q
variable {C : Type u} {F : Type w} {V : Type q}
structure LayerOptionalEdges (F : Type w) (V : Type q) where
  freeEdges : F → V → Prop
  direct : V → Bool

def LayerOptionalEdgesEligible (profiles : V → LayerIncomingProfile C F)
    (data : LayerOptionalEdges F V) : Prop :=
  ∀ f v, data.freeEdges f v → (profiles v).eligibleFrees f

abbrev LayerEligibleOptionalEdges (profiles : V → LayerIncomingProfile C F) :=
  {data : LayerOptionalEdges F V // LayerOptionalEdgesEligible profiles data}

end

section
universe u w
variable {V : Type u} {W : Type w}
structure LabelIso (V : Type u) (W : Type w) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w

end

section
universe u w q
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
universe u w q
variable {C : Type u} {F : Type w}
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

def layerPrefixGraphFromOptional (plan : LayerPrefixPlan C F)
    (data : LayerEligibleOptionalEdges (layerPrefixProfile plan)) :
    Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop
  | _, none => False
  | none, some target => data.val.direct target = true
  | some source, some target => match source.val with
    | .inl c => layerPrefixForced plan target c
    | .inr f => data.val.freeEdges f target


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
universe u w q
variable {C : Type u} {F : Type w}
def LayerPrefixGraphSpec (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) : Prop :=
  (∀ source, ¬ E source none) ∧
    ∀ source target : LayerPlacedNode plan, match source.val with
    | .inl c => E (some source) (some target) ↔ layerPrefixForced plan target c
    | .inr f => E (some source) (some target) → (layerPrefixProfile plan target).eligibleFrees f

abbrev LayerPrefixGraphFamily (plan : LayerPrefixPlan C F) :=
  {E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop // LayerPrefixGraphSpec plan E}

end

section
universe u w
variable {C : Type u} {F : Type w}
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


end

section
universe u w q
variable {C : Type u} {F : Type w}
noncomputable def layerPlacedNodeListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) : FiniteListing (LayerPlacedNode plan) :=
  subtypeListing (sumListing cones frees) (fun v => 0 < plan.position v)

end

section
universe u w
variable {C : Type u} {F : Type w}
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
section
universe u v w
theorem layer_assignments_finite {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V)
    (profiles : V → LayerIncomingProfile C F) :
    Finite {regimes : V → LayerIncomingRegime // LayerRegimeAssignmentEnabled profiles regimes} := by sorry

end

section
universe u v
def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

end

section
universe u v w
theorem layer_assemblies_finite {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) :
    Finite (FixedFocusLevelAssembly forest allowed ret) := by sorry

def layerAssemblyMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyData C F → Int) : Int :=
  letI := layer_assemblies_finite cones frees forest allowed ret
  populationSum (fun assembly : FixedFocusLevelAssembly forest allowed ret => weight assembly.val.val)


theorem layer_good_finite {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V)
    (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F) :
    Finite {config : LayerIncomingConfiguration profiles // LayerConfigurationGood profiles config} := by sorry

def layerGoodMass {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (weight : LayerIncomingConfiguration profiles → Int) : Int :=
  letI := layer_good_finite vertices frees profiles
  populationSum (fun config : {config : LayerIncomingConfiguration profiles // LayerConfigurationGood profiles config} =>
    weight config.val)


theorem layer_positions_finite {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) : Finite (FullLayerPosition cones frees forest) := by sorry

theorem layer_regimes_finite : Finite LayerIncomingRegime := by sorry

theorem layer_prefix_finite {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) : Finite {graph : LayerPrefixGraphFamily plan // LayerPrefixGraphGood plan graph.val} := by sorry

def layerPrefixMass {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int) : Int :=
  letI := layer_prefix_finite cones frees plan
  populationSum (fun graph : {graph : LayerPrefixGraphFamily plan // LayerPrefixGraphGood plan graph.val} =>
    weight graph.val.val)


def layerRowAllowed {C : Type u} {F : Type v} (profile : LayerIncomingProfile C F)
    (regime : LayerIncomingRegime) (f : F) : Prop :=
  profile.eligibleFrees f ∧ LayerIncomingRegime.casesOn (motive := fun _ => Prop) regime
    False (fun _ => True) (fun _ => ¬ profile.previousFrees f) False


abbrev LayerSourceRows {C : Type u} {F : Type v} {V : Type w}
    (profiles : V → LayerIncomingProfile C F) (regimes : V → LayerIncomingRegime) :=
  ∀ f, {target : V // layerRowAllowed (profiles target) (regimes target) f} → Prop


def layerDirectBit (regime : LayerIncomingRegime) : Bool :=
  LayerIncomingRegime.casesOn (motive := fun _ => Bool) regime true id id false

def layerSourceColumns {C : Type u} {F : Type v} {V : Type w}
    (profiles : V → LayerIncomingProfile C F) (regimes : V → LayerIncomingRegime)
    (rows : LayerSourceRows profiles regimes) : LayerIncomingConfiguration profiles :=
  fun target => ⟨⟨layerDirectBit (regimes target),
    fun f => ∃ member : layerRowAllowed (profiles target) (regimes target) f, rows f ⟨target, member⟩⟩,
    fun _ edge => edge.1.1⟩


theorem layer_configurations_finite {C : Type u} {F : Type v} {V : Type w}
    (vertices : FiniteListing V) (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F)
    (regimes : V → LayerIncomingRegime) :
    Finite {config : LayerIncomingConfiguration profiles // LayerRegimeConfigurationCompatible profiles regimes config} := by sorry

def layerKernel {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (weight : LayerIncomingConfiguration profiles → Int) : Int :=
  letI := layer_assignments_finite vertices profiles
  populationSum (fun regimes : {regimes : V → LayerIncomingRegime // LayerRegimeAssignmentEnabled profiles regimes} =>
    letI := layer_configurations_finite vertices frees profiles regimes.val
    layerRegimeAssignmentSign vertices regimes.val * populationSum
      (fun config : {config : LayerIncomingConfiguration profiles //
        LayerRegimeConfigurationCompatible profiles regimes.val config} => weight config.val))


def layerPrefixKernel {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int) : Int :=
  layerKernel (layerPlacedNodeListing cones frees plan) frees (layerPrefixProfile plan)
    (fun config => weight (layerPrefixGraphFromOptional plan
      ((layerIncomingOptionalEdgeLabels (layerPrefixProfile plan)).forward config)))


def layerWholeKernel {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (ret : Option F) (weight : LevelAssemblyData C F → Int) : Int :=
  letI := layer_positions_finite cones frees forest
  populationSum (fun position : FullLayerPosition cones frees forest =>
    layerPrefixKernel cones frees (fullLayerPositionPlan cones frees forest ret position)
      (fun graph => weight (fullLayerRawAssemblyData cones frees forest ret position graph)))


def layerEvaluator {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F)
    (weight : LevelAssemblyData C F → Int) : Int :=
  if ∀ c, ¬ allowed c → ∃ a, forest.val a = some c then layerWholeKernel cones frees forest ret weight else 0


theorem layer_rows_finite {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V)
    (frees : FiniteListing F) (profiles : V → LayerIncomingProfile C F) (regimes : V → LayerIncomingRegime) :
    Finite (LayerSourceRows profiles regimes) := by sorry

def layerRowKernel {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int) : Int :=
  let vertices := layerPlacedNodeListing cones frees plan
  let profiles := layerPrefixProfile plan
  letI := layer_assignments_finite vertices profiles
  populationSum (fun regimes : {regimes : LayerPlacedNode plan → LayerIncomingRegime //
      LayerRegimeAssignmentEnabled profiles regimes} =>
    letI := layer_rows_finite vertices frees profiles regimes.val
    layerRegimeAssignmentSign vertices regimes.val * populationSum (fun rows : LayerSourceRows profiles regimes.val =>
      weight (layerPrefixGraphFromOptional plan ((layerIncomingOptionalEdgeLabels profiles).forward
        (layerSourceColumns profiles regimes.val rows)))))


structure LayerSieveSpecification : Prop where
  column : ∀ {C : Type u} {F : Type v} (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F),
    letI := layer_regimes_finite
    populationSum (layerIncomingRegimeWeight profile bits) = if LayerColumnGood profile bits then 1 else 0
  configurations : ∀ {C : Type u} {F : Type v} {V : Type w} (vertices : FiniteListing V) (frees : FiniteListing F)
    (profiles : V → LayerIncomingProfile C F) (weight : LayerIncomingConfiguration profiles → Int),
    layerKernel vertices frees profiles weight = layerGoodMass vertices frees profiles weight
  prefixGraphs : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int),
    layerPrefixKernel cones frees plan weight = layerPrefixMass cones frees plan weight
  sourceRows : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F) (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int),
    layerRowKernel cones frees plan weight = layerPrefixKernel cones frees plan weight
  whole : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int),
    (∀ c, ¬ allowed c → ∃ a, forest.val a = some c) →
      layerWholeKernel cones frees forest ret weight = layerAssemblyMass cones frees forest allowed ret weight
  invalid : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int),
    (¬ ∀ c, ¬ allowed c → ∃ a, forest.val a = some c) →
      layerAssemblyMass cones frees forest allowed ret weight = 0
  evaluator : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) (weight : LevelAssemblyData C F → Int),
    layerEvaluator cones frees forest allowed ret weight = layerAssemblyMass cones frees forest allowed ret weight
  count : ∀ {C : Type u} {F : Type v} (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F),
    layerEvaluator cones frees forest allowed ret (fun _ => 1) = (Nat.card (FixedFocusLevelAssembly forest allowed ret) : Int)

theorem layer_sieve_package : LayerSieveSpecification.{u, v, w} := by sorry

end

end ReducibleFlow.Statement
