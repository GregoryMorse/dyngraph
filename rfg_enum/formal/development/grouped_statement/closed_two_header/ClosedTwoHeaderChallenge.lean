module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Init.GrindInstances.Ring.Fin

/-! Independent mathematical interface under development; not a whole-paper release. -/
@[expose] public section
noncomputable section
universe u v w

section NativeArithmeticInstances
attribute [local instance 2000] Zero.ofOfNat0 One.ofOfNat1 instPowNat
namespace ReducibleFlow.Formal
open Classical
section
variable {V : Type u}
def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b

def dropLoop (E : V → V → Prop) (x a b : V) : Prop :=
  E a b ∧ ¬ (a = x ∧ b = x)

abbrev Survivors (v : V) := {x : V // x ≠ v}

noncomputable def mergeMap (u v : V) (different : u ≠ v) : V → Survivors v := by
  classical
  exact fun x => if h : x = v then ⟨u, different⟩ else ⟨x, h⟩

def contractRelation (E : V → V → Prop) (u v : V) (different : u ≠ v)
    (a b : Survivors v) : Prop :=
  ∃ x y, E x y ∧ mergeMap u v different x = a ∧ mergeMap u v different y = b

inductive T1T2Collapse : {V : Type u} → (V → V → Prop) → V → Prop where
  | terminal {V : Type u} {E : V → V → Prop} {root : V}
      (single : ∀ v, v = root) (empty : ∀ a b, ¬ E a b) : T1T2Collapse E root
  | loop {V : Type u} {E : V → V → Prop} {root x : V}
      (edge : E x x) (rest : T1T2Collapse (dropLoop E x) root) : T1T2Collapse E root
  | merge {V : Type u} {E : V → V → Prop} {root u v : V}
      (edge : E u v) (different : u ≠ v) (notRoot : root ≠ v)
      (unique : ∀ x, E x v → x = u)
      (rest : T1T2Collapse (contractRelation E u v different) ⟨root, notRoot⟩) :
      T1T2Collapse E root

def RootSubsetGraph (V : Type u) (selected : V → Prop) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ ∀ h, selected h → T1T2Collapse E h}

def AnchoredBlock (V : Type u) (h a : V) :=
  {selected : V → Prop // ¬ selected h ∧ selected a}

def TwoHeaderStrongGraph (V : Type u) (a b : V) :=
  {E : V → V → Prop // Loopless E ∧ Strong E ∧ T1T2Collapse E a ∧ T1T2Collapse E b}

def AtLeastTwoPredecessors (E : V → V → Prop) (v : V) : Prop :=
  ∃ p q, E p v ∧ E q v ∧ p ≠ q

structure TwoRootTerminal (E : V → V → Prop) (a b : V) : Prop where
  distinct : a ≠ b
  loopless : Loopless E
  strong : Strong E
  atFirst : T1T2Collapse E a
  atSecond : T1T2Collapse E b
  ordinary : ∀ v, v ≠ a → v ≠ b → AtLeastTwoPredecessors E v

def ExactlyTwoPredecessors (E : V → V → Prop) (v : V) : Prop :=
  ∃ p q, E p v ∧ E q v ∧ p ≠ q ∧ ∀ r, E r v → r = p ∨ r = q

def ExactlyOnePredecessor (E : V → V → Prop) (v : V) : Prop :=
  ∃ p, E p v ∧ ∀ q, E q v → q = p


abbrev OrdinaryTwoMark (a b : V) := {v : V // v ≠ a ∧ v ≠ b}

noncomputable def subtypeVertices (S : V → Prop) (vertices : List V) :
    List {v : V // S v} := by
  classical
  exact vertices.filterMap (fun v => if h : S v then some ⟨v, h⟩ else none)

theorem subtypeVertices_complete {S : V → Prop} (vertices : List V)
    (cover : ∀ v, S v → v ∈ vertices) :
    ∀ w : {v : V // S v}, w ∈ subtypeVertices S vertices := by sorry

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

end

def sortedMassList (weights : List Nat) : List Nat :=
  weights.mergeSort (fun a b => decide (a ≤ b))

def uniqueMassValues : List Nat → List Nat
  | [] => []
  | w :: weights => if w ∈ uniqueMassValues weights then uniqueMassValues weights else w :: uniqueMassValues weights

def sortedMassValues (weights : List Nat) : List Nat := sortedMassList (uniqueMassValues weights)

abbrev MassValueClass (weights : List Nat) := {w : Nat // w ∈ weights}

theorem mem_sorted_mass_values {w : Nat} (weights : List Nat) :
    w ∈ sortedMassValues weights ↔ w ∈ weights := by sorry

abbrev TwoRootTerminalGraph (V : Type u) (a b : V) :=
  {E : V → V → Prop // TwoRootTerminal E a b}

theorem sorted_mass_values_nodup (weights : List Nat) : (sortedMassValues weights).Nodup := by sorry

section
variable {C : Type w}
def expandMassHistogram (labels : List C) (mass : C → Nat) (counts : C → Nat) : List Nat :=
  labels.flatMap (fun c => List.replicate (counts c) (mass c))

end

def compactMassRemainder (weights selected : List Nat) : List Nat :=
  sortedMassList (expandMassHistogram (sortedMassValues weights) id
    (fun w => weights.count w - selected.count w))

section
variable {V : Type u}
noncomputable def ordinaryTwoMarkListing (vertices : FiniteListing V) (a b : V) :
    FiniteListing (OrdinaryTwoMark a b) := subtypeListing vertices _

end

section
variable {A : Type u} {B : Type w}
theorem nodup_map_on {xs : List A} {f : A → B} (nodup : xs.Nodup)
    (injective : ∀ a, a ∈ xs → ∀ b, b ∈ xs → f a = f b → a = b) :
    (xs.map f).Nodup := by sorry

end

def massValueClassListing (weights : List Nat) : FiniteListing (MassValueClass weights) where
  elements := (sortedMassValues weights).attach.map (fun w =>
    ⟨w.val, (mem_sorted_mass_values weights).mp w.property⟩)
  nodup := by
    have attached : (sortedMassValues weights).attach.Nodup := by
      apply List.Pairwise.of_map (S := fun a b : Nat => a ≠ b) Subtype.val
        (fun _ _ different same => different (congrArg Subtype.val same))
      rw [List.attach_map_subtype_val]
      exact sorted_mass_values_nodup weights
    apply nodup_map_on attached
    intro a _ b _ same
    exact Subtype.ext (congrArg (fun w : MassValueClass weights => w.val) same)
  complete w := by
    apply List.mem_map.mpr
    let representative : {w // w ∈ sortedMassValues weights} :=
      ⟨w.val, (mem_sorted_mass_values weights).mpr w.property⟩
    exact ⟨representative, List.mem_attach _ representative, rfl⟩

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
def moment (n s : Nat) : Nat :=
  Nat.card (RootSubsetGraph (Fin n) (fun h => h.val < s))

abbrev GroupedMassChoice (weights : List Nat) :=
  ∀ w : MassValueClass weights, Fin (weights.count w.val+1)

def groupedMassExpansion (weights : List Nat) (counts : GroupedMassChoice weights) : List Nat :=
  expandMassHistogram (massValueClassListing weights).elements Subtype.val (fun w => (counts w).val)

def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

instance grouped_mass_choices_finite (weights : List Nat) : Finite (GroupedMassChoice weights) := by sorry

instance grouped_mass_classes_finite (weights : List Nat) : Finite (MassValueClass weights) := by sorry

def populationProduct {A : Type u} [Finite A] {R : Type v} [CommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∏ a, weight a

def groupedMassMultiplicity (weights : List Nat) (counts : GroupedMassChoice weights) : Int :=
  populationProduct (fun w : MassValueClass weights => ((weights.count w.val).choose (counts w).val : Int))


def groupedMassPairEvaluation (weights : List Nat) (value : List Nat → List Nat → Int) : Int :=
  populationSum (fun counts : GroupedMassChoice weights =>
    let selected := sortedMassList (groupedMassExpansion weights counts)
    groupedMassMultiplicity weights counts*value selected (compactMassRemainder weights selected))

def groupedMassMoment (weights : List Nat) (counts : GroupedMassChoice weights) (weight : Nat → Nat) : Nat :=
  populationSum (fun w : MassValueClass weights => (counts w).val*weight w.val)


def groupedProtectedMassFactor (root : Nat) (weights : List Nat) (counts : GroupedMassChoice weights) : Int :=
  (-1 : Int)^(weights.length-groupedMassMoment weights counts (fun _ => 1)) *
    ((if weights.length=0 then 1 else (2^root-1) *
      ((2^root-1)+groupedMassMoment weights counts (fun w => 2^w-1))^(weights.length-1) *
        2^(groupedMassMoment weights counts id) : Nat) : Int)


def groupedProtectedMassKernel (root : Nat) (weights : List Nat) (total : Nat) : Int :=
  populationSum (fun counts : GroupedMassChoice weights => groupedMassMultiplicity weights counts *
    (if root+groupedMassMoment weights counts id=total then groupedProtectedMassFactor root weights counts else 0))

def groupedMassFactor (weights : List Nat) (counts : GroupedMassChoice weights) : Int :=
  (-1 : Int)^(weights.length-groupedMassMoment weights counts (fun _ => 1)) *
    ((if weights.length=1 then groupedMassMoment weights counts (fun _ => 1) else
      groupedMassMoment weights counts (fun w => 2^w-1)^(weights.length-2) *
        groupedMassMoment weights counts (fun w => (2^w-1)*2^(groupedMassMoment weights counts id-w)) : Nat) : Int)


def groupedMassKernel (weights : List Nat) (total : Nat) : Int :=
  populationSum (fun counts : GroupedMassChoice weights => groupedMassMultiplicity weights counts *
    (if groupedMassMoment weights counts id=total then groupedMassFactor weights counts else 0))

def groupedMassAssemblyFuel : Nat → List Nat → (List Nat → Int) → Int
  | 0, [], value => value []
  | 0, _::_, _ => 0
  | _+1, [], value => value []
  | fuel+1, head::tail, value =>
    groupedMassPairEvaluation tail (fun retained remainder =>
      ((List.finRange (head+retained.sum+1)).map (fun total =>
        groupedMassKernel (sortedMassList (head::retained)) total.val *
          groupedMassAssemblyFuel fuel remainder (fun state => value (sortedMassList (total.val::state))))).sum)

def groupedMassAssembly (weights : List Nat) (value : List Nat → Int) : Int :=
  groupedMassAssemblyFuel weights.length weights value

def groupedSingleProtectedAssembly (root : Nat) (weights : List Nat)
    (value : Nat → List Nat → Int) : Int :=
  groupedMassPairEvaluation weights (fun retained remainder =>
    ((List.finRange (root+retained.sum+1)).map (fun total =>
      groupedProtectedMassKernel root retained total.val * groupedMassAssembly remainder (value total.val))).sum)

def groupedTwoProtectedAssembly (first second : Nat) (weights : List Nat)
    (value : Nat → Nat → List Nat → Int) : Int :=
  groupedMassPairEvaluation weights (fun retained remainder =>
    ((List.finRange (first+retained.sum+1)).map (fun total =>
      groupedProtectedMassKernel first retained total.val *
        groupedSingleProtectedAssembly second remainder (value total.val))).sum)

def twoHeaderMassCoordinates (first second : Nat) (weights : List Nat) : Option (Option (Fin weights.length)) → Nat :=
  Option.rec first (fun rest => Option.rec second (fun i => weights[i.val]'i.isLt) rest)

abbrev ClosedFanLookup := ∀ (V : Type) [Finite V], (V → Nat) → V → V → V → Nat


structure TerminalSpecification : Prop where
  structureTheorem : ∀ n (E : Fin n → Fin n → Prop) a b, TwoRootTerminal E a b →
    ExactlyOnePredecessor E a ∧ ExactlyOnePredecessor E b ∧
    (∀ v, v ≠ a → v ≠ b → ExactlyTwoPredecessors E v) ∧ (∀ root, T1T2Collapse E root)
  count : ∀ n (a b : Fin n), b ≠ a →
    Nat.card {E : Fin n → Fin n → Prop // TwoRootTerminal E a b} =
      (n-2).factorial * 3^(n-2)


section
variable {V : Type u} [Finite V]
def ordinaryListing (V : Type u) [Finite V] : FiniteListing V := by
  classical
  letI := Fintype.ofFinite V
  exact ⟨Finset.univ.toList,Finset.nodup_toList _,by intro v; simp⟩

end

section
variable {V : Type u} [Finite V]
instance finiteFanBlocks [Finite V] (a b : V) : Finite (AnchoredBlock V a b) := by sorry

end

section
variable {V : Type u} [Finite V]
def fanEndpoint (root : V) (fallback : Nat) (observe : V → Nat) : Nat :=
  if Nat.card {v : V // v≠root}=0 then fallback else
    (Nat.card {v : V // v≠root}-1).factorial *
      populationSum (fun v : {v : V // v≠root} => observe v.val)

end

section
variable {V : Type u} [Finite V]
def flatFanMass (capacity : V → Nat) (a b : V) (different : b≠a)
    (observe : V → Nat) : Nat :=
  capacity a^(Nat.card V-1) *
    populationProduct (fun v : {v : V // v≠a} => capacity v.val) *
    fanEndpoint (⟨b,different⟩ : {v : V // v≠a}) (observe b) (fun v => observe v.val)

end

def closedFanBlock (prior : ClosedFanLookup) {V : Type} [Finite V] (capacity : V → Nat)
    {a b : V} (block : AnchoredBlock V a b) (observe : V → Nat) : Nat :=
  let outside := {v : V // ¬block.val v}
  let first : outside := ⟨a,block.property.1⟩
  capacity a^Nat.card outside *
    populationProduct (fun v : {v : outside // v≠first} => capacity v.val.val) *
    populationSum (fun entry : {v : V // block.val v} =>
      populationSum (fun p : {v : V // block.val v} =>
        prior {v : V // block.val v} (fun v => capacity v.val) entry ⟨b,block.property.2⟩ p *
          fanEndpoint first (capacity entry.val*observe entry.val+capacity p.val*observe p.val)
            (fun v => (capacity entry.val+capacity p.val)*observe v.val)))

def closedFanStep (prior : ClosedFanLookup) : ClosedFanLookup :=
  fun V _ capacity a b p => if different : b≠a then
    flatFanMass capacity a b different (fun v => if v=p then 1 else 0) +
      populationSum (fun block : AnchoredBlock V a b =>
        closedFanBlock prior capacity block (fun v => if v=p then 1 else 0)) else 0


def closedFanFuel (fuel : Nat) : ClosedFanLookup :=
  Nat.rec (fun _ _ _ _ _ _ => 0) (fun _ prior => closedFanStep prior) fuel


def closedFanPredecessor {V : Type} [Finite V] (capacity : V → Nat) (a b p : V) : Nat :=
  closedFanFuel (Nat.card V) V capacity a b p

def closedFanTotal {V : Type} [Finite V] (capacity : V → Nat) (a b : V) : Nat :=
  populationSum (fun p : V => closedFanPredecessor capacity a b p)

def closedTwoHeaderTerminal (first second : Nat) (weights : List Nat) : Nat :=
  closedFanTotal (fun v => 2^(twoHeaderMassCoordinates first second weights v)-1) none (some none)

def closedTwoHeaderFuel : Nat → Nat → Nat → List Nat → Int
  | 0, _, _, _ => 0
  | fuel+1, first, second, weights =>
    (closedTwoHeaderTerminal first second weights : Int) +
      groupedTwoProtectedAssembly first second weights (fun left right state =>
        if state.length<weights.length then
          (-1 : Int)^((2+weights.length)-(2+state.length)+1)*closedTwoHeaderFuel fuel left right state else 0)


def closedTwoHeaderMass (first second : Nat) (weights : List Nat) : Nat :=
  (closedTwoHeaderFuel (weights.length+1) first second weights).toNat

def closedCanonicalTwoHeaderMass (first second : Nat) (weights : List Nat) : Nat :=
  if first≤second then closedTwoHeaderMass first second (sortedMassList weights)
  else closedTwoHeaderMass second first (sortedMassList weights)

section
variable {V : Type u} [Finite V]
instance finiteTwoRootGraphs [Finite V] (a b : V) : Finite (TwoHeaderStrongGraph V a b) := by sorry

end

section
variable {V : Type u} [Finite V]
def massWeight (capacity : V → Nat) (E : V → V → Prop) : Nat :=
  populationProduct (fun v => capacity v ^ Nat.card {w : V // E v w})

end

section
variable {V : Type u} [Finite V]
def twoRootMass (capacity : V → Nat) (a b : V) : Nat :=
  populationSum (fun graph : TwoHeaderStrongGraph V a b => massWeight capacity graph.val)

end

section
variable {V : Type u} [Finite V]
instance finiteTerminalGraphs [Finite V] (a b : V) : Finite {E : V → V → Prop // TwoRootTerminal E a b} := by sorry

end

section
variable {V : Type u} [Finite V]
def predecessorMass (capacity : V → Nat) (a b p : V) : Nat :=
  populationSum (fun graph : TwoRootTerminalGraph V a b =>
    if graph.val p a then massWeight capacity graph.val else 0)

end

section
variable {V : Type u} [Finite V]
def terminalMass (capacity : V → Nat) (a b : V) : Nat :=
  populationSum (fun graph : {E : V → V → Prop // TwoRootTerminal E a b} => massWeight capacity graph.val)

end

section
variable {V : Type u} [Finite V]
def fanBlockMass (capacity : V → Nat) {a b : V} (block : AnchoredBlock V a b)
    (observe : V → Nat) : Nat :=
  let outside := {v : V // ¬block.val v}
  let first : outside := ⟨a,block.property.1⟩
  capacity a^Nat.card outside *
    populationProduct (fun v : {v : outside // v≠first} => capacity v.val.val) *
    populationSum (fun entry : {v : V // block.val v} =>
      populationSum (fun p : {v : V // block.val v} =>
        predecessorMass (fun v : {v : V // block.val v} => capacity v.val)
          entry ⟨b,block.property.2⟩ p *
        fanEndpoint first (capacity entry.val*observe entry.val+capacity p.val*observe p.val)
          (fun v => (capacity entry.val+capacity p.val)*observe v.val)))

end

section
variable {V : Type u} [Finite V]
structure FanSpecification : Prop where
  recurrence : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b p : V) (different : b≠a),
    predecessorMass capacity a b p = flatFanMass capacity a b different (fun v => if v=p then 1 else 0) +
      populationSum (fun block : AnchoredBlock V a b =>
        fanBlockMass capacity block (fun v => if v=p then 1 else 0))
  decreases : ∀ (V : Type) [Finite V] (a b : V) (block : AnchoredBlock V a b),
    Nat.card {v : V // block.val v}<Nat.card V
  total : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b : V),
    populationSum (fun p => predecessorMass capacity a b p)=terminalMass capacity a b

end

structure ClosedFanSpecification : Prop where
  structureAndCount : TerminalSpecification
  fan : FanSpecification
  fuel : ∀ fuel (V : Type) [Finite V] (capacity : V → Nat) (a b p : V), Nat.card V≤fuel →
    closedFanFuel fuel V capacity a b p=predecessorMass capacity a b p
  total : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b : V),
    closedFanTotal capacity a b=terminalMass capacity a b

structure ClosedTwoHeaderSpecification : Prop where
  terminal : ClosedFanSpecification
  protectedRootOnly : ∀ root total,groupedProtectedMassKernel root [] total=if total=root then 1 else 0
  fuel : ∀ fuel first second weights,weights.length+1≤fuel →
    closedTwoHeaderFuel fuel first second weights=
      (twoRootMass (fun v => 2^(twoHeaderMassCoordinates first second weights v)-1) none (some none) : Int)
  count : ∀ first second weights,closedTwoHeaderMass first second weights=
    twoRootMass (fun v => 2^(twoHeaderMassCoordinates first second weights v)-1) none (some none)
  allLabels : ∀ (V : Type) [Finite V] (mass : V → Nat) (a b : V),a≠b →
    closedCanonicalTwoHeaderMass (mass a) (mass b)
      ((ordinaryTwoMarkListing (ordinaryListing V) a b).elements.map (fun v => mass v.val))=
      twoRootMass (fun v => 2^(mass v)-1) a b
  nonnegative : ∀ fuel first second weights,weights.length+1≤fuel → 0≤closedTwoHeaderFuel fuel first second weights
  secondMoment : ∀ n,2≤n → closedCanonicalTwoHeaderMass 1 1 (List.replicate (n-2) 1)=moment n 2

theorem closed_two_header_package : ClosedTwoHeaderSpecification := by sorry

end ReducibleFlow.Statement
