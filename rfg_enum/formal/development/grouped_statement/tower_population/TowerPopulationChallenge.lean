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
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c

def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b

def dropLoop (E : V → V → Prop) (x a b : V) : Prop :=
  E a b ∧ ¬ (a = x ∧ b = x)

end

section
universe u w
variable {V : Type u} {W : Type w}
abbrev Survivors (v : V) := {x : V // x ≠ v}

noncomputable def mergeMap (u v : V) (different : u ≠ v) : V → Survivors v := by
  classical
  exact fun x => if h : x = v then ⟨u, different⟩ else ⟨x, h⟩

def contractRelation (E : V → V → Prop) (u v : V) (different : u ≠ v)
    (a b : Survivors v) : Prop :=
  ∃ x y, E x y ∧ mergeMap u v different x = a ∧ mergeMap u v different y = b

end

section
universe u
variable {V : Type u}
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
universe u w
variable {V : Type u} {W : Type w}
def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

end

section
universe u
variable {V : Type u}
def SameSCC (E : V → V → Prop) (a b : V) : Prop :=
  Reach E a b ∧ Reach E b a

def deleteVertex (E : V → V → Prop) (x : V) (a b : V) : Prop :=
  a ≠ x ∧ b ≠ x ∧ E a b


def DeletedSCC (E : V → V → Prop) (root t v : V) : Prop :=
  v ≠ root ∧ SameSCC (deleteVertex E root) t v

def inside (E : V → V → Prop) (S : V → Prop) (a b : V) : Prop :=
  S a ∧ S b ∧ E a b


def ChildRegion (E : V → V → Prop) (S : V → Prop) (root t v : V) : Prop :=
  S v ∧ DeletedSCC (inside E S) root t v

inductive EntryHierarchy (E : V → V → Prop) : (V → Prop) → V → Prop where
  | node {S root}
      (rootIn : S root)
      (entry : ∀ u v, ¬ S u → S v → E u v → v = root)
      (header : V → V)
      (headerIn : ∀ t, S t → t ≠ root → ChildRegion E S root t (header t))
      (children : ∀ t, S t → t ≠ root →
        EntryHierarchy E (ChildRegion E S root t) (header t)) :
      EntryHierarchy E S root

inductive HierarchyDescent (E : V → V → Prop) (S : V → Prop) (root : V) :
    (V → Prop) → V → Prop where
  | self : HierarchyDescent E S root S root
  | child {P : V → Prop} {p t e : V}
      (parent : HierarchyDescent E S root P p)
      (member : P t) (different : t ≠ p)
      (headerIn : ChildRegion E P p t e)
      (certificate : EntryHierarchy E (ChildRegion E P p t) e) :
      HierarchyDescent E S root (ChildRegion E P p t) e

end

section
universe u
def TowerPhysicalJointCore {C : Type u} (E : C → C → Prop) (header : C) (marks : C → Prop) : Prop :=
  (∀ a,marks a → T1T2Collapse E a) ∧
  (∀ T b,HierarchyDescent E (fun _ => True) header T b →
    ¬ T header → (∀ a,T a → ¬ marks a) → ∃ a,T=fun b => b=a)

end

section
universe u w
variable {V : Type u} {W : Type w}
def StrongRootedGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ T1T2Collapse E h}

end

section
universe u
variable {V : Type u}
def Acyclic (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

end

section

structure MarkedTowerPhysicalLevelFrame (C : Type u) where
  quotient : Type u
  vertices : FiniteListing quotient
  root : quotient
  owner : C → quotient
  entry : quotient → C
  entryIn : ∀ q,owner (entry q)=q
  outer : StrongRootedGraph quotient root
  flat : Acyclic (deleteVertex outer.val root)
  singletonRoot : ∀ a,owner a=root → a=entry root

def MarkedTowerPhysicalCellFat {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
    (q : frame.quotient) : Prop :=
  ∃ a b,frame.owner a=q ∧ frame.owner b=q ∧ a≠b

end

section
universe u v
variable {V : Type u} {Q : Type v}
abbrev SelfcoreTowerCell (label : V → Q) (q : Q) := {a : V // label a=q}

abbrev SelfcoreTowerArc (outer : Q → Q → Prop) := {pair : Q × Q // outer pair.1 pair.2}

end

section

inductive MarkedTowerPhysicalTreeCode : Type u → Type (u+1) where
  | node {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
      (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
        {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
      (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
        MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))) :
      MarkedTowerPhysicalTreeCode C

noncomputable def markedTowerPhysicalTreeRelation {C : Type u} :
    MarkedTowerPhysicalTreeCode C → C → C → Prop
  | .node frame sources children => fun a b =>
    (∃ q,∃ ha : frame.owner a=q,∃ hb : frame.owner b=q,∃ fat : MarkedTowerPhysicalCellFat frame q,
      markedTowerPhysicalTreeRelation (children q fat) (some ⟨a,ha⟩) (some ⟨b,hb⟩)) ∨
    (frame.owner a≠frame.owner b ∧ b=frame.entry (frame.owner b) ∧
      ∃ arc : SelfcoreTowerArc frame.outer.val,∃ ha : frame.owner a=arc.val.1,
        arc.val.2=frame.owner b ∧ (sources arc).val ⟨a,ha⟩)

def markedTowerPhysicalTreePins {C : Type u} :
    MarkedTowerPhysicalTreeCode C → C → (C → Prop) → Prop
  | .node frame _ children => fun header marks => frame.entry frame.root=header ∧
    ∀ q fat,markedTowerPhysicalTreePins (children q fat)
      (some ⟨frame.entry q,frame.entryIn q⟩)
      (fun v => match v with
        | none => False
        | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)

end

section
universe u
variable {C : Type u}
def MarkedTowerFiniteEntryOwner (C : Type u) :=
  {owner : C → C // ∀ a,owner (owner a)=owner a}

abbrev MarkedTowerFiniteEntrySlot (owner : MarkedTowerFiniteEntryOwner C) :=
  {a : C // owner.val a=a}

abbrev MarkedTowerFiniteEntryLevel (C : Type u) :=
  Sigma (fun owner : MarkedTowerFiniteEntryOwner C =>
    Sigma (fun root : MarkedTowerFiniteEntrySlot owner =>
      {outer : StrongRootedGraph (MarkedTowerFiniteEntrySlot owner) root //
        Acyclic (deleteVertex outer.val root) ∧ ∀ a,owner.val a=root.val → a=root.val}))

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
def MarkedTowerPhysicalTreeBodyAdmissible {C : Type u} : MarkedTowerPhysicalTreeCode C → Prop
  | .node frame sources children => ∀ q fat,
    (Strong (fun a b : SelfcoreTowerCell frame.owner q =>
      markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ∧
    Loopless (fun a b : SelfcoreTowerCell frame.owner q =>
      markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ∧
    T1T2Collapse (fun a b : SelfcoreTowerCell frame.owner q =>
      markedTowerPhysicalTreeRelation (children q fat) (some a) (some b)) ⟨frame.entry q,frame.entryIn q⟩) ∧
    MarkedTowerPhysicalTreeBodyAdmissible (children q fat)

end

section
universe u
variable {V : Type u}
def inducedRelation (E : V → V → Prop) (S : V → Prop)
    (a b : {v : V // S v}) : Prop := E a.val b.val

structure LevelMarkedFlatSpec (E : V → V → Prop) (h : V) (seeds : V → Prop) (ret : Option V) : Prop where
  seedNonroot : ∀ s, seeds s → s ≠ h
  properReturn : ∀ r, ret = some r → h ≠ r ∧ ¬ seeds r
  strong : Strong E
  flat : Acyclic (deleteVertex E h)
  loopless : Loopless E
  marked : ∀ s, seeds s → T1T2Collapse E s
  physical : ∀ r, ret = some r → Strong (inducedRelation E (fun v => v ≠ r)) ∧
    (∀ v, E r v ↔ v = h)

end

section
universe u
def MarkedTowerPhysicalTreeNativeLevels {C : Type u} :
    MarkedTowerPhysicalTreeCode C → (C → Prop) → Option C → Prop
  | .node frame sources children => fun marks ret =>
    LevelMarkedFlatSpec frame.outer.val frame.root
      (fun q => q≠frame.root ∧ ((∃ a,marks a ∧ frame.owner a=q) ∨ MarkedTowerPhysicalCellFat frame q))
      (ret.map frame.owner) ∧
    ∀ q fat,MarkedTowerPhysicalTreeNativeLevels (children q fat)
      (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)
      (some none)

end

section
universe u v
variable {V : Type u}
def returnRelation (E : V → V → Prop) (S : V → Prop) (b : {w // S w}) :
    Option {w // S w} → Option {w // S w} → Prop
  | some a, some d => E a.val d.val
  | some a, none => ∃ w, ¬ S w ∧ E a.val w
  | none, some d => d = b
  | none, none => False

end

section
universe u
def MarkedTowerPhysicalTreeFaithfulReturns {C : Type u} : MarkedTowerPhysicalTreeCode C → Prop
  | .node frame sources children =>
    ∀ q fat,
      markedTowerPhysicalTreeRelation (children q fat)=
        returnRelation (markedTowerPhysicalTreeRelation (.node frame sources children))
          (fun a => frame.owner a=q) ⟨frame.entry q,frame.entryIn q⟩ ∧
      MarkedTowerPhysicalTreeFaithfulReturns (children q fat)

noncomputable def markedTowerPhysicalTreeInternal {C : Type u}
    (frame : MarkedTowerPhysicalLevelFrame C)
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q))) (a b : C) : Prop :=
  ∃ q,∃ ha : frame.owner a=q,∃ hb : frame.owner b=q,∃ fat : MarkedTowerPhysicalCellFat frame q,
    markedTowerPhysicalTreeRelation (children q fat) (some ⟨a,ha⟩) (some ⟨b,hb⟩)

def MarkedTowerPhysicalTreeIndependentCoreCells {C : Type u} :
    MarkedTowerPhysicalTreeCode C → (C → Prop) → Prop
  | .node frame _ children => fun marks =>
    (∀ q,q≠frame.root → ∀ S e,
      HierarchyDescent (markedTowerPhysicalTreeInternal frame children) (fun a => frame.owner a=q) (frame.entry q) S e →
      (∀ a,S a → ¬ marks a) → ∃ a,S=fun b => b=a) ∧
    ∀ q fat,MarkedTowerPhysicalTreeIndependentCoreCells (children q fat)
      (fun v => match v with | none => False | some a => marks a.val ∧ a≠⟨frame.entry q,frame.entryIn q⟩)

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
theorem mem_uniqueList {a : A} {xs : List A} : a ∈ uniqueList xs ↔ a ∈ xs := by sorry

noncomputable def listingFromCover (xs : List A) (complete : ∀ a, a ∈ xs) : FiniteListing A :=
  ⟨uniqueList xs, uniqueList_nodup xs, fun a => mem_uniqueList.mpr (complete a)⟩

noncomputable def subtypeListing (listing : FiniteListing A) (P : A → Prop) :
    FiniteListing {a // P a} :=
  listingFromCover (subtypeVertices P listing.elements)
    (subtypeVertices_complete listing.elements (fun a _ => listing.complete a))

end

section
universe u
variable {C : Type u}
noncomputable def markedTowerFiniteEntryLevelFrame (vertices : FiniteListing C)
    (level : MarkedTowerFiniteEntryLevel C) : MarkedTowerPhysicalLevelFrame C where
  quotient := MarkedTowerFiniteEntrySlot level.fst
  vertices := subtypeListing vertices (fun a => level.fst.val a=a)
  root := level.snd.fst
  owner a := ⟨level.fst.val a,level.fst.property a⟩
  entry a := a.val
  entryIn a := Subtype.ext a.property
  outer := level.snd.snd.val
  flat := level.snd.snd.property.1
  singletonRoot a same := level.snd.snd.property.2 a (congrArg Subtype.val same)

end

section
universe u w
variable {A : Type u} {B : Type w}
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
variable {C : Type u}
noncomputable def MarkedTowerFinitePhysicalCodes : Nat → {C : Type u} → FiniteListing C → Type u
  | 0,_,_ => PEmpty
  | fuel+1,D,vertices => Sigma (fun level : MarkedTowerFiniteEntryLevel D =>
      let frame := markedTowerFiniteEntryLevelFrame vertices level
      (∀ arc : SelfcoreTowerArc frame.outer.val,
        {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a}) ×
      (∀ q : {q : frame.quotient // MarkedTowerPhysicalCellFat frame q},
        MarkedTowerFinitePhysicalCodes fuel (optionListing (subtypeListing vertices (fun a => frame.owner a=q.val)))))

noncomputable def markedTowerFinitePhysicalCodesDecode : (fuel : Nat) → {C : Type u} →
    (vertices : FiniteListing C) → MarkedTowerFinitePhysicalCodes fuel vertices → MarkedTowerPhysicalTreeCode C
  | 0,_,_,code => PEmpty.elim code
  | fuel+1,_,vertices,code =>
      let frame := markedTowerFiniteEntryLevelFrame vertices code.fst
      .node frame code.snd.1 (fun q fat => markedTowerFinitePhysicalCodesDecode fuel
        (optionListing (subtypeListing vertices (fun a => frame.owner a=q))) (code.snd.2 ⟨q,fat⟩))

noncomputable def MarkedTowerFiniteIndependentNativePopulation (fuel : Nat)
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C) :=
  {code : MarkedTowerFinitePhysicalCodes fuel vertices //
    let physical := markedTowerFinitePhysicalCodesDecode fuel vertices code
    MarkedTowerPhysicalTreeNativeLevels physical marks ret ∧
      MarkedTowerPhysicalTreeBodyAdmissible physical ∧ MarkedTowerPhysicalTreeFaithfulReturns physical ∧
        markedTowerPhysicalTreePins physical header marks ∧ MarkedTowerPhysicalTreeIndependentCoreCells physical marks}

end

section
universe u w
variable {A : Type u} {B : Type w}
theorem nodup_map_on {xs : List A} {f : A → B} (nodup : xs.Nodup)
    (injective : ∀ a, a ∈ xs → ∀ b, b ∈ xs → f a = f b → a = b) :
    (xs.map f).Nodup := by sorry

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

end

section
universe u
abbrev TowerGraphs (C : Type u) (header : C) (marks : C → Prop) :=
  {graph : StrongRootedGraph C header // TowerPhysicalJointCore graph.val header marks}


theorem tower_graphs_finite {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    Finite (TowerGraphs C header marks) := by sorry

def towerGraphMass {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (weight : (C → C → Prop) → Int) : Int :=
  letI := tower_graphs_finite vertices header marks
  populationSum (fun graph : TowerGraphs C header marks => weight graph.val.val)


abbrev TowerTrees {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) :=
  MarkedTowerFiniteIndependentNativePopulation (2*vertices.elements.length+1) vertices header marks none


theorem tower_trees_finite {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) :
    Finite (TowerTrees vertices header marks) := by sorry

def towerGraph {C : Type u} (vertices : FiniteListing C) {header : C} {marks : C → Prop}
    (tree : TowerTrees vertices header marks) : C → C → Prop :=
  markedTowerPhysicalTreeRelation
    (markedTowerFinitePhysicalCodesDecode (2*vertices.elements.length+1) vertices tree.val)

def towerTreeMass {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (weight : (C → C → Prop) → Int) : Int :=
  letI := tower_trees_finite vertices header marks
  populationSum (fun tree : TowerTrees vertices header marks => weight (towerGraph vertices tree))


inductive TowerDepth : {C : Type u} → MarkedTowerPhysicalTreeCode C → Nat → Prop where
  | node {C : Type u} (frame : MarkedTowerPhysicalLevelFrame C)
      (sources : ∀ arc : SelfcoreTowerArc frame.outer.val,
        {selected : SelfcoreTowerCell frame.owner arc.val.1 → Prop // ∃ a,selected a})
      (children : ∀ q, MarkedTowerPhysicalCellFat frame q →
        MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
      {fuel : Nat} (nested : ∀ q fat, TowerDepth (children q fat) fuel) :
      TowerDepth (.node frame sources children) (fuel+1)


structure TowerPopulationSpecification : Prop where
  localGrammar : ∀ {C : Type u} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (header : C) (marks : C → Prop),
    MarkedTowerPhysicalTreeBodyAdmissible code → MarkedTowerPhysicalTreeFaithfulReturns code →
    markedTowerPhysicalTreePins code header marks →
    (TowerPhysicalJointCore (markedTowerPhysicalTreeRelation code) header marks ↔
      MarkedTowerPhysicalTreeNativeLevels code marks none ∧ MarkedTowerPhysicalTreeIndependentCoreCells code marks)
  decode : ∀ {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop),
    ∃ decoder : TowerTrees vertices header marks → TowerGraphs C header marks,
      (∀ tree, (decoder tree).val.val=towerGraph vertices tree) ∧ Function.Bijective decoder
  arbitrary : ∀ {C : Type u} (vertices : FiniteListing C) (code : MarkedTowerPhysicalTreeCode C)
    (header : C) (marks : C → Prop),
    MarkedTowerPhysicalTreeBodyAdmissible code → MarkedTowerPhysicalTreeFaithfulReturns code →
    markedTowerPhysicalTreePins code header marks → MarkedTowerPhysicalTreeNativeLevels code marks none →
    MarkedTowerPhysicalTreeIndependentCoreCells code marks →
      TowerDepth code (2*vertices.elements.length+1) ∧
      ∃ tree : TowerTrees vertices header marks, towerGraph vertices tree=markedTowerPhysicalTreeRelation code
  weighted : ∀ {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (weight : (C → C → Prop) → Int),
    towerTreeMass vertices header marks weight=towerGraphMass vertices header marks weight
  count : ∀ {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop),
    Nat.card (TowerTrees vertices header marks)=Nat.card (TowerGraphs C header marks)

theorem tower_population_package : TowerPopulationSpecification.{u} := by sorry

end

end ReducibleFlow.Statement
