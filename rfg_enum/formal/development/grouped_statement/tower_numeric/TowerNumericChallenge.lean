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
def bitValue : Bool → Nat
  | false => 0
  | true => 1

end

section

abbrev MarkedTowerNumericWTable := ∀ _size _marks : Nat,Bool → (depth : Nat) → (Fin depth → Nat) → Nat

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
def boolListing : FiniteListing Bool where
  elements := [false, true]
  nodup := by simp
  complete := by intro b; cases b <;> simp

end

section

abbrev MarkedTowerNumericChildRow := Nat × Nat × Bool

def markedTowerReturnedArithmeticChildCandidates (plain marks : Nat) : List MarkedTowerNumericChildRow :=
  (List.range (plain+marks+1)).flatMap (fun size =>
    (List.range (marks+1)).flatMap (fun marked => boolListing.elements.map (fun bit => (size,marked,bit))))

end

section
universe u
structure MarkedTowerNumericReturnedProfileLoop (plain marks : Nat) where
  sing : Nat
  sigma : Nat
  children : List MarkedTowerNumericChildRow
  plainTotal : sing+1+(children.map (fun row => row.1-row.2.1)).sum=plain
  markTotal : sigma+(children.map (fun row => row.2.1)).sum=marks
  guards : ∀ row ∈ children,2≤row.1 ∧ bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1

end

section
universe u
variable {V : Type u}
def Binomial : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => Binomial n k + Binomial n (k + 1)

end

section

def markedTowerNumericWParentLabelFactor (size marks : Nat) (entryMarked : Bool) (sigma sing : Nat) : Nat :=
  Binomial (size-marks) (sing+bitValue (!entryMarked))*
    Binomial (marks-bitValue entryMarked) sigma*(if entryMarked then 1 else sing+1)

abbrev LevelBoundedDegreeShot (k : Nat) := Fin (k + 1) × Bool

abbrev LevelChildDegreeWord (parentSize chi : Nat) := Fin chi → LevelBoundedDegreeShot parentSize

def markedTowerOrderedNumericParentSize {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) : Nat :=
  loop.sing+loop.sigma+loop.children.length+1

abbrev MarkedTowerOrderedNumericFullKey {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) :=
  LevelChildDegreeWord (markedTowerOrderedNumericParentSize loop) loop.children.length ×
    Fin (markedTowerOrderedNumericParentSize loop+1)

def markedTowerOrderedNumericFullKeySourceInputs {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (key : MarkedTowerOrderedNumericFullKey loop)
    (i : Fin loop.children.length) : Nat×Bool :=
  ((key.1 i).1.val-bitValue (key.1 i).2,(key.1 i).2)


end

section
universe u
variable {V : Type u}
theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by sorry

def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

def levelChildDegreeWordShots {parentSize chi : Nat} (word : LevelChildDegreeWord parentSize chi) : Nat :=
  ((finListing chi).elements.map (fun child => bitValue (word child).2)).sum

end

section
universe u
def markedTowerNumericReturnedProfileRow {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (i : Fin loop.children.length) :
    MarkedTowerNumericChildRow := loop.children[i.val]'i.isLt

end

section

abbrev MarkedTowerOrderedNumericChildFullSignatures {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (depth : Nat) :=
  ∀ i : Fin loop.children.length,Fin (depth+1) → Fin ((markedTowerNumericReturnedProfileRow loop i).1+2)

end

section
universe u
variable {V : Type u}
def Factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Factorial n


end

section
universe u w
variable {V : Type u} {I : Type w}
def numericColorPopulationCoefficient (total : Nat) (classes : List I) (counts : I → Nat) : Nat :=
  if (classes.map counts).sum = total then
    Factorial total / (classes.map (fun i => Factorial (counts i))).prod else 0

end

section

noncomputable def markedTowerOrderedNumericSignatureHardResidual {plain marks : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks) (depth : Nat) (hist : Fin depth → Nat)
    (hard : Nat) (signatures : MarkedTowerOrderedNumericChildFullSignatures loop depth) : Nat :=
  let prefixCount := fun j : Fin depth => ((finListing loop.children.length).elements.map
    (fun i => (signatures i j.castSucc).val)).sum
  if ∀ j,prefixCount j≤hist j then
    numericColorPopulationCoefficient hard (finListing depth).elements (fun j => hist j-prefixCount j)
  else 0

def markedTowerNumericChildRemainingPoolProduct {I : Type}
    (rows : List I) (free marks : Nat) (profile : I → MarkedTowerNumericChildRow) (weight : I → Int) : Int :=
  match rows with
  | [] => 1
  | i::rest =>
    ((Binomial free ((profile i).1-(profile i).2.1)*Binomial marks (profile i).2.1 : Nat) : Int)*weight i*
      markedTowerNumericChildRemainingPoolProduct rest
        (free-((profile i).1-(profile i).2.1)) (marks-(profile i).2.1) profile weight

def AlternatingSign (n : Nat) : Int := (-1 : Int) ^ n

end

section
universe u w
variable {A : Type u} {B : Type w}
def IntPrefixSum (n : Nat) (weight : Nat → Int) : Int :=
  ((finListing n).elements.map (fun i => weight i.val)).sum

end

section
universe u
def standaloneSelfcoreLift (t a b : Nat) : Int :=
  IntPrefixSum (t + 1) (fun v =>
    AlternatingSign (t - v) * (Binomial t v : Int) * ((2 ^ (v * a) : Nat) : Int) *
      (((2 ^ v - 1) ^ b : Nat) : Int))

end

section
universe u
variable {X R : Type u}
def markedTowerFullExitSignaturePrefix (depth : Nat) (signature : Fin (depth+1) → Nat) : Nat :=
  ((finListing depth).elements.map (fun i => signature i.castSucc)).sum

end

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

def inducedRelation (E : V → V → Prop) (S : V → Prop)
    (a b : {v : V // S v}) : Prop := E a.val b.val

end

section
universe u w
variable {V : Type u} {W : Type w}
def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

end

section
universe u
variable {V : Type u}
def Acyclic (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

def deleteVertex (E : V → V → Prop) (x : V) (a b : V) : Prop :=
  a ≠ x ∧ b ≠ x ∧ E a b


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

abbrev LevelNumericInputColor := Sum Bool (Option Bool)

def levelNumericInputPopulation (dimension markBudget childBudget : Nat) (returned : Bool) : LevelNumericInputColor → Nat
  | .inl false => 1
  | .inl true => bitValue returned
  | .inr none => dimension - markBudget - childBudget - bitValue returned
  | .inr (some false) => markBudget
  | .inr (some true) => childBudget

abbrev LevelNumericInputVertex (dimension markBudget childBudget : Nat) (returned : Bool) :=
  Sigma (fun color => Fin (levelNumericInputPopulation dimension markBudget childBudget returned color))

def LevelNumericInputChild {dimension markBudget childBudget : Nat} {returned : Bool}
    (vertex : LevelNumericInputVertex dimension markBudget childBudget returned) : Prop := vertex.fst = .inr (some true)

def LevelNumericInputMark {dimension markBudget childBudget : Nat} {returned : Bool}
    (vertex : LevelNumericInputVertex dimension markBudget childBudget returned) : Prop := vertex.fst = .inr (some false)

def levelNumericInputEntry (dimension markBudget childBudget : Nat) (returned : Bool) :
    LevelNumericInputVertex dimension markBudget childBudget returned := ⟨.inl false, ⟨0, Nat.zero_lt_succ 0⟩⟩

end

section
universe u
variable {V : Type u}
abbrev LevelMarkedFlatGraph (V : Type u) (h : V) (seeds : V → Prop) (ret : Option V) :=
  {E : V → V → Prop // LevelMarkedFlatSpec E h seeds ret}

end

section

def levelNumericChildVertex (parentSize mu chi : Nat) (parentReturn : Bool) (child : Fin chi) :
    LevelNumericInputVertex parentSize mu chi parentReturn := ⟨.inr (some true), child⟩

def MarkedTowerReturnedArithmeticLoopCandidateValid (plain marks : Nat)
    (candidate : Nat×Nat×List MarkedTowerNumericChildRow) : Prop :=
  candidate.1+1+(candidate.2.2.map (fun row => row.1-row.2.1)).sum=plain ∧
  candidate.2.1+(candidate.2.2.map (fun row => row.2.1)).sum=marks ∧
  ∀ row ∈ candidate.2.2,2≤row.1 ∧ bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1

def markedTowerReturnedArithmeticLoopFromRaw {plain marks : Nat}
    (code : {candidate : Nat×Nat×List MarkedTowerNumericChildRow //
      MarkedTowerReturnedArithmeticLoopCandidateValid plain marks candidate}) :
    MarkedTowerNumericReturnedProfileLoop plain marks :=
  ⟨code.val.1,code.val.2.1,code.val.2.2,code.property.1,code.property.2.1,code.property.2.2⟩

end

section
universe u
variable {V : Type u}
noncomputable def selectionSize (labels : List V) (selected : V → Prop) : Nat := by
  classical
  exact (labels.filter (fun v => decide (selected v))).length

def SameSCC (E : V → V → Prop) (a b : V) : Prop :=
  Reach E a b ∧ Reach E b a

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
variable {I : Type u}
def numericSequentialMultinomial : Nat → List Nat → Nat
  | _, [] => 1
  | total, first :: rest =>
      Binomial total first * numericSequentialMultinomial (total - first) rest

end

section

abbrev MarkedTowerNumericRootProfileLoop (plain marks : Nat) :=
  MarkedTowerNumericReturnedProfileLoop (plain+1) marks

end

section
universe u
def markedTowerNumericRootOrderedAllocationFactor {plain marks : Nat}
    (loop : MarkedTowerNumericRootProfileLoop plain marks) : Nat :=
  Binomial plain loop.sing *
    numericSequentialMultinomial (plain-loop.sing) (loop.children.map (fun row => row.1-row.2.1)) *
    (Binomial marks loop.sigma *
      numericSequentialMultinomial (marks-loop.sigma) (loop.children.map (fun row => row.2.1)))

end

section

def MarkedTowerRootArithmeticLoopCandidateValid (plain marks : Nat)
    (candidate : Nat×Nat×List MarkedTowerNumericChildRow) : Prop :=
  candidate.1+(candidate.2.2.map (fun row => row.1-row.2.1)).sum=plain ∧
  candidate.2.1+(candidate.2.2.map (fun row => row.2.1)).sum=marks ∧
  ∀ row ∈ candidate.2.2,2≤row.1 ∧ bitValue row.2.2≤row.2.1 ∧ row.2.1+bitValue (!row.2.2)≤row.1

def markedTowerRootArithmeticLoopFromRaw {plain marks : Nat}
    (code : {candidate : Nat×Nat×List MarkedTowerNumericChildRow //
      MarkedTowerRootArithmeticLoopCandidateValid plain marks candidate}) :
    MarkedTowerNumericRootProfileLoop plain marks :=
  ⟨code.val.1,code.val.2.1,code.val.2.2,by have total := code.property.1; omega,
    code.property.2.1,code.property.2.2⟩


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
structure MarkedStrongState where
  carrier : Type u
  vertices : FiniteListing carrier
  relation : carrier → carrier → Prop
  header : carrier
  marks : carrier → Prop
  strong : Strong relation
  headerValid : T1T2Collapse relation header

end

section
universe u v
variable {V : Type u} {Q : Type v}
def quotientRelation (E : V → V → Prop) (f : V → Q) (a b : Q) : Prop :=
  a ≠ b ∧ ∃ x y, f x = a ∧ f y = b ∧ E x y

end

section
universe u
variable {C : Type u}
abbrev MarkedTowerFiniteOriginalJointCoreGraphs (C : Type u) (header : C) (marks : C → Prop) :=
  {graph : StrongRootedGraph C header // TowerPhysicalJointCore graph.val header marks}

noncomputable def markedTowerFiniteOriginalJointCoreGraphState
    (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (graph : MarkedTowerFiniteOriginalJointCoreGraphs C header marks) : MarkedStrongState :=
  ⟨C,vertices,graph.val.val,header,marks,graph.val.property.1,graph.val.property.2.2⟩

end

section
universe u w
variable {A : Type u} {C : Type w}
def TagFiber (tag : A → C) (c : C) := {a // tag a = c}

end

section

def markedTowerReturnedPointedCellMarks {C : Type} (entry : C) (marks : C → Prop) : Option C → Prop
  | none => False
  | some a => marks a ∧ a≠entry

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
variable {C : Type u} (vertices : FiniteListing C) (header fresh : C) (marks : C → Prop)
noncomputable def markedTowerNumericProperColorPool (color : Bool) :
    FiniteListing {a : C // a≠header ∧ decide (marks a)=color} := subtypeListing vertices _

end

section
universe u w
variable {A : Type u} {C : Type w}
noncomputable def tagFiberListing (listing : FiniteListing A) (tag : A → C) (c : C) :
    FiniteListing (TagFiber tag c) := subtypeListing listing _

end

section
universe u w
variable {A : Type u} {B : Type w}
theorem nodup_map_on {xs : List A} {f : A → B} (nodup : xs.Nodup)
    (injective : ∀ a, a ∈ xs → ∀ b, b ∈ xs → f a = f b → a = b) :
    (xs.map f).Nodup := by sorry

end

section
universe u
variable {V : Type u}
theorem sameSCC_refl (E : V → V → Prop) (a : V) : SameSCC E a a := by sorry

theorem sameSCC_symm {E : V → V → Prop} {a b : V}
    (h : SameSCC E a b) : SameSCC E b a := by sorry

theorem sameSCC_trans {E : V → V → Prop} {a b c : V}
    (hab : SameSCC E a b) (hbc : SameSCC E b c) : SameSCC E a c := by sorry

def sccSetoid (E : V → V → Prop) : Setoid V where
  r := SameSCC E
  iseqv := ⟨sameSCC_refl E, sameSCC_symm, sameSCC_trans⟩

def Component (E : V → V → Prop) := Quotient (sccSetoid E)

end

section
universe u
def MarkedLevelVertex (state : MarkedStrongState.{u}) := Component (deleteVertex state.relation state.header)

end

section
universe u
variable {V : Type u}
def componentOf (E : V → V → Prop) (v : V) : Component E :=
  Quotient.mk (sccSetoid E) v

end

section
universe u
def markedLevelLabel (state : MarkedStrongState.{u}) : state.carrier → MarkedLevelVertex state :=
  componentOf (deleteVertex state.relation state.header)

def markedLevelRelation (state : MarkedStrongState.{u}) := quotientRelation state.relation (markedLevelLabel state)

def MarkedLevelRoots (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) : Prop :=
  ∃ x, state.marks x ∧ markedLevelLabel state x = q

structure MarkedLevelNativeReturnSpec (state : MarkedStrongState.{u})
    (ret : Option (MarkedLevelVertex state)) : Prop where
  proper : ∀ r, ret = some r → r ≠ markedLevelLabel state state.header ∧ ¬ MarkedLevelRoots state r
  physical : ∀ r, ret = some r →
    Strong (inducedRelation (markedLevelRelation state) (fun v => v ≠ r)) ∧
      ∀ v, markedLevelRelation state r v ↔ v = markedLevelLabel state state.header

end

section
universe u
variable {C : Type u}
abbrev MarkedTowerFiniteOriginalReturnedJointCoreGraphs
    (vertices : FiniteListing C) (header : C) (marks : C → Prop) (ret : Option C) :=
  {graph : MarkedTowerFiniteOriginalJointCoreGraphs C header marks //
    let state := markedTowerFiniteOriginalJointCoreGraphState vertices header marks graph
    MarkedLevelNativeReturnSpec state (ret.map (markedLevelLabel state))}

end

section
universe u
abbrev MarkedTowerOriginalReturnedFullTag
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat) :=
  Sigma (fun graph : MarkedTowerFiniteOriginalReturnedJointCoreGraphs vertices header marks (some fresh) =>
    {tag : C → Option (Fin (depth+1)) // ∀ a,graph.val.val.val a fresh ↔ tag a≠none})

noncomputable def markedTowerOriginalReturnedFullSignature
    {C : Type u} (vertices : FiniteListing C) (header : C) (marks : C → Prop) (fresh : C) (depth : Nat)
    (data : MarkedTowerOriginalReturnedFullTag vertices header marks fresh depth) : Fin (depth+1) → Nat :=
  fun i => (tagFiberListing vertices data.snd.val (some i)).elements.length

end

section

abbrev MarkedTowerOriginalEntryColoredReturnedSignaturePopulation
    {C : Type} (vertices : FiniteListing C) (marks : C → Prop)
    (entryMarked : Bool) (depth : Nat) (signature : Fin (depth+1) → Nat) :=
  Sigma (fun entry : {a : C // decide (marks a)=entryMarked} =>
    {data : MarkedTowerOriginalReturnedFullTag.{0} (optionListing vertices) (some entry.val)
        (markedTowerReturnedPointedCellMarks entry.val marks) none depth //
      markedTowerOriginalReturnedFullSignature.{0} (optionListing vertices) (some entry.val)
        (markedTowerReturnedPointedCellMarks entry.val marks) none depth data=signature})

abbrev MarkedTowerOriginalPointedSignatureFiber
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (signature : Fin (depth+1) → Nat) :=
  {data : MarkedTowerOriginalReturnedFullTag.{0} (optionListing vertices) (some entry)
      (markedTowerReturnedPointedCellMarks entry marks) none depth //
    markedTowerOriginalReturnedFullSignature.{0} (optionListing vertices) (some entry)
      (markedTowerReturnedPointedCellMarks entry marks) none depth data=signature}

abbrev MarkedTowerOriginalMixedEntrySignatureStock
    {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (signature : Fin (depth+1) → Nat) :=
  if decide (marks entry) then MarkedTowerOriginalPointedSignatureFiber vertices entry marks depth signature
  else MarkedTowerOriginalEntryColoredReturnedSignaturePopulation vertices marks false depth signature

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

def towerSignatureLift {plain marks : Nat} (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (depth : Nat) (inputs : Fin loop.children.length → Nat×Bool)
    (signatures : MarkedTowerOrderedNumericChildFullSignatures loop depth) (i : Fin loop.children.length) : Int :=
  let signature := fun j => (signatures i j).val
  let prefixTotal := markedTowerFullExitSignaturePrefix depth signature
  if (0 < prefixTotal ↔ (inputs i).2=true) then
    standaloneSelfcoreLift (inputs i).1 prefixTotal (signature (Fin.last depth)) else 0


def towerSignatureConvolution {plain marks : Nat} (table : MarkedTowerNumericWTable)
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (hist : Fin depth → Nat) (hard : Nat)
    (inputs : Fin loop.children.length → Nat×Bool) : Int :=
  populationSum (fun signatures : MarkedTowerOrderedNumericChildFullSignatures loop depth =>
    (markedTowerOrderedNumericSignatureHardResidual loop depth hist hard signatures : Int)*
      markedTowerNumericChildRemainingPoolProduct (finListing loop.children.length).elements free proper
        (markedTowerNumericReturnedProfileRow loop) (fun i =>
          let row := markedTowerNumericReturnedProfileRow loop i
          (((if row.2.2 then row.2.1 else 1)*
            table row.1 row.2.1 row.2.2 (depth+1) (fun j => (signatures i j).val) : Nat) : Int)*
            towerSignatureLift loop depth inputs signatures i))


theorem tower_return_vertex_bound (dimension marks children : Nat) :
    0 < levelNumericInputPopulation dimension marks children true (.inl true) := by sorry

def towerLevelReturn (dimension marks children : Nat) (returned : Bool) :
    Option (LevelNumericInputVertex dimension marks children returned) :=
  Bool.rec (motive := fun flag => Option (LevelNumericInputVertex dimension marks children flag))
    none (some ⟨.inl true,⟨0,tower_return_vertex_bound dimension marks children⟩⟩) returned


abbrev TowerLevelGraph (dimension marks children : Nat) (returned : Bool) :=
  LevelMarkedFlatGraph (LevelNumericInputVertex dimension marks children returned)
    (levelNumericInputEntry dimension marks children returned)
    (fun vertex => LevelNumericInputMark vertex ∨ LevelNumericInputChild vertex)
    (towerLevelReturn dimension marks children returned)


def TowerLevelSelection (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (q : Nat)
    (edges : LevelNumericInputVertex dimension marks children returned →
      LevelNumericInputVertex dimension marks children returned → Prop) : Prop :=
  (∀ child, (Nat.card {target // edges (levelNumericChildVertex dimension marks children returned child) target},
    decide (∃ r, towerLevelReturn dimension marks children returned=some r ∧
      edges (levelNumericChildVertex dimension marks children returned child) r)) =
      ((word child).1.val,(word child).2)) ∧
  Nat.card {source // ∃ r, towerLevelReturn dimension marks children returned=some r ∧ edges source r}=q


abbrev TowerLevelFiber (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (q : Nat) :=
  {graph : TowerLevelGraph dimension marks children returned //
    TowerLevelSelection dimension marks children returned word q graph.val}


def towerLevelCoefficient (dimension marks children : Nat) (returned : Bool)
    (word : LevelChildDegreeWord dimension children) (q : Nat) : Nat :=
  if marks+children+returned.toNat≤dimension then
    Nat.card (TowerLevelFiber dimension marks children returned word q) else 0


def towerNumericKeyCoefficient {plain marks : Nat} (table : MarkedTowerNumericWTable)
    (loop : MarkedTowerNumericReturnedProfileLoop plain marks)
    (free proper depth : Nat) (hist : Fin depth → Nat) : Nat :=
  populationSum (fun key : MarkedTowerOrderedNumericFullKey loop =>
    ((towerLevelCoefficient (markedTowerOrderedNumericParentSize loop) loop.sigma loop.children.length true key.1 key.2.val : Int)*
      towerSignatureConvolution table loop free proper depth hist
        (key.2.val-levelChildDegreeWordShots key.1)
        (markedTowerOrderedNumericFullKeySourceInputs loop key)).toNat)


def towerNumericTerm (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (loop : MarkedTowerNumericReturnedProfileLoop
      (size-marks-bitValue (!entry)+1) (marks-bitValue entry))
    (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if ∀ row ∈ loop.children,0<row.2.1 then
    markedTowerNumericWParentLabelFactor size marks entry loop.sigma loop.sing *
      towerNumericKeyCoefficient table loop (size-marks-(loop.sing+bitValue (!entry)))
        (marks-bitValue entry-loop.sigma) depth hist else 0


def towerNumericRawTerm (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (code : Nat × Nat × List MarkedTowerNumericChildRow) (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if valid : MarkedTowerReturnedArithmeticLoopCandidateValid
      (size-marks-bitValue (!entry)+1) (marks-bitValue entry) code then
    towerNumericTerm table size marks entry (markedTowerReturnedArithmeticLoopFromRaw ⟨code,valid⟩) depth hist else 0


def towerWords {A : Type} (alphabet : List A) (length : Nat) : List (List A) :=
  Nat.rec [[]] (fun _ prior => alphabet.flatMap (fun a => prior.map (fun rest => a::rest))) length


def towerNumericNumerator (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (sigma arity sing depth : Nat) (hist : Fin depth → Nat) : Nat :=
  ((towerWords (markedTowerReturnedArithmeticChildCandidates
    (size-marks-bitValue (!entry)+1) (marks-bitValue entry)) arity).map
      (fun rows => towerNumericRawTerm table size marks entry (sing,sigma,rows) depth hist)).sum


def towerNumericStep (table : MarkedTowerNumericWTable) (size marks : Nat) (entry : Bool)
    (depth : Nat) (hist : Fin depth → Nat) : Nat :=
  if bitValue entry≤marks ∧ marks+bitValue (!entry)≤size then
    ((List.range (marks-bitValue entry+1)).map (fun sigma =>
      ((List.range (marks-bitValue entry+1)).map (fun arity =>
        ((List.range size).map (fun sing =>
          towerNumericNumerator table size marks entry sigma arity sing depth hist / arity.factorial)).sum)).sum)).sum
  else 0


def towerNumericFuel (fuel : Nat) : MarkedTowerNumericWTable :=
  Nat.rec (fun _ _ _ _ _ => 0) (fun _ prior => towerNumericStep prior) fuel


def towerNumericW : MarkedTowerNumericWTable :=
  fun size marks entry depth hist => towerNumericFuel size size marks entry depth hist


end

section
universe u
abbrev TowerGraphs (C : Type u) (header : C) (marks : C → Prop) :=
  {graph : StrongRootedGraph C header // TowerPhysicalJointCore graph.val header marks}


end

section

def towerRootCoefficient (vertices children marks : Nat)
    (degrees : Fin children → Fin (vertices-1+1)) : Nat :=
  if vertices=0 then 0 else towerLevelCoefficient (vertices-1) marks children false
    (fun child => (degrees child,false)) 0

def towerRootSignatureConvolution {plain proper : Nat}
    (loop : MarkedTowerNumericReturnedProfileLoop plain proper) (depth : Nat) (hist : Fin depth → Nat)
    (hard : Nat) (inputs : Fin loop.children.length → Nat×Bool)
    (table : ∀ _size _marks : Nat,Bool → (d : Nat) → (Fin d → Nat) → Int) : Int :=
  populationSum (fun signatures : MarkedTowerOrderedNumericChildFullSignatures loop depth =>
    ((finListing loop.children.length).elements.map (fun i =>
      let row := markedTowerNumericReturnedProfileRow loop i
      ((if row.2.2 then row.2.1 else 1 : Nat) : Int)*
        table row.1 row.2.1 row.2.2 (depth+1) (fun j => (signatures i j).val))).prod *
      ((markedTowerOrderedNumericSignatureHardResidual loop depth hist hard signatures : Int)*
        ((finListing loop.children.length).elements.map (towerSignatureLift loop depth inputs signatures)).prod))


def towerNumericRootCoefficient {plain proper : Nat} (loop : MarkedTowerNumericRootProfileLoop plain proper) : Nat :=
  populationSum (fun degrees : Fin loop.children.length → Fin (markedTowerOrderedNumericParentSize loop-1+1) =>
    towerRootCoefficient (markedTowerOrderedNumericParentSize loop) loop.children.length loop.sigma degrees *
      (if ∀ row ∈ loop.children,0<row.2.1 then
        towerRootSignatureConvolution loop 0 (fun i => Fin.elim0 i) 0
          (fun i => ((degrees i).val,false))
          (fun size marks entry depth hist => (towerNumericW size marks entry depth hist : Int)) else 0).toNat)


def towerNumericRootNumerator (plain proper sigma arity sing : Nat) : Nat :=
  ((towerWords (markedTowerReturnedArithmeticChildCandidates plain proper) arity).map (fun rows =>
    if valid : MarkedTowerRootArithmeticLoopCandidateValid plain proper (sing,sigma,rows) then
      let loop := markedTowerRootArithmeticLoopFromRaw ⟨(sing,sigma,rows),valid⟩
      markedTowerNumericRootOrderedAllocationFactor loop * towerNumericRootCoefficient loop else 0)).sum


def towerNumericCore (plain proper : Nat) : Nat :=
  ((List.range (proper+1)).map (fun sigma =>
    ((List.range (proper+1)).map (fun arity =>
      ((List.range (plain+1)).map (fun sing => towerNumericRootNumerator plain proper sigma arity sing / arity.factorial)).sum)).sum)).sum


structure TowerNumericSpecification : Prop where
  recurrence : ∀ size marks entry depth hist,
    towerNumericW size marks entry depth hist=towerNumericStep towerNumericW size marks entry depth hist
  fuel : ∀ fuel size marks entry depth hist, size≤fuel →
    towerNumericFuel fuel size marks entry depth hist=towerNumericW size marks entry depth hist
  smaller : ∀ size marks entry,
    bitValue entry≤marks ∧ marks+bitValue (!entry)≤size →
    ∀ loop : MarkedTowerNumericReturnedProfileLoop (size-marks-bitValue (!entry)+1) (marks-bitValue entry),
      ∀ row ∈ loop.children,row.1<size
  returned : ∀ {C : Type} (vertices : FiniteListing C) (entry : C) (marks : C → Prop)
    (depth : Nat) (hist : Fin (depth+1) → Nat),
    Nat.card (MarkedTowerOriginalMixedEntrySignatureStock vertices entry marks depth hist)=
      towerNumericW vertices.elements.length (selectionSize vertices.elements marks) (decide (marks entry)) (depth+1) hist
  core : ∀ {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop),
    Nat.card (TowerGraphs C header marks)=towerNumericCore
      (markedTowerNumericProperColorPool vertices header marks false).elements.length
      (markedTowerNumericProperColorPool vertices header marks true).elements.length
  rootDivisible : ∀ {C : Type} (vertices : FiniteListing C) (header : C) (marks : C → Prop)
    (sigma arity sing : Nat),
    let plain := (markedTowerNumericProperColorPool vertices header marks false).elements.length
    let proper := (markedTowerNumericProperColorPool vertices header marks true).elements.length
    sigma<proper+1 → arity<proper+1 → sing<plain+1 →
      towerNumericRootNumerator plain proper sigma arity sing % arity.factorial=0

theorem tower_numeric_package : TowerNumericSpecification := by sorry

end

end ReducibleFlow.Statement
