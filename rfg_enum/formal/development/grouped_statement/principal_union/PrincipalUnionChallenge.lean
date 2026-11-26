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

def Flow (E : V → V → Prop) (root : V) : Prop := ∀ v, Reach E root v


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

def RootedReducible (root : V) (E : V → V → Prop) : Prop :=
  Flow E root ∧ T1T2Collapse E root

end

section
universe u w
variable {V : Type u} {W : Type w}
def Source (E : V → V → Prop) (root : V) : Prop := ∀ v, ¬ E v root

end

section
universe u
variable {V : Type u}
def RootedSource (root : V) (E : V → V → Prop) : Prop :=
  RootedReducible root E ∧ Source E root

end

section
universe u w
variable {V : Type u} {W : Type w}
structure GraphIso (E : V → V → Prop) (F : W → W → Prop) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v) = v
  right_inverse : ∀ w, forward (backward w) = w
  edge_iff : ∀ a b, E a b ↔ F (forward a) (forward b)

def RootedIsomorphic (root : V) (E F : V → V → Prop) : Prop :=
  ∃ iso : GraphIso E F, iso.forward root = root

def rootedFamilySetoid (root : V) (P : (V → V → Prop) → Prop) : Setoid {E // P E} where
  r := fun a b => RootedIsomorphic root a.val b.val
  iseqv := ⟨fun a => rooted_iso_refl root a.val, rooted_iso_symm, rooted_iso_trans⟩

def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v

def SimpleReducibleOrbits (root : V) := Quotient (rootedFamilySetoid root
  (fun E => Loopless E ∧ Flow E root ∧ T1T2Collapse E root))

def LoopySourceOrbits (root : V) := Quotient (rootedFamilySetoid root
  (fun F => Source F root ∧ Flow F root ∧ T1T2Collapse F root))

end

section
universe u
variable {V : Type u}
abbrev SimpleCoreFamily (Q : (V → V → Prop) → Prop) :=
  {E : V → V → Prop // Loopless E ∧ Q E}

end

section
universe u w
variable {V : Type u} {W : Type w}
def encodeEntryLoops (E : V → V → Prop) (root a b : V) : Prop :=
  b ≠ root ∧ ((a = b ∧ E a root) ∨ (a ≠ b ∧ E a b))

def decodeEntryLoops (F : V → V → Prop) (root a b : V) : Prop :=
  a ≠ b ∧ ((b = root ∧ F a a) ∨ (b ≠ root ∧ F a b))

end

section
universe u
variable {V : Type u}
def Sink (E : V → V → Prop) (sink : V) : Prop := ∀ v, ¬ E sink v

def RootedSourceSink (root sink : V) (E : V → V → Prop) : Prop :=
  RootedReducible root E ∧ Source E root ∧ Sink E sink ∧ ∀ v, Reach E v sink

def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b

def Acyclic (F : V → V → Prop) : Prop :=
  ∀ u v, F u v → ¬ Reach F v u

def deleteVertex (E : V → V → Prop) (x : V) (a b : V) : Prop :=
  a ≠ x ∧ b ≠ x ∧ E a b


def Dominates (E : V → V → Prop) (root x target : V) : Prop :=
  x = root ∨ x = target ∨ ¬ Reach (deleteVertex E x) root target


def HUreducible (E : V → V → Prop) (root : V) : Prop :=
  ∃ F : V → V → Prop,
    (∀ u v, F u v → E u v) ∧
    Acyclic F ∧
    (∀ u v, E u v → ¬ F u v → Dominates E root v u)


def SameSCC (E : V → V → Prop) (a b : V) : Prop :=
  Reach E a b ∧ Reach E b a

def DeletedSCC (E : V → V → Prop) (root t v : V) : Prop :=
  v ≠ root ∧ SameSCC (deleteVertex E root) t v

def SingleEntryAfterDeletion (E : V → V → Prop) : Prop :=
  ∀ root t, t ≠ root →
    ∀ u v p q, ¬ DeletedSCC E root t u → DeletedSCC E root t v →
      ¬ DeletedSCC E root t p → DeletedSCC E root t q →
      E u v → E p q → v = q


structure RootedParentTree (V : Type u) (h : V) where
  parent : V → V
  root : parent h = h
  acyclic : Acyclic (fun a b => b ≠ h ∧ a = parent b)
  flow : Flow (fun a b => b ≠ h ∧ a = parent b) h

def TreeArc {h : V} (tree : RootedParentTree V h) (a b : V) : Prop :=
  b ≠ h ∧ a = tree.parent b

def doubledTree {h : V} (tree : RootedParentTree V h) (a b : V) : Prop :=
  TreeArc tree a b ∨ TreeArc tree b a

def ExactlyTwoPredecessors (E : V → V → Prop) (v : V) : Prop :=
  ∃ p q, E p v ∧ E q v ∧ p ≠ q ∧ ∀ r, E r v → r = p ∨ r = q

def AtLeastTwoPredecessors (E : V → V → Prop) (v : V) : Prop :=
  ∃ p q, E p v ∧ E q v ∧ p ≠ q

structure TwoRootTerminal (E : V → V → Prop) (a b : V) : Prop where
  distinct : a ≠ b
  loopless : Loopless E
  strong : Strong E
  atFirst : T1T2Collapse E a
  atSecond : T1T2Collapse E b
  ordinary : ∀ v, v ≠ a → v ≠ b → AtLeastTwoPredecessors E v

def ExactlyOnePredecessor (E : V → V → Prop) (v : V) : Prop :=
  ∃ p, E p v ∧ ∀ q, E q v → q = p


end

section

inductive LabeledTableAddress where
  | binomial : Nat → Nat → LabeledTableAddress
  | dyadic : Nat → LabeledTableAddress
  | strong : Nat → LabeledTableAddress
  | blocks : Nat → Nat → LabeledTableAddress
  | acyclic : Nat → Nat → LabeledTableAddress
  | reachable : Nat → Nat → Nat → LabeledTableAddress
  | marked : Nat → Nat → Nat → LabeledTableAddress
  | markedReachable : Nat → Nat → Nat → Nat → LabeledTableAddress
  | source : Nat → LabeledTableAddress
  | rooted : Nat → LabeledTableAddress
  deriving DecidableEq

end

section
universe u
inductive CachedIntExpr (Address : Type u) where
  | literal : Int → CachedIntExpr Address
  | read : Address → CachedIntExpr Address
  | add : CachedIntExpr Address → CachedIntExpr Address → CachedIntExpr Address
  | sub : CachedIntExpr Address → CachedIntExpr Address → CachedIntExpr Address
  | mul : CachedIntExpr Address → CachedIntExpr Address → CachedIntExpr Address

def CachedIntExpr.eval {Address : Type u} (values : Address → Int) : CachedIntExpr Address → Int
  | .literal value => value
  | .read address => values address
  | .add first second => first.eval values + second.eval values
  | .sub first second => first.eval values - second.eval values
  | .mul first second => first.eval values * second.eval values

def CachedIntExpr.operations {Address : Type u} : CachedIntExpr Address → Nat
  | .literal _ => 0
  | .read _ => 0
  | .add first second => first.operations + second.operations + 1
  | .sub first second => first.operations + second.operations + 1
  | .mul first second => first.operations + second.operations + 1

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
def RootedExit (h exit : V) (E : V → V → Prop) : Prop :=
  RootedReducible h E ∧ ∀ v, Reach E v exit

abbrev FreshSourceSinkGraph (V : Type u) (h : V) :=
  {edges : Option V → Option V → Prop // Loopless edges ∧ RootedSourceSink (some h) none edges}

inductive ElectionMode where
  | some
  | every

def RootSubsetGraph (V : Type u) (selected : V → Prop) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ ∀ h, selected h → T1T2Collapse E h}

def StrongSimpleGraph (V : Type u) := {E : V → V → Prop // Strong E ∧ Loopless E}

def SomewhereStrongGraph (V : Type u) :=
  {graph : StrongSimpleGraph V // ∃ h, T1T2Collapse graph.val h}

def attachReturn (E : V → V → Prop) (u h : V) : Option V → Option V → Prop
  | some a, some b => E a b
  | some a, none => a = u
  | none, some b => b = h
  | none, none => False

def SeseBlockStructure (V : Type u) :=
  {triple : (V → V → Prop) × (V × V) //
    (∀ x, ¬ triple.1 x x) ∧ Strong triple.1 ∧
      ∀ root, T1T2Collapse (attachReturn triple.1 triple.2.2 triple.2.1) root}

def ValidFlatGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Acyclic (deleteVertex E h) ∧
    (∀ v, ¬ E v v) ∧ (∀ root, T1T2Collapse E root)}

end

section

abbrev RationalSeries := Nat → Rat

end

section
universe u
variable {V : Type u}
def returnLeafBase (F : Option V → Option V → Prop) (a b : V) : Prop := F (some a) (some b)


structure ReturnLeafCertificate (h : V) (F : Option V → Option V → Prop) : Prop where
  baseStrong : Strong (returnLeafBase F)
  flat : Acyclic (deleteVertex F (some h))
  loopless : ∀ v, ¬ F v v
  everywhere : ∀ root, T1T2Collapse F root
  outgoing : ∀ v, F none v ↔ v = some h
  incoming : ∃ u, ∀ v, F v none ↔ v = some u

def ReturnLeafGraph (V : Type u) (h : V) :=
  {F : Option V → Option V → Prop // ReturnLeafCertificate h F}

abbrev PartitionBlock (partition : Setoid V) (block : Quotient partition) :=
  {v : V // Quotient.mk partition v = block}

def TwoHeaderStrongGraph (V : Type u) (a b : V) :=
  {E : V → V → Prop // Loopless E ∧ Strong E ∧ T1T2Collapse E a ∧ T1T2Collapse E b}

abbrev ProtectedLocalRoot (partition : Setoid V) (a b : V) (block : Quotient partition)
    (allowed : PartitionBlock partition block → Prop) :=
  {v : PartitionBlock partition block // allowed v ∧
    (block = Quotient.mk partition a → v.val = a) ∧
    (block = Quotient.mk partition b → v.val = b)}

end

section
universe u w
variable {V : Type u} {W : Type w}
def PartitionOneCell (R : Setoid V) : Prop := ∃ a, ∀ b, R.r b a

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
variable {V : Type u}
def RootReturnCertificates (E : V → V → Prop) (h : V) : Prop :=
  ∀ t, t ≠ h → ∃ b : {q // DeletedSCC E h t q},
    (∀ a d, ¬ DeletedSCC E h t a → DeletedSCC E h t d → E a d → d = b.val) ∧
      ∀ root, T1T2Collapse (returnRelation E (DeletedSCC E h t) b) root

def inducedRelation (E : V → V → Prop) (S : V → Prop)
    (a b : {v : V // S v}) : Prop := E a.val b.val

end

section
universe u w
variable {V : Type u} {W : Type w}
def HasUnpointedHeader (E : V → V → Prop) : Prop := ∃ root, T1T2Collapse E root

end

section
universe u
variable {V : Type u}
def inside (E : V → V → Prop) (S : V → Prop) (a b : V) : Prop :=
  S a ∧ S b ∧ E a b


end

section
universe u v
variable {V : Type u} {Q : Type v}
def StrongFibers (E : V → V → Prop) (f : V → Q) : Prop :=
  ∀ a b, f a = f b → Reach (inside E (fun w => f w = f a)) a b

def quotientRelation (E : V → V → Prop) (f : V → Q) (a b : Q) : Prop :=
  a ≠ b ∧ ∃ x y, f x = a ∧ f y = b ∧ E x y

end

section
universe u
variable {V : Type u}
def ExitSource (E : V → V → Prop) (S : V → Prop) (a : V) : Prop :=
  S a ∧ ∃ b, ¬ S b ∧ E a b

def insertEdge (E : V → V → Prop) (a b u v : V) : Prop :=
  E u v ∨ (u = a ∧ v = b)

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
universe u w
variable {V : Type u} {I : Type w}
def BlockCross (E : V → V → Prop) (label : V → I) (i j : I) : Prop :=
  i ≠ j ∧ ∃ a b, label a = i ∧ label b = j ∧ E a b

structure RegionAssembly (E : V → V → Prop) (root : V) (label : V → I)
    (header : I → V) : Prop where
  header_in : ∀ i, label (header i) = i
  root_header : header (label root) = root
  strong : ∀ a b, label a = label b →
    Reach (inside E (fun v => label v = label a)) a b
  reducible : ∀ i, T1T2Collapse (inducedRelation E (fun v => label v = i))
    ⟨header i, header_in i⟩
  entry : ∀ a b, E a b → label a ≠ label b → b = header (label b)
  acyclic : Acyclic (BlockCross E label)
  reachable : Flow (BlockCross E label) (label root)

end

section
universe u
variable {V : Type u}
def PartitionCross (E : V → V → Prop) (R : Setoid V) (a b : V) : Prop :=
  ¬ R.r a b ∧ ∃ x y, R.r x a ∧ R.r y b ∧ E x y

def PartitionEligible (E : V → V → Prop) (R : Setoid V) (p v : V) : Prop :=
  PartitionCross E R p v ∧ ∀ x, PartitionCross E R x v → R.r x p

end

section
universe u w
variable {V : Type u} {A : Type w}
def PartitionNormal (E : V → V → Prop) (R : Setoid V) : Prop :=
  ∀ p v, ¬ PartitionEligible E R p v

end

section
universe u v
variable {V : Type u} {Q : Type v}
noncomputable def blockVertex (S : V → Prop) (a : V) : Option {w // ¬ S w} := by
  classical
  exact if h : S a then none else some ⟨a, h⟩

def blockRelation (E : V → V → Prop) (S : V → Prop) :=
  quotientRelation E (blockVertex S)

end

section
universe u w
variable {V : Type u} {W : Type w}
def discretePartition (V : Type u) : Setoid V where
  r := Eq
  iseqv := ⟨Eq.refl, Eq.symm, Eq.trans⟩

end

section
universe u
variable {V : Type u}
inductive Path (E : V → V → Prop) : V → List V → V → Prop where
  | nil {a} : Path E a [] a
  | cons {a b c xs} : E a b → Path E b xs c →
      a ∉ xs ++ [c] → Path E a (a :: xs) c

def DominatorCone (E : V → V → Prop) (h x v : V) : Prop := Dominates E h x v

def UniqueConeEscapeTargets (E : V → V → Prop) (h : V) : Prop :=
  ∀ x, x ≠ h → ∀ a d p q,
    DominatorCone E h x a → ¬ DominatorCone E h x d →
    DominatorCone E h x p → ¬ DominatorCone E h x q → E a d → E p q → d = q


def MergeGroup (R : Setoid V) (p v x : V) : Prop := R.r x p ∨ R.r x v

def MergeRelation (R : Setoid V) (p v x y : V) : Prop :=
  R.r x y ∨ (MergeGroup R p v x ∧ MergeGroup R p v y)

def mergePartition (R : Setoid V) (p v : V) : Setoid V where
  r := MergeRelation R p v
  iseqv := ⟨fun x => Or.inl (R.refl x),
    (fun same => by
      rcases same with old | group
      · exact Or.inl (R.symm old)
      · exact Or.inr ⟨group.2, group.1⟩),
    (fun first second => by
      rcases first with old | group
      · rcases second with old' | group'
        · exact Or.inl (R.trans old old')
        · exact Or.inr ⟨merge_group_equiv old group'.1, group'.2⟩
      · rcases second with old' | group'
        · exact Or.inr ⟨group.1, merge_group_equiv (R.symm old') group.2⟩
        · exact Or.inr ⟨group.1, group'.2⟩)⟩

def PartitionStep (E : V → V → Prop) (R S : Setoid V) : Prop :=
  ∃ p v, PartitionEligible E R p v ∧ S = mergePartition R p v

end

section

def ElectionOriginalUniqueEntryEdge {V : Type} (E : V→V→Prop) : Prop :=
  Strong E ∧ ∀ root t,t≠root→∃ edge : V×V,
    (¬DeletedSCC E root t edge.fst ∧ DeletedSCC E root t edge.snd ∧ E edge.fst edge.snd) ∧
      ∀ other : V×V,(¬DeletedSCC E root t other.fst ∧ DeletedSCC E root t other.snd ∧ E other.fst other.snd)→other=edge


end

section
universe u
variable {V : Type u}
def AnchoredBlock (V : Type u) (h a : V) :=
  {selected : V → Prop // ¬ selected h ∧ selected a}

end

section
universe u w
variable {B : Type u} {C : Type w}
abbrev TwoRootTerminalGraph (V : Type u) (a b : V) :=
  {E : V → V → Prop // TwoRootTerminal E a b}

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
universe u
variable {V : Type u}
def electionRelationFixed (permutation : LabelIso V V) (E : V → V → Prop) : Prop :=
  ∀ a b,E a b ↔ E (permutation.forward a) (permutation.forward b)


end

section
universe u
structure NumericCycleProfile where
  bound : Nat
  multiplicity : Nat → Nat
  zero : multiplicity 0 = 0
  outside : ∀ length, bound < length → multiplicity length = 0

abbrev NumericCycleProfileIndex (profile : NumericCycleProfile) :=
  Sigma (fun length : Fin (profile.bound + 1) => Fin (profile.multiplicity length.val))

def numericCycleProfileIndexLength (profile : NumericCycleProfile) : NumericCycleProfileIndex profile → Nat :=
  fun index => index.fst.val

end

section
universe u w
variable {I : Type u} {V : Type w}
abbrev CyclicAtlasVertex (sizes : I → Nat) := Sigma (fun i => Fin (sizes i))

end

section
universe u
abbrev NumericCycleProfileVertex (profile : NumericCycleProfile) :=
  CyclicAtlasVertex (numericCycleProfileIndexLength profile)

end

section
universe u w
variable {V : Type u} {W : Type w}
def PermutationInvariant (permutation : LabelIso V V) (E : V → V → Prop) : Prop :=
  ∀ a b, E a b ↔ E (permutation.forward a) (permutation.forward b)


end

section
universe u
theorem numeric_cycle_profile_index_positive (profile : NumericCycleProfile) (index : NumericCycleProfileIndex profile) :
    0 < numericCycleProfileIndexLength profile index := by sorry

end

section

def cyclicPermutation (size : Nat) (positive : 0 < size) : LabelIso (Fin size) (Fin size) := by
  letI : NeZero size := ⟨Nat.ne_of_gt positive⟩
  exact {
    forward := fun v => v + 1
    backward := fun v => v - 1
    left_inverse := fun v => by grind
    right_inverse := fun v => by grind }

end

section
universe u w
variable {I : Type u} {V : Type w}
def cyclicAtlasPermutation (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) :
    LabelIso (CyclicAtlasVertex sizes) (CyclicAtlasVertex sizes) where
  forward := fun v => ⟨v.fst, (cyclicPermutation (sizes v.fst) (positive v.fst)).forward v.snd⟩
  backward := fun v => ⟨v.fst, (cyclicPermutation (sizes v.fst) (positive v.fst)).backward v.snd⟩
  left_inverse := fun ⟨i, j⟩ => congrArg (Sigma.mk i) ((cyclicPermutation (sizes i) (positive i)).left_inverse j)
  right_inverse := fun ⟨i, j⟩ => congrArg (Sigma.mk i) ((cyclicPermutation (sizes i) (positive i)).right_inverse j)

end

section
universe u
def numericCycleProfilePermutation (profile : NumericCycleProfile) :
    LabelIso (NumericCycleProfileVertex profile) (NumericCycleProfileVertex profile) :=
  cyclicAtlasPermutation (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile)

end

section
universe u w
variable {V : Type u} {W : Type w}
def PermutationFixedPoint (permutation : LabelIso V V) := {v : V // permutation.forward v = v}

def EquivariantStrongRootedGraph (permutation : LabelIso V V) (h : V) :=
  {graph : StrongRootedGraph V h // PermutationInvariant permutation graph.val}

def PointedEquivariantRegion (permutation : LabelIso V V) :=
  Sigma (fun h : PermutationFixedPoint permutation => EquivariantStrongRootedGraph permutation h.val)

end

section
universe u
variable {V : Type u}
def sortedMassList (weights : List Nat) : List Nat :=
  weights.mergeSort (fun a b => decide (a ≤ b))

end

section

def uniqueMassValues : List Nat → List Nat
  | [] => []
  | w :: weights => if w ∈ uniqueMassValues weights then uniqueMassValues weights else w :: uniqueMassValues weights

def sortedMassValues (weights : List Nat) : List Nat := sortedMassList (uniqueMassValues weights)

end

section
universe u w
variable {V : Type u} {C : Type w}
def expandMassHistogram (labels : List C) (mass : C → Nat) (counts : C → Nat) : List Nat :=
  labels.flatMap (fun c => List.replicate (counts c) (mass c))

end

section

def compactMassRemainder (weights selected : List Nat) : List Nat :=
  sortedMassList (expandMassHistogram (sortedMassValues weights) id
    (fun w => weights.count w - selected.count w))

def standaloneUnlabeledMsSub (word selected : List Nat) : List Nat :=
  compactMassRemainder word selected

def standaloneUnlabeledDivisibleWord (period : Nat) (word : List Nat) : List Nat :=
  word.filter (fun length => decide (length % period = 0))

end

section
universe u
variable {C : Type u}
def standaloneUnlabeledCounterSubsets : List (Nat × Nat) → List (List Nat)
  | [] => [[]]
  | (length, available) :: rows =>
      (standaloneUnlabeledCounterSubsets rows).flatMap (fun rest =>
        (List.finRange (available + 1)).map (fun selected =>
          List.replicate selected.val length ++ rest))

end

section

def massCounterRows (weights : List Nat) : List (Nat × Nat) :=
  (sortedMassValues weights).map (fun w => (w, weights.count w))

end

section
universe u
variable {C : Type u}
def standaloneUnlabeledMsSubs (word : List Nat) : List (List Nat) :=
  (standaloneUnlabeledCounterSubsets (massCounterRows word)).map sortedMassList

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
universe u w
variable {K : Type u} {X : Type w}
def uniqueTermKeys [DecidableEq K] : List K → List K
  | [] => []
  | key :: keys => if key ∈ uniqueTermKeys keys then uniqueTermKeys keys else key :: uniqueTermKeys keys

end

section

def standaloneUnlabeledMsChoice (word selected : List Nat) : Nat :=
  ((uniqueTermKeys selected).map (fun length =>
    Binomial (word.count length) (selected.count length))).prod

def standaloneUnlabeledGamma (period largest : Nat) (selected : List Nat) : List Nat :=
  sortedMassList (largest / period :: selected.map (fun length => length / period))

def unrestrictedCycleCross (left right : List Nat) : Nat :=
  (left.map (fun a => (right.map (fun b => Nat.gcd a b)).sum)).sum

end

section
universe u
variable {V : Type u}
def Factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Factorial n


end

section

def numericCycleCentralizerFactor (profile : NumericCycleProfile) : Nat :=
  ((List.finRange (profile.bound + 1)).map
    (fun length => Factorial (profile.multiplicity length.val))).prod *
  ((List.finRange (profile.bound + 1)).map
    (fun length => length.val ^ profile.multiplicity length.val)).prod

end

section
universe u
variable {V : Type u}
theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by sorry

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
def finListing (n : Nat) : FiniteListing (Fin n) :=
  ⟨List.finRange n, finRange_nodup n, fun _ => by simp⟩

end

section
universe u
def numericCycleProfileWeight (profile : NumericCycleProfile) : Nat :=
  ((finListing (profile.bound + 1)).elements.map (fun length => length.val * profile.multiplicity length.val)).sum

end

section
universe u
variable {V : Type u}
def arithmeticCycleClassWeight (profile : NumericCycleProfile) : Nat :=
  Factorial (numericCycleProfileWeight profile) / numericCycleCentralizerFactor profile

def cyclePartitionWeight (size : Nat) (multiplicity : Nat → Nat) : Nat :=
  ((finListing (size + 1)).elements.map (fun length => length.val * multiplicity length.val)).sum

abbrev CyclePartition (size : Nat) :=
  {multiplicity : Nat → Nat //
    multiplicity 0 = 0 ∧
      (∀ length, size < length → multiplicity length = 0) ∧
        cyclePartitionWeight size multiplicity = size}

def cyclePartitionNumericProfile (size : Nat) (partition : CyclePartition size) : NumericCycleProfile where
  bound := size
  multiplicity := partition.val
  zero := partition.property.1
  outside := partition.property.2.1

end

section
universe u w
variable {A : Type u} {B : A → Type w}
def listSigma (xs : List A) (values : ∀ a, List (B a)) : List (Sigma B) :=
  xs.flatMap (fun a => (values a).map (fun b => ⟨a, b⟩))

end

section
universe u w
variable {V : Type u} {W : Type w}
def PermutationStep (permutation : LabelIso V V) (a b : V) : Prop :=
  b = permutation.forward a ∨ a = permutation.forward b

def SamePermutationOrbit (permutation : LabelIso V V) (a b : V) : Prop :=
  Reach (PermutationStep permutation) a b

def protectedOptionLabels (iso : LabelIso V W) : LabelIso (Option V) (Option W) where
  forward := Option.map iso.forward
  backward := Option.map iso.backward
  left_inverse v := by cases v with
    | none => rfl
    | some v => exact congrArg some (iso.left_inverse v)
  right_inverse v := by cases v with
    | none => rfl
    | some v => exact congrArg some (iso.right_inverse v)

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
noncomputable def subtypeVertices (S : V → Prop) (vertices : List V) :
    List {v : V // S v} := by
  classical
  exact vertices.filterMap (fun v => if h : S v then some ⟨v, h⟩ else none)

end

section
universe u w
variable {V : Type u} {W : Type w}
abbrev RootComplement (a : V) := {v : V // v ≠ a}

end

section

abbrev ElectionT2PhysicalRootRetainedChoice (N : Type) :=
  Sigma (fun root : N => RootComplement root→Prop)


def electionT2EqSourceBlockPayloadLoop (rootPeriod : Nat) : List (Nat×List Nat)→List Nat→List Nat
  | [],payload => payload
  | node::rest,payload => electionT2EqSourceBlockPayloadLoop rootPeriod rest
      (payload++node.snd.map (fun gamma => (node.fst/rootPeriod)*gamma))


def electionT2EqSourceBlockReturnedOrbit (root : Nat×List Nat) (retained : List (Nat×List Nat)) : Nat×List Nat :=
  (root.fst,sortedMassList (electionT2EqSourceBlockPayloadLoop root.fst retained root.snd))


def electionAVBlockPhi (n : Nat) : Nat :=
  ((List.range n).map (fun index=>if Nat.gcd (index+1) n=1 then 1 else 0)).sum

end

section
universe u w
variable {V : Type u} {W : Type w}
def LabelIso.product (first : LabelIso V V) (second : LabelIso W W) : LabelIso (V × W) (V × W) where
  forward := fun v => (first.forward v.fst, second.forward v.snd)
  backward := fun v => (first.backward v.fst, second.backward v.snd)
  left_inverse := fun v => Prod.ext (first.left_inverse v.fst) (second.left_inverse v.snd)
  right_inverse := fun v => Prod.ext (first.right_inverse v.fst) (second.right_inverse v.snd)

end

section
universe u w
variable {I : Type u} {V : Type w}
def cyclicAtlasOrigin (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) (i : I) : CyclicAtlasVertex sizes :=
  ⟨i, ⟨0, positive i⟩⟩

theorem cyclic_atlas_orbit_iff_index (sizes : I → Nat) (positive : ∀ i, 0 < sizes i)
    (a b : CyclicAtlasVertex sizes) :
    SamePermutationOrbit (cyclicAtlasPermutation sizes positive) a b ↔ a.fst = b.fst := by sorry

end

section

def electionT2PermutationWordSign {V : Type} [DecidableEq V] : List V→List V→Int
  | _,[] => 1
  | columns,column::rest => (-1)^(columns.idxOf column)*electionT2PermutationWordSign (columns.erase column) rest

noncomputable def electionT2ActualRetainedNonrootWord {N : Type} (vertices : FiniteListing N)
    (root : N) (excluded : N→Prop) : List N := by
  classical
  exact vertices.elements.filter (fun v => decide (v≠root ∧ ¬excluded v))

def electionT2EqSourceTreeTupleNodes (root : Nat×List Nat) (retained excluded : List (Nat×List Nat)) :
    Fin (retained.length+excluded.length+1)→Nat×List Nat :=
  fun i => (root::(retained++excluded))[i.val]'(by
    have bound:=i.isLt
    simp only [List.length_cons,List.length_append]
    omega)

noncomputable def electionT2ActualExcludedWord {N : Type} (vertices : FiniteListing N)
    (excluded : N→Prop) : List N := by
  classical
  exact vertices.elements.filter (fun v => decide (excluded v))

abbrev ElectionT2EqOrbitWord := List (Nat × List Nat)

def electionT2EqInitial (word : List Nat) : ElectionT2EqOrbitWord :=
  (sortedMassList word).map (fun length => (length,[1]))

theorem numeric_anchor_index_cycle_present (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) : 0 < profile.multiplicity anchor.fst.val := by sorry

abbrev NumericCycleSelectionVector (profile : NumericCycleProfile) :=
  ∀ length : Fin (profile.bound + 1), Fin (profile.multiplicity length.val + 1)

end

section
universe u
variable {I : Type u}
def numericCycleAnchorSelection (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length) : NumericCycleSelectionVector profile :=
  fun index => if same : length = index.val then
    ⟨1, by
      have counts := congrArg profile.multiplicity same
      rw [← counts]
      omega⟩
  else ⟨0, Nat.zero_lt_succ _⟩

end

section
universe u
def numericCycleSelectionMultiplicity (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Nat) : Nat :=
  if within : length ≤ profile.bound then (selected ⟨length, Nat.lt_succ_of_le within⟩).val else 0

def numericCycleRemainderProfile (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : NumericCycleProfile where
  bound := profile.bound
  multiplicity length := profile.multiplicity length - numericCycleSelectionMultiplicity profile selected length
  zero := by rw [profile.zero]; exact Nat.zero_sub _
  outside length above := by rw [profile.outside length above]; exact Nat.zero_sub _

end

section
universe u
variable {I : Type u}
def numericCycleAnchorRemainder (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length) : NumericCycleProfile :=
  numericCycleRemainderProfile profile (numericCycleAnchorSelection profile length present)

end

section

def numericAnchorIndexRemainder (profile : NumericCycleProfile)
    (anchor : NumericCycleProfileIndex profile) : NumericCycleProfile :=
  numericCycleAnchorRemainder profile anchor.fst.val (numeric_anchor_index_cycle_present profile anchor)

def numericAnchoredRemainderProfile (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length)
    (selected : NumericCycleSelectionVector (numericCycleAnchorRemainder profile length present)) : NumericCycleProfile :=
  numericCycleRemainderProfile (numericCycleAnchorRemainder profile length present) selected

end

section
universe u
theorem numeric_cycle_selection_multiplicity_outside (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile)
    (length : Nat) (above : profile.bound < length) : numericCycleSelectionMultiplicity profile selected length = 0 := by sorry

theorem numeric_cycle_selection_multiplicity_zero (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    numericCycleSelectionMultiplicity profile selected 0 = 0 := by sorry

def numericCycleSelectedProfile (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := numericCycleSelectionMultiplicity profile selected
  zero := numeric_cycle_selection_multiplicity_zero profile selected
  outside := numeric_cycle_selection_multiplicity_outside profile selected

end

section

def numericCycleProfileSum (first second : NumericCycleProfile) : NumericCycleProfile where
  bound := max first.bound second.bound
  multiplicity := fun length => first.multiplicity length + second.multiplicity length
  zero := by rw [first.zero, second.zero]
  outside := by
    intro length beyond
    have firstBeyond : first.bound < length := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) beyond
    have secondBeyond : second.bound < length := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) beyond
    rw [first.outside length firstBeyond, second.outside length secondBeyond]

def numericAnchoredSelectedProfile (profile : NumericCycleProfile) (length : Nat)
    (present : 0 < profile.multiplicity length)
    (selected : NumericCycleSelectionVector (numericCycleAnchorRemainder profile length present)) : NumericCycleProfile :=
  numericCycleProfileSum (numericCycleSelectedProfile profile (numericCycleAnchorSelection profile length present))
    (numericCycleSelectedProfile (numericCycleAnchorRemainder profile length present) selected)

end

section
universe u
variable {I : Type u}
def NumericCycleProfileDivisible (profile : NumericCycleProfile) (period : Nat) : Prop :=
  ∀ length : Fin (profile.bound + 1), 0 < profile.multiplicity length.val → period ∣ length.val

end

section
universe u
variable {V : Type u}
def removeOrbitInventory (inventory : Nat → Nat) (length : Nat) : Nat → Nat :=
  fun i => if length = i then inventory i - 1 else inventory i

def numericCycleProfileRemoveUnit (profile : NumericCycleProfile) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := removeOrbitInventory profile.multiplicity 1
  zero := by simp [removeOrbitInventory, profile.zero]
  outside length above := by
    have zero := profile.outside length above
    simp [removeOrbitInventory, zero]

end

section

def NatPrefixSum (n : Nat) (weight : Nat → Nat) : Nat :=
  ((finListing n).elements.map (fun i => weight i.val)).sum

end

section
variable {V : Type}
def numericCycleProfileCycleCount (profile : NumericCycleProfile) : Nat :=
  NatPrefixSum (numericCycleProfileWeight profile + 1) profile.multiplicity

end

section
universe u w
variable {V : Type u} {I : Type w}
def numericCycleProfileQuotient (profile : NumericCycleProfile) (period : Nat)
    (periodPositive : 0 < period) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := fun length => profile.multiplicity (period * length)
  zero := by simp only [Nat.mul_zero, profile.zero]
  outside length above := by
    have lower := Nat.mul_le_mul_right length (Nat.succ_le_of_lt periodPositive)
    simp only [Nat.one_mul] at lower
    exact profile.outside (period * length) (Nat.lt_of_lt_of_le above lower)

def singleOrbitContentCell (fixedHeaderValue : NumericCycleProfile → Nat)
    (profile : NumericCycleProfile) (length : Nat) : Nat :=
  let _ : Decidable (NumericCycleProfileDivisible profile (length + 1)) :=
    inferInstanceAs (Decidable (∀ index : Fin (profile.bound + 1),
      0 < profile.multiplicity index.val → length + 1 ∣ index.val))
  if profile.multiplicity (length + 1) = 0 then 0 else
    if NumericCycleProfileDivisible profile (length + 1) then
      (length + 1) ^ (numericCycleProfileCycleCount profile - 1) *
        (profile.multiplicity (length + 1) *
          fixedHeaderValue (numericCycleProfileRemoveUnit
            (numericCycleProfileQuotient profile (length + 1) (Nat.zero_lt_succ length))))
    else 0

end

section

def numericInventoryRemoveCycle (profile : NumericCycleProfile) (length : Nat) (positive : 0 < length) : NumericCycleProfile where
  bound := profile.bound
  multiplicity := removeOrbitInventory profile.multiplicity length
  zero := by
    have different : length ≠ 0 := by omega
    simp [removeOrbitInventory, different, profile.zero]
  outside := by
    intro target beyond
    simp [removeOrbitInventory, profile.outside target beyond]

def profileAnchorPeriodContentCell (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (selected remainder output : NumericCycleProfile) (period : Nat) : Nat :=
  if 0 < output.multiplicity (period + 1) then
    singleOrbitContentCell headers selected period *
      blocks remainder (numericInventoryRemoveCycle output (period + 1) (Nat.zero_lt_succ period))
  else 0

def profileAnchorContentCell (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (selected remainder output : NumericCycleProfile) : Nat :=
  NatPrefixSum (numericCycleProfileWeight selected)
    (profileAnchorPeriodContentCell headers blocks selected remainder output)

def numericCycleSelectionBinomial (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : Int :=
  ((finListing (profile.bound + 1)).elements.map (fun length =>
    (Binomial (profile.multiplicity length.val) (selected length).val : Int))).prod

def numericCycleAnchorFromList (profile : NumericCycleProfile) :
    List (Fin (profile.bound + 1)) → Option (NumericCycleProfileIndex profile)
  | [] => none
  | length :: rest =>
    if positive : 0 < profile.multiplicity length.val then
      some ⟨length, ⟨0, positive⟩⟩
    else numericCycleAnchorFromList profile rest

def numericFirstCycleAnchor (profile : NumericCycleProfile) : Option (NumericCycleProfileIndex profile) :=
  numericCycleAnchorFromList profile (List.finRange (profile.bound + 1))

def emptyInventoryCoefficientCell (output : NumericCycleProfile) : Nat :=
  if numericCycleProfileWeight output = 0 then 1 else 0

end

section
universe u w
variable {A : Type u} {V : Type u} {W : Type w}
def OrbitInventoryEdgeKernel (leftBound rightBound : Nat) (leftInventory rightInventory : Nat → Nat) : Nat :=
  NatPrefixSum (leftBound + 1) (fun length => NatPrefixSum (rightBound + 1) (fun other =>
    leftInventory length * (rightInventory other * Nat.gcd length other)))


end

section

def numericCycleInventoryEqual (first second : NumericCycleProfile) : Bool :=
  decide (∀ length : Fin (max first.bound second.bound + 1),
    first.multiplicity length.val = second.multiplicity length.val)

def poolInventoryKernelCell (pools vertices output : NumericCycleProfile) : Int :=
  (2 ^ OrbitInventoryEdgeKernel (numericCycleProfileWeight pools) (numericCycleProfileWeight vertices)
    pools.multiplicity output.multiplicity : Nat)

def AlternatingSign (n : Nat) : Int := (-1 : Int) ^ n

end

section
universe u
variable {V : Type u}
def singletonOrbitInventory (length : Nat) : Nat → Nat := fun i => if length = i then 1 else 0

end

section

def unitPoolNumericProfile : NumericCycleProfile where
  bound := 1
  multiplicity := singletonOrbitInventory 1
  zero := rfl
  outside := by
    intro length beyond
    have different : 1 ≠ length := by omega
    simp [singletonOrbitInventory, different]

end

section
universe u
variable {V : Type u}
def nonemptySourceSign (k : Nat) : Int := if k = 0 then 0 else AlternatingSign (k + 1)

end

section

abbrev numericFixedRootProfile := unitPoolNumericProfile

def numericRootPoolProfile (selected : NumericCycleProfile) : NumericCycleProfile :=
  numericCycleProfileSum numericFixedRootProfile selected

end

section
universe u w
variable {V : Type u} {W : Type w}
def RootExitIsomorphic (root exit : V) (edges target : V → V → Prop) : Prop :=
  ∃ labels : GraphIso edges target, labels.forward root = root ∧ labels.forward exit = exit

def rootExitFamilySetoid (root exit : V) (family : (V → V → Prop) → Prop) : Setoid {edges // family edges} where
  r := fun first second => RootExitIsomorphic root exit first.val second.val
  iseqv := ⟨fun graph => root_exit_iso_refl root exit graph.val, root_exit_iso_symm, root_exit_iso_trans⟩

end

section
universe u
variable {V : Type u}
def orbitCycleSizes {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) : Fin (slots + 1) → Nat :=
  fun i => (length + 1) * (sizes i + 1)

abbrev OrbitCycleVertex {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :=
  CyclicAtlasVertex (orbitCycleSizes length sizes)

end

section
universe u w
variable {V : Type u} {W : Type w}
def PointedRegion (V : Type u) := Sigma (fun h : V => StrongRootedGraph V h)

end

section
universe u
variable {V : Type u}
abbrev ReturnCycleVertex {slots : Nat} (sizes : Fin (slots + 1) → Nat) :=
  CyclicAtlasVertex (fun i => sizes i + 1)

end

section
universe u w
variable {V : Type u} {W : Type w}
def GraphIso.refl (E : V → V → Prop) : GraphIso E E where
  forward := id
  backward := id
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl
  edge_iff := fun _ _ => Iff.rfl

def GraphIso.symm {E : V → V → Prop} {F : W → W → Prop}
    (iso : GraphIso E F) : GraphIso F E where
  forward := iso.backward
  backward := iso.forward
  left_inverse := iso.right_inverse
  right_inverse := iso.left_inverse
  edge_iff := by
    intro a b
    have h := (iso.edge_iff (iso.backward a) (iso.backward b)).symm
    simpa only [iso.right_inverse] using h

def GraphIso.trans {U : Type u} {E : V → V → Prop} {F : W → W → Prop}
    {G : U → U → Prop} (first : GraphIso E F) (second : GraphIso F G) : GraphIso E G where
  forward := fun v => second.forward (first.forward v)
  backward := fun w => first.backward (second.backward w)
  left_inverse := by
    intro v
    rw [second.left_inverse, first.left_inverse]
  right_inverse := by
    intro w
    rw [first.right_inverse, second.right_inverse]
  edge_iff := fun a b => (first.edge_iff a b).trans (second.edge_iff _ _)

def graphFamilyPlainSetoid (family : (V → V → Prop) → Prop) : Setoid {edges // family edges} where
  r := fun first second => Nonempty (GraphIso first.val second.val)
  iseqv := ⟨fun graph => ⟨GraphIso.refl graph.val⟩,
    fun ⟨labels⟩ => ⟨labels.symm⟩,
    fun ⟨first⟩ ⟨second⟩ => ⟨first.trans second⟩⟩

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

def componentOf (E : V → V → Prop) (v : V) : Component E :=
  Quotient.mk (sccSetoid E) v

def Condensation (E : V → V → Prop) (C D : Component E) : Prop :=
  C ≠ D ∧ ∃ a b, componentOf E a = C ∧ componentOf E b = D ∧ E a b

abbrev SourceComponent (E : V → V → Prop) := {C : Component E // Source (Condensation E) C}

abbrev HeaderElection (E : V → V → Prop) :=
  ∀ C : SourceComponent E, {v : V // componentOf E v = C.val}

def electionRelation (E : V → V → Prop) (election : HeaderElection E) : Option V → Option V → Prop
  | none, none => False
  | none, some v => ∃ C : SourceComponent E, (election C).val = v
  | some _, none => False
  | some a, some b => E a b

def EveryElectionReducible (E : V → V → Prop) : Prop :=
  ∀ election : HeaderElection E, T1T2Collapse (electionRelation E election) none

def SomeElectionReducible (E : V → V → Prop) : Prop :=
  ∃ election : HeaderElection E, T1T2Collapse (electionRelation E election) none

def ElectionModeValid (mode : ElectionMode) (E : V → V → Prop) : Prop :=
  match mode with
  | .some => SomeElectionReducible E
  | .every => EveryElectionReducible E

end

section
universe u w
variable {V : Type u} {W : Type w}
def componentRelation (E : V → V → Prop) (C : Component E) := inducedRelation E (fun v => componentOf E v = C)

end

section
universe u v
variable {V : Type u} {Q : Type v}
def rootSkeleton (E : V → V → Prop) (h : V) :=
  quotientRelation E (componentOf (deleteVertex E h))

end

section
universe u
variable {V : Type u}
def ComponentEntryAt (E : V → V → Prop) (C : Component E) (h : {v : V // componentOf E v = C}) : Prop :=
  ∀ a b, E a b → componentOf E b = C → componentOf E a ≠ C → b = h.val

def NonSourceElectionRegions (E : V → V → Prop) : Prop :=
  ∀ C : Component E, ¬ Source (Condensation E) C →
    ∃ h : {v : V // componentOf E v = C}, ComponentEntryAt E C h ∧ T1T2Collapse (componentRelation E C) h

end

section
variable {V W : Type}
abbrev ElectionModeOriginalUnlabeledGraphs (mode : ElectionMode) (V : Type) :=
  Quotient (graphFamilyPlainSetoid (fun E : V→V→Prop => Loopless E ∧ ElectionModeValid mode E))

end

section
universe u w
variable {V : Type u} {W : Type w}
def ElectionGraph (mode : ElectionMode) (V : Type u) :=
  {E : V → V → Prop // Loopless E ∧ ElectionModeValid mode E}

end

section
universe u
variable {V : Type u}
abbrev FixedElectionGraph (mode : ElectionMode) (permutation : LabelIso V V) :=
  {graph : ElectionGraph mode V // electionRelationFixed permutation graph.val}

end

section
variable {V W : Type}
abbrev ElectionModeOriginalUnlabeledLoopedGraphs (mode : ElectionMode) (V : Type) :=
  Quotient (graphFamilyPlainSetoid ((ElectionModeValid mode) : (V→V→Prop)→Prop))

end

section
universe u w
variable {V : Type u} {W : Type w}
theorem same_permutation_orbit_refl (permutation : LabelIso V V) (a : V) :
    SamePermutationOrbit permutation a a := by sorry

theorem same_permutation_orbit_symm {permutation : LabelIso V V} {a b : V}
    (same : SamePermutationOrbit permutation a b) : SamePermutationOrbit permutation b a := by sorry

theorem same_permutation_orbit_trans {permutation : LabelIso V V} {a b c : V}
    (first : SamePermutationOrbit permutation a b)
    (second : SamePermutationOrbit permutation b c) : SamePermutationOrbit permutation a c := by sorry

def permutationOrbitSetoid (permutation : LabelIso V V) : Setoid V where
  r := SamePermutationOrbit permutation
  iseqv := ⟨same_permutation_orbit_refl permutation,
    same_permutation_orbit_symm, same_permutation_orbit_trans⟩

def PermutationOrbit (permutation : LabelIso V V) := Quotient (permutationOrbitSetoid permutation)

def permutationOrbitOf (permutation : LabelIso V V) (v : V) : PermutationOrbit permutation :=
  Quotient.mk (permutationOrbitSetoid permutation) v

end

section
universe u
variable {V : Type u}
theorem permutation_orbit_representative_exists (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) :
    ∃ v, permutationOrbitOf permutation v = orbit := by sorry

noncomputable def permutationOrbitRepresentative (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) : V :=
  Classical.choose (permutation_orbit_representative_exists permutation orbit)

end

section
universe u w z
variable {V : Type u} {W : Type w} {I : Type z}
def cyclicAtlasOrbitIndexLabels (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) :
    LabelIso (PermutationOrbit (cyclicAtlasPermutation sizes positive)) I where
  forward := Quotient.lift Sigma.fst (fun a b same => (cyclic_atlas_orbit_iff_index sizes positive a b).mp same)
  backward := fun i => permutationOrbitOf (cyclicAtlasPermutation sizes positive) (cyclicAtlasOrigin sizes positive i)
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h v => exact Quotient.sound ((cyclic_atlas_orbit_iff_index sizes positive _ v).mpr rfl)
  right_inverse := fun _ => rfl

end

section
universe u w
variable {A : Type u} {B : Type w}
theorem mem_uniqueList {a : A} {xs : List A} : a ∈ uniqueList xs ↔ a ∈ xs := by sorry

noncomputable def listingFromCover (xs : List A) (complete : ∀ a, a ∈ xs) : FiniteListing A :=
  ⟨uniqueList xs, uniqueList_nodup xs, fun a => mem_uniqueList.mpr (complete a)⟩

noncomputable def quotientListing (listing : FiniteListing A) (setoid : Setoid A) :
    FiniteListing (Quotient setoid) :=
  listingFromCover (listing.elements.map (Quotient.mk setoid)) (by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h a => exact List.mem_map.mpr ⟨a, listing.complete a, rfl⟩)

end

section
universe u w
variable {V : Type u} {W : Type w}
noncomputable def permutationOrbitListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (PermutationOrbit permutation) := quotientListing vertices (permutationOrbitSetoid permutation)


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
universe u w z
variable {I : Type u} {C : Type w} {V : Type z}
noncomputable def remainingCycleListing (cycles : FiniteListing I) (anchor : I) :
    FiniteListing (RootComplement anchor) := subtypeListing cycles (fun i => i ≠ anchor)

end

section

noncomputable def electionT2PhysicalChoiceRetainedWord {N : Type} (vertices : FiniteListing N)
    (nodes : N→Nat×List Nat) (data : ElectionT2PhysicalRootRetainedChoice N) : List (Nat×List Nat) :=
  ((subtypeListing (remainingCycleListing vertices data.fst) data.snd).elements.map (fun v => nodes v.val.val))

noncomputable def electionT2PhysicalChoiceReturnedKey {N : Type} (vertices : FiniteListing N)
    (nodes : N→Nat×List Nat) (data : ElectionT2PhysicalRootRetainedChoice N) : Nat×List Nat :=
  electionT2EqSourceBlockReturnedOrbit (nodes data.fst) (electionT2PhysicalChoiceRetainedWord vertices nodes data)

end

section
universe u
variable {V : Type u}
noncomputable def partitionBlockListing (vertices : FiniteListing V) (partition : Setoid V)
    (block : Quotient partition) : FiniteListing (PartitionBlock partition block) :=
  subtypeListing vertices _

theorem nat_member_le_list_sum {n : Nat} {values : List Nat} (member : n ∈ values) : n ≤ values.sum := by sorry

end

section

def standaloneUnlabeledWordProfile (word : List Nat)
    (positive : ∀ length, length ∈ word → 0 < length) : NumericCycleProfile where
  bound := word.sum
  multiplicity := word.count
  zero := List.count_eq_zero_of_not_mem (fun present => Nat.lt_irrefl 0 (positive 0 present))
  outside _length beyond := List.count_eq_zero_of_not_mem
    (fun present => Nat.not_le_of_gt beyond (nat_member_le_list_sum present))

end

section
universe u w
variable {A : Type u} {B : A → Type w}
theorem listSigma_nodup {xs : List A} {values : ∀ a, List (B a)}
    (nodup : xs.Nodup) (rows : ∀ a, (values a).Nodup) : (listSigma xs values).Nodup := by sorry

theorem mem_listSigma {xs : List A} {values : ∀ a, List (B a)} {a : A} {b : B a} :
    Sigma.mk a b ∈ listSigma xs values ↔ a ∈ xs ∧ b ∈ values a := by sorry

def sigmaListing (first : FiniteListing A) (second : ∀ a, FiniteListing (B a)) :
    FiniteListing (Sigma B) where
  elements := listSigma first.elements (fun a => (second a).elements)
  nodup := listSigma_nodup first.nodup (fun a => (second a).nodup)
  complete := fun value => mem_listSigma.mpr
    ⟨first.complete value.fst, (second value.fst).complete value.snd⟩

end

section
variable {V : Type}
def unrestrictedCycleProfileWord (profile : NumericCycleProfile) : List Nat :=
  ((sigmaListing (finListing (profile.bound + 1))
    (fun length => finListing (profile.multiplicity length.val))).elements.map
      (numericCycleProfileIndexLength profile))

end

end ReducibleFlow.Formal

end NativeArithmeticInstances

namespace ReducibleFlow.Statement
open Classical
open ReducibleFlow.Formal
open scoped BigOperators
section

def source (n : Nat) (h : Fin n) : Nat :=
  Nat.card (SimpleCoreFamily (RootedSource h))

def rooted (n : Nat) (h : Fin n) : Nat :=
  Nat.card (SimpleCoreFamily (RootedReducible h))

structure IdentitySpecification : Prop where
  rootedLoops : ∀ n (h : Fin n), Nat.card {E : Fin n → Fin n → Prop // RootedReducible h E} =
    rooted n h * 2^n
  sourceLoops : ∀ n (h : Fin n), Nat.card {E : Fin n → Fin n → Prop // RootedSource h E} =
    source n h * 2^(n-1)
  endpointLoops : ∀ n (h t : Fin n), Nat.card {E : Fin n → Fin n → Prop // RootedSourceSink h t E} =
    Nat.card (SimpleCoreFamily (RootedSourceSink h t)) * 2^(n-2)
  entryFactor : ∀ n (h : Fin n), rooted n h=2^(n-1)*source n h
  encoding : ∀ n (h : Fin n) (E : Fin n → Fin n → Prop), Loopless E → RootedReducible h E →
    Source (encodeEntryLoops E h) h ∧ Flow (encodeEntryLoops E h) h ∧
      T1T2Collapse (encodeEntryLoops E h) h ∧ decodeEntryLoops (encodeEntryLoops E h) h=E
  decoding : ∀ n (h : Fin n) (E : Fin n → Fin n → Prop), Source E h → Flow E h → T1T2Collapse E h →
    Loopless (decodeEntryLoops E h) ∧ RootedReducible h (decodeEntryLoops E h) ∧
      encodeEntryLoops (decodeEntryLoops E h) h=E
  encodeEquivariant : ∀ n (h : Fin n) (E F : Fin n → Fin n → Prop), RootedIsomorphic h E F →
    RootedIsomorphic h (encodeEntryLoops E h) (encodeEntryLoops F h)
  decodeEquivariant : ∀ n (h : Fin n) (E F : Fin n → Fin n → Prop), RootedIsomorphic h E F →
    RootedIsomorphic h (decodeEntryLoops E h) (decodeEntryLoops F h)
  orbitCount : ∀ n (h : Fin n), Nat.card (SimpleReducibleOrbits h)=Nat.card (LoopySourceOrbits h)


theorem identity_package : IdentitySpecification := by sorry

structure StructuralSpecification : Prop where
  hu : ∀ n (E : Fin n → Fin n → Prop) h, Flow E h →
    (T1T2Collapse E h ↔ HUreducible E h)
  singleEntry : ∀ n (E : Fin n → Fin n → Prop), Strong E →
    ((∀ h, T1T2Collapse E h) ↔ SingleEntryAfterDeletion E)
  reversal : ∀ n (E : Fin n → Fin n → Prop), Strong E →
    (∀ h, T1T2Collapse E h) → ∀ h, T1T2Collapse (fun a b => E b a) h


theorem structural_package : StructuralSpecification := by sorry

def edges {n : Nat} (E : Fin n → Fin n → Prop) : Nat :=
  Nat.card {pair : Fin n × Fin n // E pair.1 pair.2}


structure EdgeSpecification : Prop where
  upper : ∀ n (E : Fin n → Fin n → Prop), Strong E → Loopless E →
    (∀ h, T1T2Collapse E h) → edges E ≤ 2*(n-1)
  doubledTree : ∀ n (h : Fin n) (tree : RootedParentTree (Fin n) h),
    Strong (doubledTree tree) ∧ Loopless (doubledTree tree) ∧
    (∀ root, T1T2Collapse (doubledTree tree) root) ∧ edges (doubledTree tree) = 2*(n-1)


theorem edge_package : EdgeSpecification := by sorry

structure TerminalSpecification : Prop where
  structureTheorem : ∀ n (E : Fin n → Fin n → Prop) a b, TwoRootTerminal E a b →
    ExactlyOnePredecessor E a ∧ ExactlyOnePredecessor E b ∧
    (∀ v, v ≠ a → v ≠ b → ExactlyTwoPredecessors E v) ∧ (∀ root, T1T2Collapse E root)
  count : ∀ n (a b : Fin n), b ≠ a →
    Nat.card {E : Fin n → Fin n → Prop // TwoRootTerminal E a b} =
      (n-2).factorial * 3^(n-2)


theorem terminal_package : TerminalSpecification := by sorry

end

section
universe u
def programWithin (N : Nat) : LabeledTableAddress → Prop
  | .binomial n k | .blocks n k | .acyclic n k => n≤N ∧ k≤N
  | .dyadic e => e≤N*N
  | .strong n | .source n | .rooted n => n≤N
  | .reachable a n k => a≤N ∧ n≤N ∧ k≤N
  | .marked u v k => u+v≤N ∧ k≤N
  | .markedReachable a u v k => a≤N ∧ u+v≤N ∧ k≤N

instance programWithinDecidable (N : Nat) (address : LabeledTableAddress) :
    Decidable (programWithin N address) := by sorry

def programMainRank (N mass stage index : Nat) : Nat :=
  N*N+1+(N+1)*(N+1)+(mass*8+stage)*(N+1)+index

def programRank (N : Nat) : LabeledTableAddress → Nat
  | .binomial n k => N*N+1+n*(N+1)+k
  | .dyadic e => e
  | .strong n => programMainRank N n 0 0
  | .blocks n k => programMainRank N n 1 k
  | .acyclic n k => programMainRank N n 2 k
  | .marked u v k => programMainRank N (u+v) 3 k
  | .reachable _ n k => programMainRank N n 4 k
  | .markedReachable _ u v k => programMainRank N (u+v) 5 k
  | .source n => programMainRank N n 6 0
  | .rooted n => programMainRank N n 7 0

def programProduct (first : List A) (second : List B) : List (A×B) :=
  first.flatMap (fun a => second.map (fun b => (a,b)))

def programRawCells (N : Nat) : List LabeledTableAddress :=
  let points := List.range (N+1)
  let pairs := programProduct points points
  let triples := programProduct points pairs
  let quadruples := programProduct points triples
  ((List.range (N*N+1)).map LabeledTableAddress.dyadic) ++
    pairs.map (fun p => .binomial p.1 p.2) ++ points.map LabeledTableAddress.strong ++
    pairs.map (fun p => .blocks p.1 p.2) ++ pairs.map (fun p => .acyclic p.1 p.2) ++
    triples.map (fun p => .reachable p.1 p.2.1 p.2.2) ++
    triples.map (fun p => .marked p.1 p.2.1 p.2.2) ++
    quadruples.map (fun p => .markedReachable p.1 p.2.1 p.2.2.1 p.2.2.2) ++
    points.map LabeledTableAddress.source ++ points.map LabeledTableAddress.rooted

def programCells (N : Nat) : List LabeledTableAddress :=
  (programRawCells N |>.filter (fun a => decide (programWithin N a))).mergeSort
    (fun a b => decide (programRank N a≤programRank N b))

def programSum : List (CachedIntExpr A) → CachedIntExpr A
  | [] => .literal 0
  | first::rest => .add first (programSum rest)

def programPrefix (n : Nat) (term : Nat → CachedIntExpr A) : CachedIntExpr A :=
  programSum ((List.finRange n).map (fun i => term i.val))

abbrev ProgramExpr := CachedIntExpr LabeledTableAddress


def programSource (size : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal 0) (fun n => programPrefix (n+1) (fun k => .read (.reachable 1 n k)))

def programStrong (size : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal 0) (fun previous => Nat.casesOn previous (.literal 1) (fun n =>
    programPrefix (n+2) (fun m =>
      .mul (.mul (.read (.binomial (n+1) m)) (.read (.dyadic (n+1-m))))
        (programPrefix (n+2) (fun k => .read (.markedReachable 1 (n+1-m) m k))))))

def programDag (n k : Nat) : ProgramExpr :=
  if k=0 then .literal (if n=0 then 1 else 0) else
  if k≤n then programPrefix k (fun j => .mul (.literal ((-1 : Int)^(j+2)))
    (programPrefix (n-k+1) (fun i =>
      .mul (.mul (.mul (.read (.binomial n (j+1+i))) (.read (.blocks (j+1+i) (j+1))))
        (.read (.dyadic ((j+1+i)*(k-(j+1))))))
        (.read (.acyclic (n-(j+1+i)) (k-(j+1))))))) else .literal 0

def programReach (a n k : Nat) : ProgramExpr :=
  if k=0 then .literal (if n=0 then 1 else 0) else
    .sub (.mul (.read (.dyadic (a*k))) (.read (.acyclic n k)))
      (programPrefix k (fun m => programPrefix (n+1) (fun s =>
        .mul (.mul (.mul (.read (.binomial n s)) (.read (.reachable a s m)))
          (.read (.dyadic ((n-s)*m)))) (.read (.acyclic (n-s) (k-m))))))

def programMarked (u v k : Nat) : ProgramExpr :=
  programPrefix (k+1) (fun m =>
    .mul (.mul (.mul (.literal ((-1 : Int)^m)) (.read (.acyclic u (k-m))))
      (.read (.blocks v m))) (.read (.dyadic (u*m))))

def programRooted (size : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal 0) (fun n => .mul (.read (.dyadic n)) (.read (.source (n+1))))

def programMarkedReach (a u v k : Nat) : ProgramExpr :=
  if k=0 then .literal (if u=0 ∧ v=0 then 1 else 0) else
    .sub (.mul (.read (.dyadic (a*k))) (.read (.marked u v k)))
      (programPrefix k (fun m => programPrefix (u+1) (fun i => programPrefix (v+1) (fun j =>
        .mul (.mul (.mul (.mul (.read (.binomial u i)) (.read (.binomial v j)))
          (.read (.markedReachable a i j m))) (.read (.dyadic ((u-i)*m))))
          (.read (.marked (u-i) (v-j) (k-m)))))))

def programBits (N : Nat) := 60*(N+1)*(N+1)+2

def programAddressKey : LabeledTableAddress → Nat×List Nat
  | .binomial n k => (0,[n,k])
  | .dyadic e => (1,[e])
  | .strong n => (2,[n])
  | .blocks n k => (3,[n,k])
  | .acyclic n k => (4,[n,k])
  | .reachable a n k => (5,[a,n,k])
  | .marked u v k => (6,[u,v,k])
  | .markedReachable a u v k => (7,[a,u,v,k])
  | .source n => (8,[n])
  | .rooted n => (9,[n])

def programStore (values : LabeledTableAddress → Int) (target : LabeledTableAddress) (value : Int) :=
  fun address => if programAddressKey address=programAddressKey target then value else values address

def programOperandValues {Address : Type u} (values : Address → Int) (expression : CachedIntExpr Address) : List Int :=
  expression.recOn (fun value => [value]) (fun address => [values address])
    (fun first second left right => (first.eval values+second.eval values)::(left++right))
    (fun first second left right => (first.eval values-second.eval values)::(left++right))
    (fun first second left right => (first.eval values*second.eval values)::(left++right))

end

section

def sShift (f : RationalSeries) : RationalSeries | 0 => 0 | n+1 => f n

def strongRoot : Nat → Nat
  | 0 => 0
  | n+1 => Nat.card (StrongRootedGraph (Fin (n+1)) ⟨0,Nat.zero_lt_succ n⟩)

def sourceSink : Nat → Nat
  | 0 => 0
  | 1 => Nat.card (SimpleCoreFamily (RootedSourceSink (0 : Fin 1) (0 : Fin 1)))
  | n+2 => Nat.card (FreshSourceSinkGraph (Fin (n+1)) ⟨0,Nat.zero_lt_succ n⟩)

def rootedExit : Nat → Nat
  | 0 => 0
  | 1 => Nat.card (SimpleCoreFamily (RootedExit (0 : Fin 1) (0 : Fin 1)))
  | n+2 => Nat.card (SimpleCoreFamily (RootedExit (0 : Fin (n+2)) (1 : Fin (n+2))))

structure ExitSpecification (A F : Nat → Nat → Nat → Nat) : Prop where
  empty : ∀ a k, F a 0 k = 0
  step : ∀ a n k, (F a (n+1) k : Int) = (A a (n+1) k : Int) -
    ∑ s ∈ Finset.range n, (n.choose s : Int) * ∑ m ∈ Finset.range (k+1),
      (F a (s+1) m : Int) * (A (a+(s+1)) (n-s) (k-m) : Int)
  one : rootedExit 1 = 1
  count : ∀ n, (rootedExit (n+2) : Int) = (strongRoot (n+2) : Int) +
    ∑ m ∈ Finset.range (n+1), (n.choose m : Int) * (strongRoot (m+1) : Int) *
      ∑ k ∈ Finset.range (n+2-(m+1)+1), (F (m+1) (n+2-(m+1)) k : Int)
  above : ∀ a n k, n < k → F a n k = 0


structure SinkSpecification (A T : Nat → Nat → Nat → Nat) : Prop where
  empty : ∀ a, T a 0 0 = 1
  step : ∀ a n k, (T a n k : Int) = (2^n : Nat) * (A a n k : Int) -
    ∑ s ∈ Finset.range n, (n.choose s : Int) * ∑ m ∈ Finset.range k,
      (T a s m : Int) * (A (a+s) (n-s) (k-m) : Int)
  one : sourceSink 1 = 1
  two : sourceSink 2 = 1
  count : ∀ n, (sourceSink (n+3) : Int) = 2 * ∑ k ∈ Finset.range (n+2), (T 1 (n+1) k : Int)
  above : ∀ a n k, n < k → T a n k = 0

def ordinaryKernel (n : Nat) : Int := n * strongRoot n

def everywhere (n : Nat) : Nat := Nat.card (RootSubsetGraph (Fin n) (fun _ => True))

def somewhere (n : Nat) : Nat := Nat.card (SomewhereStrongGraph (Fin n))

def electionStrong (mode : ElectionMode) : Nat → Nat :=
  ElectionMode.casesOn (motive := fun _ => Nat → Nat) mode somewhere everywhere

def correctionKernel (mode : ElectionMode) (n : Nat) : Int :=
  (electionStrong mode n : Int) - ordinaryKernel n


def election (mode : ElectionMode) (n : Nat) : Nat :=
  Nat.card (SimpleCoreFamily (V := Fin n) (ElectionModeValid mode))

structure ElectionSpecification (mode : ElectionMode) (B D : Nat → Nat → Nat → Int) : Prop where
  blockEmpty : ∀ ku km, B 0 ku km = if ku=0 ∧ km=0 then 1 else 0
  blockAbove : ∀ n ku km, n < ku+km → B n ku km = 0
  blockZero : ∀ n, B (n+1) 0 0 = 0
  blockStep : ∀ n ku km, B (n+1) ku km = ∑ i ∈ Finset.range (n+1), (n.choose i : Int) *
    ((if 0 < ku then ordinaryKernel (i+1) * B (n-i) (ku-1) km else 0) +
     (if 0 < km then correctionKernel mode (i+1) * B (n-i) ku (km-1) else 0))
  dagEmpty : ∀ ku km, D 0 ku km = if ku=0 ∧ km=0 then 1 else 0
  dagAbove : ∀ n ku km, n < ku+km → D n ku km = 0
  dagZero : ∀ n, D (n+1) 0 0 = 0
  dagStep : ∀ n ku km, ku ≤ n+1 → km ≤ n+1 → D (n+1) ku km =
    ∑ a ∈ Finset.range (ku+1), ∑ b ∈ Finset.range (km+1), ∑ i ∈ Finset.range (n+1),
      (if a+b=0 then 0 else (-1 : Int)^(a+b+1)) * ((n+1).choose (i+1) : Int) *
      B (i+1) a b * (2^((i+1)*(ku-a)) : Nat) * D (n-i) (ku-a) (km-b)
  graphCount : ∀ n, (election mode n : Int) =
    ∑ ku ∈ Finset.range (n+1), ∑ km ∈ Finset.range (n+1), D n ku km


theorem election_package (mode : ElectionMode) : ∃ B D, ElectionSpecification mode B D := by sorry

def moment (n s : Nat) : Nat :=
  Nat.card (RootSubsetGraph (Fin n) (fun h => h.val < s))

def strong (n : Nat) : Nat := Nat.card (StrongSimpleGraph (Fin n))

def headers {n : Nat} (E : Fin n → Fin n → Prop) : Nat :=
  Nat.card {h : Fin n // T1T2Collapse E h}

def distribution (n j : Nat) : Nat :=
  Nat.card {E : Fin n → Fin n → Prop // Strong E ∧ Loopless E ∧ headers E = j}

structure MomentSpecification : Prop where
  binomial : ∀ n s, s ≤ n → n.choose s * moment n s =
    ∑ j ∈ Finset.range (n+1), j.choose s * distribution n j
  inversion : ∀ n j, j ≤ n → (distribution n j : Int) =
    ∑ t ∈ Finset.range (n-j+1), (-1 : Int)^t * ((j+t).choose j : Int) *
      (n.choose (j+t) : Int) * (moment n (j+t) : Int)
  noSingleHeader : ∀ n, 2 ≤ n → ∀ E : Fin n → Fin n → Prop, Strong E → headers E ≠ 1
  singletonClassEmpty : ∀ n, 2 ≤ n → distribution n 1 = 0
  somewhereCount : ∀ n, (somewhere n : Int) = ∑ t ∈ Finset.range n,
    (-1 : Int)^(t+2) * (n.choose (t+1) : Int) * (moment n (t+1) : Int)
  oneRoot : ∀ n, 1 ≤ n → moment n 1 = strongRoot n
  allRoots : ∀ n, moment n n = everywhere n
  everywhereClass : ∀ n, everywhere n = distribution n n
  total : ∀ n, (∑ j ∈ Finset.range (n+1), distribution n j) = strong n


theorem moment_package : MomentSpecification := by sorry

def blocks (n : Nat) : Nat := Nat.card (SeseBlockStructure (Fin n))

end

section
universe u
def programBlock (size blocks : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal (if blocks=0 then 1 else 0)) (fun n =>
    Nat.casesOn blocks (.literal 0) (fun k => programPrefix (n+1) (fun i =>
      .mul (.mul (.mul (.read (.binomial n i)) (.literal (i+1))) (.read (.strong (i+1))))
        (.read (.blocks (n-i) k)))))

def programExpression : LabeledTableAddress → ProgramExpr
  | .binomial 0 k => .literal (if k=0 then 1 else 0)
  | .binomial (_+1) 0 => .literal 1
  | .binomial (n+1) (k+1) => .add (.read (.binomial n k)) (.read (.binomial n (k+1)))
  | .dyadic 0 => .literal 1
  | .dyadic (n+1) => .add (.read (.dyadic n)) (.read (.dyadic n))
  | .strong n => programStrong n
  | .blocks n k => programBlock n k
  | .acyclic n k => programDag n k
  | .reachable a n k => programReach a n k
  | .marked u v k => programMarked u v k
  | .markedReachable a u v k => programMarkedReach a u v k
  | .source n => programSource n
  | .rooted n => programRooted n


def programOperations (N : Nat) : Nat :=
  ((programCells N).map (fun a => (programExpression a).operations)).sum

def programBitCharge (M : Nat → Nat) (N : Nat) :=
  (2*programOperations N+2*(programCells N).length)*8*M (programBits N)

def programRun : List LabeledTableAddress → (LabeledTableAddress → Int) → (LabeledTableAddress → Int)
  | [],values => values
  | target::rest,values => programRun rest (programStore values target ((programExpression target).eval values))

def programCache (N : Nat) := programRun (programCells N) (fun _ => 0)

def programIntermediates : List LabeledTableAddress → (LabeledTableAddress → Int) → List Int
  | [],_ => []
  | target::rest,values => programOperandValues values (programExpression target) ++
      programIntermediates rest (programStore values target ((programExpression target).eval values))

structure ProgramSpecification : Prop where
  strong : ∀ N n, 0<N → n≤N → programCache N (.strong n)=(strongRoot n : Int)
  source : ∀ N n, n+1≤N → programCache N (.source (n+1))=(source (n+1) 0 : Int)
  rooted : ∀ N n, n+1≤N → programCache N (.rooted (n+1))=(rooted (n+1) 0 : Int)
  arithmetic : ∀ N, programOperations N≤100*(N+1)^7
  operands : ∀ N, 0<N → ∀ value, value∈programIntermediates (programCells N) (fun _ => 0) →
    value.natAbs<2^(programBits N-1)
  bits : ∀ N, programBits N≤62*(N+1)^2
  bitCost : ∀ M growth, (∀ bits, 0<bits → bits≤M bits) → Monotone M →
    (∀ bits, 0<bits → M (248*bits)≤growth*M bits) → ∀ N, 0<N →
      programBitCharge M N≤(225280*growth)*(N^7*M (N*N))

def programmedReach (a n k : Nat) : Nat :=
  (programCache (a+n+k+1) (.reachable a n k)).toNat

theorem executable_labeled_package : ProgramSpecification ∧
    ∃ T F, SinkSpecification programmedReach T ∧ ExitSpecification programmedReach F := by sorry

end

section

def flat (n : Nat) : Nat := Nat.card (ValidFlatGraph (Fin (n+1)) (0 : Fin (n+1)))

def flatCoefficients : RationalSeries := fun n => mkRat (flat n : Int) n.factorial

def sExp (f : RationalSeries) : RationalSeries
  | 0 => 1
  | n+1 => mkRat 1 (n+1) * ((List.finRange (n+1)).map (fun i =>
      (i.val+1 : Nat)*f (i.val+1)*sExp f (n-i.val))).sum
termination_by n => n
decreasing_by omega

def sProduct (f g : RationalSeries) : RationalSeries :=
  fun n => ((List.finRange (n+1)).map (fun i => f i.val*g (n-i.val))).sum

def sOne : RationalSeries := fun n => if n=0 then 1 else 0

def numerator (tau : RationalSeries) : RationalSeries :=
  sProduct (sProduct tau (sExp tau)) (fun n => 2*sExp tau n-sOne n)


def denominator (tau : RationalSeries) : RationalSeries :=
  fun n => 2*sExp tau n-sOne n-2*sProduct tau (sExp tau) n

def returns (n : Nat) : Nat := Nat.card (ReturnLeafGraph (Fin (n+1)) (0 : Fin (n+1)))

def returnCoefficients : RationalSeries := fun n => mkRat (returns n : Int) n.factorial

def sPower (f : RationalSeries) : Nat → RationalSeries
  | 0 => sOne
  | k+1 => sProduct (sPower f k) f

def sCompose (f g : RationalSeries) : RationalSeries :=
  fun n => ((List.finRange (n+1)).map (fun k => f k.val*sPower g k.val n)).sum

structure SeriesSpecification (tau marked blockSeries : RationalSeries) : Prop where
  tauZero : tau 0=0
  flat : flatCoefficients=sExp tau
  tauEquation : tau=sShift (sProduct
    (fun n => 2*sExp tau n-sOne n)
    (fun n => 2*sExp tau n-sOne n-tau n))
  denominatorUnit : denominator tau 0=1
  markedEquation : sProduct (denominator tau) marked=numerator tau
  returns : returnCoefficients=fun n => sExp tau n+marked n
  blockZero : blockSeries 0=0
  blockEquation : blockSeries=sShift (sCompose returnCoefficients blockSeries)

theorem series_package : ∃ tau marked blockSeries, SeriesSpecification tau marked blockSeries ∧
    (∀ n, blockSeries n=mkRat (blocks n : Int) n.factorial) ∧
    (∀ n, mkRat (everywhere (n+1) : Int) n.factorial=sCompose flatCoefficients blockSeries n) ∧
    (∀ t p c, SeriesSpecification t p c → t=tau ∧ p=marked ∧ c=blockSeries) := by sorry

end

section
universe u
variable {V : Type u} [Finite V]
instance finitePartitions [Finite V] : Finite (Setoid V) := by sorry

end

section
universe u v
def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a

def populationProduct {A : Type u} [Finite A] {R : Type v} [CommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∏ a, weight a

end

section
universe u
variable {V : Type u} [Finite V]
def massWeight (capacity : V → Nat) (E : V → V → Prop) : Nat :=
  populationProduct (fun v => capacity v ^ Nat.card {w : V // E v w})

end

section
universe u
variable {V : Type u} [Finite V]
instance finiteSomewhereGraphs [Finite V] : Finite (SomewhereStrongGraph V) := by sorry

end

section
universe u
variable {V : Type u} [Finite V]
def headerMass (capacity : V → Nat) : Nat :=
  populationSum (fun graph : SomewhereStrongGraph V => massWeight capacity graph.val.val)

end

section
universe u
variable {V : Type u} [Finite V]
def retainedMass (weight : V → Nat) (allowed : V → Prop) : Nat :=
  populationSum (fun v : {v : V // allowed v} => weight v.val)

end

section
universe u
variable {V : Type u} [Finite V]
instance finitePartitionBlock [Finite V] (partition : Setoid V) (block : Quotient partition) :
    Finite (PartitionBlock partition block) := by sorry

end

section
universe u
variable {V : Type u} [Finite V]
def partitionCapacity (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop)
    (block : Quotient partition) : Nat :=
  2^retainedMass (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val)-1

end

section
universe u
variable {V : Type u} [Finite V]
def unsignedBlock (weight : V → Nat) (allowed : V → Prop) : Nat :=
  if Nat.card V=1 then Nat.card {v : V // allowed v} else
    populationSum (fun v : {v : V // allowed v} => 2^weight v.val-1) ^ (Nat.card V-2) *
      populationSum (fun v : {v : V // allowed v} =>
        (2^weight v.val-1)*2^(retainedMass weight allowed-weight v.val))

end

section
universe u
variable {V : Type u} [Finite V]
def partitionFactor (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) : Nat :=
  populationProduct (fun block : Quotient partition =>
    unsignedBlock (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val)) *
      headerMass (partitionCapacity partition weight allowed)

end

section
universe u
variable {V : Type u} [Finite V]
def partitionSign (partition : Setoid V) : Int :=
  if Nat.card (Quotient partition)=Nat.card V then 0 else
    (-1 : Int)^(Nat.card V-Nat.card (Quotient partition)+1)

end

section
universe u
variable {V : Type u} [Finite V]
structure MassSpecification : Prop where
  recurrence : ∀ (V : Type) [Finite V] (_base : V) (weight : V → Nat), 2 ≤ Nat.card V →
    (headerMass (fun v => 2^weight v-1) : Int) =
      (-1 : Int)^(Nat.card V+1) *
        ((Nat.card V-1).factorial * populationProduct (fun v => 2^weight v-1) : Nat) +
      populationSum (fun partition : Setoid V => partitionSign partition *
        populationSum (fun allowed : V → Prop => (-1 : Int)^(Nat.card V-Nat.card {v : V // allowed v}) *
          (partitionFactor partition weight allowed : Int)))
  decreases : ∀ (V : Type) [Finite V] (partition : Setoid V), partitionSign partition≠0 →
    Nat.card (Quotient partition)<Nat.card V
  singleton : ∀ (V : Type) [Finite V], Nat.card V=1 → ∀ capacity : V → Nat, headerMass capacity=1
  unit : ∀ n, headerMass (fun _ : Fin n => 1)=somewhere n

end

section
universe u
variable {V : Type u} [Finite V]
theorem mass_package : MassSpecification := by sorry

end

section
universe u
variable {V : Type u} [Finite V]
instance finiteTwoRootGraphs (a b : V) : Finite (TwoHeaderStrongGraph V a b) := by sorry

end

section
universe u
variable {V : Type u} [Finite V]
def twoRootMass (capacity : V → Nat) (a b : V) : Nat :=
  populationSum (fun graph : TwoHeaderStrongGraph V a b => massWeight capacity graph.val)

end

section
universe u
variable {V : Type u} [Finite V]
def fixedRootFactor (weight : V → Nat) (allowed : V → Prop) (root : V) : Nat :=
  if Nat.card V=1 then 1 else (2^weight root-1) *
    populationSum (fun v : {v : V // allowed v} => 2^weight v.val-1) ^ (Nat.card V-2) *
      2^(retainedMass weight allowed-weight root)

end

section
universe u
variable {V : Type u} [Finite V]
def protectedBlockFactor (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop)
    (a b : V) (block : Quotient partition) : Nat :=
  populationSum (fun root : ProtectedLocalRoot partition a b block (fun v => allowed v.val) =>
    fixedRootFactor (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val) root.val)

end

section
universe u
variable {V : Type u} [Finite V]
def protectedFactor (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) (a b : V) : Nat :=
  populationProduct (protectedBlockFactor partition weight allowed a b) *
    twoRootMass (partitionCapacity partition weight allowed) (Quotient.mk partition a) (Quotient.mk partition b)

end

section
universe u
variable {V : Type u} [Finite V]
instance finiteTerminalGraphs (a b : V) : Finite {E : V → V → Prop // TwoRootTerminal E a b} := by sorry

end

section
universe u
variable {V : Type u} [Finite V]
def terminalMass (capacity : V → Nat) (a b : V) : Nat :=
  populationSum (fun graph : {E : V → V → Prop // TwoRootTerminal E a b} => massWeight capacity graph.val)

end

section
universe u
variable {V : Type u} [Finite V]
structure ProtectedSpecification : Prop where
  recurrence : ∀ (V : Type) [Finite V] (weight : V → Nat) (a b : V), a≠b →
    (twoRootMass (fun v => 2^weight v-1) a b : Int) =
      (terminalMass (fun v => 2^weight v-1) a b : Int) +
      populationSum (fun partition : Setoid V => partitionSign partition *
        populationSum (fun allowed : V → Prop => (-1 : Int)^(Nat.card V-Nat.card {v : V // allowed v}) *
          (protectedFactor partition weight allowed a b : Int)))

end

section
universe u
variable {V : Type u} [Finite V]
theorem protected_package : ProtectedSpecification := by sorry

end

section

structure GeometrySpecification : Prop where
  normalForm : ∀ n (E : Fin n → Fin n → Prop), Loopless E → Strong E →
    ∃ N, Reach (PartitionStep E) (discretePartition (Fin n)) N ∧ PartitionNormal E N ∧
      (∀ T, Reach (PartitionStep E) (discretePartition (Fin n)) T → PartitionNormal E T → T=N) ∧
      (PartitionOneCell N ↔ HasUnpointedHeader E)
  hierarchy : ∀ n (E : Fin n → Fin n → Prop) h, Flow E h →
    (T1T2Collapse E h ↔ EntryHierarchy E (fun _ => True) h)
  regions : ∀ n (E : Fin n → Fin n → Prop) h, Flow E h → T1T2Collapse E h →
    ∃ header, RegionAssembly E h (componentOf E) header
  assembly : ∀ n (E : Fin n → Fin n → Prop) h (I : Type) (label : Fin n → I) header,
    RegionAssembly E h label header → T1T2Collapse E h ∧ ∀ a b, SameSCC E a b ↔ label a=label b
  canonical : ∀ n (E : Fin n → Fin n → Prop) h (I J : Type) (label : Fin n → I) header
    (other : Fin n → J) otherHeader, RegionAssembly E h label header → RegionAssembly E h other otherHeader →
      (∀ a b, label a=label b ↔ other a=other b) ∧ ∀ v, header (label v)=otherHeader (other v)
  deletion : ∀ n (E F : Fin n → Fin n → Prop) h, (∀ u v, F u v → E u v) →
    Flow F h → T1T2Collapse E h → T1T2Collapse F h
  insertion : ∀ n (E : Fin n → Fin n → Prop) h a b, Flow E h → T1T2Collapse E h →
    Dominates E h b a → T1T2Collapse (insertEdge E a b) h
  returns : ∀ n (E : Fin n → Fin n → Prop) h, Strong E → T1T2Collapse E h →
    ((∀ root, T1T2Collapse E root) ↔ (∀ root, T1T2Collapse (rootSkeleton E h) root) ∧ RootReturnCertificates E h)
  sese : ∀ n (E : Fin n → Fin n → Prop) (S : Fin n → Prop) root e outside, Strong E →
    (∀ r, T1T2Collapse E r) → EntryHierarchy E (fun _ => True) root →
    HierarchyDescent E (fun _ => True) root S e → ¬S outside →
    ∃ a, ExitSource E S a ∧ ∀ w, ExitSource E S w → w=a
  peel : ∀ n (E : Fin n → Fin n → Prop) (S : Fin n → Prop) (b x : {q // S q}) h,
    (∀ a d, ¬S a → S d → E a d → d=b.val) → Strong E →
    (∀ a d, S a → S d → Reach (inside E S) a d) → ¬S h →
    (∀ u v, S u → ¬S v → E u v → ∀ xs, Path E v xs b.val → h ∈ xs++[b.val]) →
    (T1T2Collapse E x.val ↔ T1T2Collapse (blockRelation E S) none ∧ T1T2Collapse (returnRelation E S b) (some x))
  quotient : ∀ n (E : Fin n → Fin n → Prop) h (Q : Type) (f : Fin n → Q),
    (∀ q, ∃ v, f v=q) → StrongFibers E f → Flow E h → T1T2Collapse E h →
    T1T2Collapse (quotientRelation E f) (f h)
  unquotient : ∀ n (E : Fin n → Fin n → Prop) (S : Fin n → Prop) h b,
    (∀ a d, ¬S a → S d → E a d → d=b) → ¬S h → Flow E h → HUreducible (inside E S) b →
    T1T2Collapse (blockRelation E S) (blockVertex S h) → T1T2Collapse E h
  flat : ∀ n (E : Fin n → Fin n → Prop) h, Strong E → Acyclic (deleteVertex E h) →
    ((∀ root, T1T2Collapse E root) ↔ UniqueConeEscapeTargets E h)
  returnDeletion : ∀ n (E : Fin n → Fin n → Prop) r, (∀ root, T1T2Collapse E root) →
    Strong (inducedRelation E (fun v => v≠r)) → ∀ root, T1T2Collapse (inducedRelation E (fun v => v≠r)) root
  uniqueReturn : ∀ n (E : Fin n → Fin n → Prop) x u v, Strong E →
    (∀ a b, a≠x → b≠x → Reach (inside E (fun w => w≠x)) a b) →
    u≠x → v≠x → u≠v → E u x → E v x → ¬T1T2Collapse E u ∨ ¬T1T2Collapse E v
  someElection : ∀ n (E : Fin n → Fin n → Prop), SomeElectionReducible E ↔
    NonSourceElectionRegions E ∧ ∀ C : SourceComponent E, ∃ h, T1T2Collapse (componentRelation E C.val) h
  everyElection : ∀ n (E : Fin n → Fin n → Prop), EveryElectionReducible E ↔
    NonSourceElectionRegions E ∧ ∀ C : SourceComponent E, ∀ h, T1T2Collapse (componentRelation E C.val) h

theorem geometry_package : GeometrySpecification := by sorry

def oneMinus (rooted : RationalSeries) : RationalSeries := fun n => sOne n-sShift rooted n

def eulerTrace (content : RationalSeries) : RationalSeries := fun n =>
  ((List.finRange n).map (fun i => if n%(i.val+1)=0 then mkRat 1 (i.val+1)*content (n/(i.val+1)) else 0)).sum

def sQuotient (den num : RationalSeries) : RationalSeries
  | 0 => num 0
  | n+1 => num (n+1)-((List.finRange (n+1)).map (fun i => den (i.val+1)*sQuotient den num (n-i.val))).sum
termination_by n => n
decreasing_by omega

def rootedUEEOperator (rooted : RationalSeries) : RationalSeries :=
  sExp (eulerTrace (sProduct (sShift rooted) (sQuotient (oneMinus rooted) sOne)))

def ueeRooted (n : Nat) : Rat := Nat.card (Quotient (rootedFamilySetoid (Sum.inl () : Sum Unit (Fin n))
  (fun E => Loopless E ∧ ElectionOriginalUniqueEntryEdge E)))

def phi (n : Nat) : Nat := ((List.range n).map (fun i => if Nat.gcd (i+1) n=1 then 1 else 0)).sum

def sLog (content : RationalSeries) : RationalSeries
  | 0 => 0
  | n+1 => content (n+1)-mkRat 1 (n+1)*((List.finRange n).map (fun i =>
      (i.val+1 : Nat)*sLog content (i.val+1)*content (n-i.val))).sum
termination_by n => n
decreasing_by omega

def adams (period : Nat) (content : RationalSeries) : RationalSeries :=
  fun degree => if period∣degree then content (degree/period) else 0

def unrootedUEEOperator (rooted : RationalSeries) : RationalSeries :=
  let child := sShift rooted
  fun degree => ((List.finRange degree).map (fun i => (phi (i.val+1) : Rat)*mkRat 1 (i.val+1)*
    sLog (sQuotient (fun mass => sOne mass-adams (i.val+1) child mass) sOne) degree)).sum-
      sProduct child (sProduct child (sQuotient (fun mass => sOne mass-child mass) sOne)) degree

def ueeSetoid (V : Type) : Setoid {E : V → V → Prop // Loopless E ∧ ElectionOriginalUniqueEntryEdge E} where
  r := fun first second => Nonempty (GraphIso first.val second.val)
  iseqv := ⟨fun graph => ⟨GraphIso.refl graph.val⟩,
    fun ⟨iso⟩ => ⟨iso.symm⟩,fun ⟨first⟩ ⟨second⟩ => ⟨first.trans second⟩⟩

def ueeUnrooted (n : Nat) : Rat :=
  Nat.card {graph : Quotient (ueeSetoid (Fin n)) // Nonempty (Fin n)}

theorem uee_package : ueeRooted=rootedUEEOperator ueeRooted ∧
    ueeUnrooted=unrootedUEEOperator ueeRooted ∧
    ∀ a b : RationalSeries, a=rootedUEEOperator a → b=unrootedUEEOperator a → a=ueeRooted ∧ b=ueeUnrooted := by sorry

end

section
universe u
variable {V : Type u} [Finite V]
def fanEndpoint (root : V) (fallback : Nat) (observe : V → Nat) : Nat :=
  if Nat.card {v : V // v≠root}=0 then fallback else
    (Nat.card {v : V // v≠root}-1).factorial *
      populationSum (fun v : {v : V // v≠root} => observe v.val)

end

section
universe u
variable {V : Type u} [Finite V]
def flatFanMass (capacity : V → Nat) (a b : V) (different : b≠a)
    (observe : V → Nat) : Nat :=
  capacity a^(Nat.card V-1) *
    populationProduct (fun v : {v : V // v≠a} => capacity v.val) *
    fanEndpoint (⟨b,different⟩ : {v : V // v≠a}) (observe b) (fun v => observe v.val)

end

section
universe u
variable {V : Type u} [Finite V]
instance finiteFanBlocks (a b : V) : Finite (AnchoredBlock V a b) := by sorry

end

section
universe u
variable {V : Type u} [Finite V]
def predecessorMass (capacity : V → Nat) (a b p : V) : Nat :=
  populationSum (fun graph : TwoRootTerminalGraph V a b =>
    if graph.val p a then massWeight capacity graph.val else 0)

end

section
universe u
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
universe u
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

section
variable {V : Type} [Finite V]
theorem fan_package : FanSpecification := by sorry

end

section

theorem gamma_label_iso_finite (V : Type) [Finite V] : Finite (LabelIso V V) := by sorry

end

attribute [local instance] gamma_label_iso_finite

section

abbrev GammaFixedGraph {V : Type} (action : LabelIso V V) :=
  {graph : SomewhereStrongGraph V // PermutationInvariant action graph.val.val}


def electionStrongPhysical {V : Type} (mode : ElectionMode) (action : LabelIso V V) : Nat :=
  ElectionMode.casesOn (motive := fun _ => Nat) mode
    (Nat.card (GammaFixedGraph action))
    (Nat.card {graph : RootSubsetGraph V (fun _ => True) // PermutationInvariant action graph.val})


def electionValidPrimitive (mode : ElectionMode) (word : List Nat) : Int :=
  if positive : ∀ d ∈ word, 0 < d then
    (electionStrongPhysical mode
      (numericCycleProfilePermutation (standaloneUnlabeledWordProfile word positive)) : Int)
  else 0


def electionOrdinaryPrimitive (period : Nat) (word : List Nat) : Int :=
  if positive : ∀ d ∈ word, 0 < d then
    ((period^(word.length-1) * Nat.card (PointedEquivariantRegion
      (numericCycleProfilePermutation (standaloneUnlabeledWordProfile word positive)))) : Nat)
  else 0


abbrev KeyObservation := List Nat → Int

abbrev ElectionStock := List Nat → KeyObservation → Int


def electionSourceStep (ordinary : Nat → List Nat → Int) (valid : List Nat → Int)
    (children : ElectionStock) (word : List Nat) (observe : KeyObservation) : Int :=
  if word = [] then -observe [] else
    let largest := word.getLast?.getD 0
    let previous := standaloneUnlabeledMsSub word [largest];
    -((List.range' 1 largest).map (fun period => if largest % period = 0 then
      ((standaloneUnlabeledMsSubs (standaloneUnlabeledDivisibleWord period previous)).map (fun selected =>
        let gamma := standaloneUnlabeledGamma period largest selected
        let unmarked := ordinary period gamma
        let marked := (period^(gamma.length-1) : Nat)*valid gamma-unmarked
        (standaloneUnlabeledMsChoice previous selected : Int) *
          (unmarked * children (standaloneUnlabeledMsSub previous selected)
            (fun child => observe (sortedMassList (child++[period]))) +
          marked * children (standaloneUnlabeledMsSub previous selected) observe))).sum else 0)).sum


def electionSourceFunctional (ordinary : Nat → List Nat → Int) (valid : List Nat → Int)
    (word : List Nat) (observe : KeyObservation) : Int :=
  electionSourceStep ordinary valid
    (fun child observation => if smaller : child.sum < word.sum then
      electionSourceFunctional ordinary valid child observation else 0) word observe
termination_by word.sum


def electionAssemblyStep (blocks children : ElectionStock) (word : List Nat)
    (observe : KeyObservation) : Int :=
  if word = [] then observe [] else
    ((standaloneUnlabeledMsSubs word).map (fun selected => if selected = [] then 0 else
      (standaloneUnlabeledMsChoice word selected : Int) *
        blocks selected (fun left => children (standaloneUnlabeledMsSub word selected) (fun right =>
          (2^unrestrictedCycleCross selected right : Nat) * observe (sortedMassList (left++right)))))).sum


def electionAssemblyFunctional (ordinary : Nat → List Nat → Int) (valid : List Nat → Int)
    (word : List Nat) (observe : KeyObservation) : Int :=
  electionAssemblyStep (electionSourceFunctional ordinary valid)
    (fun child observation => if smaller : child.sum < word.sum then
      electionAssemblyFunctional ordinary valid child observation else 0) word observe
termination_by word.sum


def electionFixedFunctional (ordinary : Nat → List Nat → Int) (valid : List Nat → Int)
    (word : List Nat) : Int := electionAssemblyFunctional ordinary valid word (fun _ => 1)

def electionPhysicalFixed (mode : ElectionMode) (word : List Nat) : Int :=
  electionFixedFunctional electionOrdinaryPrimitive (electionValidPrimitive mode) word


theorem cycle_partition_finite (n : Nat) : Finite (CyclePartition n) := by sorry

end

attribute [local instance] cycle_partition_finite

section

def electionFunctionalNumerator (mode : ElectionMode) (loops : Bool) (n : Nat) : Int :=
  populationSum (fun partition : CyclePartition n =>
    let profile := cyclePartitionNumericProfile n partition
    ((arithmeticCycleClassWeight profile *
      2^(if loops then (unrestrictedCycleProfileWord profile).length else 0) : Nat) : Int) *
      electionPhysicalFixed mode (unrestrictedCycleProfileWord profile))


def electionPhysicalOrbitNumber (mode : ElectionMode) (loops : Bool) (n : Nat) : Nat :=
  if loops then Nat.card (ElectionModeOriginalUnlabeledLoopedGraphs mode (Fin n))
  else Nat.card (ElectionModeOriginalUnlabeledGraphs mode (Fin n))


def gammaPeriod {V : Type} (action : LabelIso V V) (orbit : PermutationOrbit action) : Nat :=
  Nat.card {v : V // permutationOrbitOf action v = orbit}


def orbitMultiplicity {V : Type} (action : LabelIso V V) (d : Nat) : Nat :=
  Nat.card {orbit : PermutationOrbit action // gammaPeriod action orbit = d}

theorem orbit_multiplicity_zero {V : Type} [Finite V] (action : LabelIso V V) :
    orbitMultiplicity action 0 = 0 := by sorry

theorem orbit_multiplicity_outside {V : Type} [Finite V] (action : LabelIso V V)
    (d : Nat) (above : Nat.card V < d) : orbitMultiplicity action d = 0 := by sorry

def orbitProfile {V : Type} [Finite V] (action : LabelIso V V) : NumericCycleProfile where
  bound := Nat.card V
  multiplicity := orbitMultiplicity action
  zero := orbit_multiplicity_zero action
  outside := orbit_multiplicity_outside action

structure CompactElectionSpecification : Prop where
  fixed : ∀ (V : Type) [Finite V] (action : LabelIso V V) (mode : ElectionMode),
    electionPhysicalFixed mode (unrestrictedCycleProfileWord (orbitProfile action)) =
      (Nat.card (FixedElectionGraph mode action) : Int)
  burnside : ∀ n mode, populationSum (fun action : LabelIso (Fin n) (Fin n) =>
    electionPhysicalFixed mode (unrestrictedCycleProfileWord (orbitProfile action))) =
      ((Nat.card (ElectionModeOriginalUnlabeledGraphs mode (Fin n)) * n.factorial : Nat) : Int)
  classes : ∀ n mode loops, electionFunctionalNumerator mode loops n =
    ((electionPhysicalOrbitNumber mode loops n * n.factorial : Nat) : Int)

theorem compact_election_package : CompactElectionSpecification := by sorry

def cRootedPopulation {V : Type} (action : LabelIso V V) : Nat :=
  Nat.card {graph : RootSubsetGraph (Option V) (fun _ => True) //
    PermutationInvariant (protectedOptionLabels action) graph.val}


abbrev CycleFunctional := (List Nat → Rat) → Rat

structure CycleFunctionalOperands where
  tree : CycleFunctional
  forest : CycleFunctional
  cone : CycleFunctional
  child : CycleFunctional
  marked : CycleFunctional
  product : CycleFunctional
  phi : CycleFunctional
  block : CycleFunctional
  rooted : CycleFunctional

def cMul (bound : Nat) (left right : CycleFunctional) : CycleFunctional :=
  fun observe => left (fun p => right (fun q =>
    if p.sum + q.sum ≤ bound then observe (sortedMassList (p ++ q)) else 0))

def cOne : CycleFunctional := fun observe => observe []

def cAdams (bound period : Nat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => stock (fun word => if word.sum * period ≤ bound
    then observe (word.map (fun d => d*period)) else 0)

def cPrefix (bound : Nat) (stock : CycleFunctional) (word : List Nat) : CycleFunctional :=
  word.foldl (fun accumulator period => cMul bound accumulator (cAdams bound period stock)) cOne

def cCompose (bound : Nat) (outer inner : CycleFunctional) : CycleFunctional :=
  fun observe => outer (fun word => cPrefix bound inner word observe)

def cScale (bound : Nat) (scalar : Rat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => scalar * stock (fun word => if word.sum ≤ bound then observe word else 0)

def cAdd (bound : Nat) (stocks : List CycleFunctional) : CycleFunctional :=
  fun observe => (stocks.map (fun stock => stock (fun word =>
    if word.sum ≤ bound then observe word else 0))).sum

def cX : CycleFunctional := fun observe => observe [1]

def cPower (bound : Nat) (stock : CycleFunctional) (k : Nat) : CycleFunctional :=
  Nat.rec cOne (fun _ previous => cMul bound previous stock) k

def cExp (bound : Nat) (stock : CycleFunctional) : CycleFunctional :=
  fun observe => ((List.range (bound+1)).map (fun k =>
    mkRat 1 k.factorial * cPower bound stock k observe)).sum

def cZero : CycleFunctional := fun _ => 0

def cSetExponent (bound : Nat) (stock : CycleFunctional) (k : Nat) : CycleFunctional :=
  Nat.rec cZero (fun index previous => cAdd bound [previous,
    cScale bound (mkRat 1 (index+1)) (cAdams bound (index+1) stock)]) k

def cSet (bound : Nat) (stock : CycleFunctional) : CycleFunctional :=
  cExp bound (cSetExponent bound stock bound)

def CycleFunctionalEquations (bound : Nat) (o : CycleFunctionalOperands) : Prop :=
  o.forest = cSet bound o.tree ∧
  o.cone = cMul bound cX (cAdd bound [cScale bound 2 o.forest, cScale bound (-1) cOne]) ∧
  o.child = cAdd bound [cScale bound 2 o.forest, cScale bound (-1) cOne, cScale bound (-1) o.tree] ∧
  o.tree = cMul bound o.cone o.child ∧
  o.marked = cAdd bound [o.cone,
    cScale bound 2 (cMul bound (cMul bound (cMul bound cX o.marked) o.child) o.forest)] ∧
  o.phi = cAdd bound [o.forest, cMul bound (cMul bound o.marked o.child) o.forest] ∧
  o.block = cMul bound cX (cCompose bound o.phi o.block) ∧
  o.rooted = cCompose bound o.forest o.block


def cTreeStep (bound : Nat) (tree : CycleFunctional) : CycleFunctional :=
  let forest := cSet bound tree
  let cone := cMul bound cX (cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne])
  let child := cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne, cScale bound (-1) tree]
  cMul bound cone child

def cIterate (step : CycleFunctional → CycleFunctional) (n : Nat) : CycleFunctional :=
  Nat.rec cZero (fun _ previous => step previous) n

def cOperands (bound : Nat) : CycleFunctionalOperands :=
  let tree := cIterate (cTreeStep bound) (bound+1)
  let forest := cSet bound tree
  let cone := cMul bound cX (cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne])
  let child := cAdd bound [cScale bound 2 forest, cScale bound (-1) cOne, cScale bound (-1) tree]
  let marked := cIterate (fun m => cAdd bound [cone,
    cScale bound 2 (cMul bound (cMul bound (cMul bound cX m) child) forest)]) (bound+1)
  let product := cMul bound (cMul bound marked child) forest
  let phi := cAdd bound [forest, product]
  let block := cIterate (fun c => cMul bound cX (cCompose bound phi c)) (bound+1)
  ⟨tree, forest, cone, child, marked, product, phi, block, cCompose bound forest block⟩

def cRootedCoefficient (bound : Nat) (profile : NumericCycleProfile) : Rat :=
  (cOperands bound).rooted (fun word => if word = unrestrictedCycleProfileWord profile then 1 else 0)


structure CompactCycleSpecification : Prop where
  equations : ∀ bound, CycleFunctionalEquations bound (cOperands bound)
  normalization : ∀ (V : Type) [Finite V] (action : LabelIso V V) (profile : NumericCycleProfile),
    (orbitProfile action).multiplicity = profile.multiplicity → ∀ bound,
    cRootedCoefficient bound profile = if numericCycleProfileWeight profile ≤ bound
      then mkRat (cRootedPopulation action : Int) (numericCycleCentralizerFactor profile) else 0
  compatible : ∀ first last profile, numericCycleProfileWeight profile ≤ first →
    numericCycleProfileWeight profile ≤ last →
    cRootedCoefficient first profile = cRootedCoefficient last profile

theorem compact_cycle_package : CompactCycleSpecification := by sorry

abbrev GammaNode := Nat × List Nat


abbrev GammaChoice (V : Type) := (root : V) × ({v : V // v ≠ root} → Prop)

def gammaExcluded {V : Type} (choice : GammaChoice V) (v : V) : Prop :=
  ∃ w : {v : V // v ≠ choice.fst}, w.val = v ∧ ¬ choice.snd w


def gammaParentWeight (parent : GammaNode) (childPeriod : Nat) : Nat :=
  if childPeriod % parent.fst = 0 then
    parent.fst * (2 ^ (parent.snd.map (fun d => Nat.gcd d (childPeriod / parent.fst))).sum - 1)
  else 0


def gammaTreeWeight {V : Type} [Finite V] (nodes : V → GammaNode)
    (root : V) (parent : V → V) : Nat :=
  populationProduct (fun child : {v : V // v ≠ root} =>
    gammaParentWeight (nodes (parent child.val)) (nodes child.val).fst)


abbrev GammaTree (V : Type) (root : V) (allowed : V → Prop) :=
  {parent : V → V // parent root = root ∧
    Acyclic (fun a b => b ≠ root ∧ a = parent b) ∧
    Flow (fun a b => b ≠ root ∧ a = parent b) root ∧
    ∀ child, child ≠ root → allowed (parent child)}


def gammaTreeSum {V : Type} [Finite V] (nodes : V → GammaNode)
    (root : V) (allowed : V → Prop) : Nat :=
  populationSum (fun tree : GammaTree V root allowed => gammaTreeWeight nodes root tree.val)


def gammaBlockCoefficient {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (choice : GammaChoice V) : Int :=
  (-1 : Int) ^ Nat.card {v : {v : V // v ≠ choice.fst} // ¬ choice.snd v} *
    (gammaTreeSum nodes choice.fst (fun v => ¬ gammaExcluded choice v) : Int) *
      (2 ^ ((electionT2PhysicalChoiceRetainedWord vertices nodes choice).map
        (fun node => node.snd.length)).sum : Nat)


instance gammaOrbitFinite {V : Type} [Finite V] (action : LabelIso V V) :
    Finite (PermutationOrbit action) := by sorry

def gammaPhysicalCycle {V : Type} [Finite V] (action : LabelIso V V) (base : V)
    (gamma : PermutationOrbit action → List Nat) : Int :=
  if 2 ≤ Nat.card V ∧ (∀ orbit, gammaPeriod action orbit =
      gammaPeriod action (permutationOrbitOf action base)) then
    (electionAVBlockPhi (gammaPeriod action (permutationOrbitOf action base)) *
      (Nat.card (PermutationOrbit action) - 1).factorial *
      (gammaPeriod action (permutationOrbitOf action base)) ^
        (Nat.card (PermutationOrbit action) - 1) *
      populationProduct (fun orbit : PermutationOrbit action => 2 ^ (gamma orbit).length - 1) : Nat)
  else 0


def gammaCrossingFactor {V : Type} (action : LabelIso V V)
    (gamma : PermutationOrbit action → List Nat) (graph : GammaFixedGraph action)
    (orbit : PermutationOrbit (action.product action)) : Nat :=
  let pair := permutationOrbitRepresentative (action.product action) orbit
  let first := permutationOrbitOf action pair.fst
  if pair.fst = pair.snd then 1 else if graph.val.val.val pair.fst pair.snd then
    2 ^ ((gamma first).map (fun d => Nat.gcd d
      (gammaPeriod (action.product action) orbit / gammaPeriod action first))).sum - 1
  else 1


def gammaPhysicalCensus {V : Type} [Finite V] (action : LabelIso V V)
    (gamma : PermutationOrbit action → List Nat) : Int :=
  populationSum (fun graph : GammaFixedGraph action =>
    ((populationProduct (fun orbit : PermutationOrbit (action.product action) =>
      gammaCrossingFactor action gamma graph orbit) : Nat) : Int))


def gammaNumericCensus (word : List GammaNode) : Int :=
  if positive : ∀ i : Fin word.length, 0 < (word[i.val]).fst then
    gammaPhysicalCensus
      (cyclicAtlasPermutation (fun i : Fin word.length => (word[i.val]).fst) positive)
      (fun orbit => (word[((cyclicAtlasOrbitIndexLabels
        (fun i : Fin word.length => (word[i.val]).fst) positive).forward orbit).val]).snd)
  else 0


def gammaPartitionWord {I : Type} (cycles : FiniteListing I) (nodes : I → GammaNode)
    (partition : Setoid I)
    (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)) :
    List GammaNode :=
  (quotientListing cycles partition).elements.map (fun block =>
    electionT2PhysicalChoiceReturnedKey (partitionBlockListing cycles partition block)
      (fun v => nodes v.val) (choices block))


def gammaMinor {n : Nat} (nodes : Fin (n+1) → GammaNode)
    (parents : List (Fin (n+1))) (row column : Fin n) : Int :=
  (parents.map (fun parent =>
    if parent.val = row.val+1 then 0 else
      (if column = row then (gammaParentWeight (nodes parent) (nodes row.succ).fst : Int) else 0) -
      (if column.val+1 = parent.val then (gammaParentWeight (nodes parent) (nodes row.succ).fst : Int) else 0))).sum


def gammaDeterminant {V : Type} [Finite V] (vertices : FiniteListing V)
    (matrix : V → V → Int) : Int :=
  populationSum (fun permutation : LabelIso V V =>
    electionT2PermutationWordSign vertices.elements (vertices.elements.map permutation.forward) *
      populationProduct (fun row : V => matrix row (permutation.forward row)))

structure GammaDeterminantSpecification : Prop where
  trees : ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    gammaDeterminant (finListing n) (gammaMinor nodes parents) =
      (gammaTreeSum nodes (0 : Fin (n+1)) (fun v => v ∈ parents) : Int)
  nonnegative : ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    0 ≤ gammaDeterminant (finListing n) (gammaMinor nodes parents)
  forbidden : ∀ (n : Nat) (nodes : Fin (n+1) → GammaNode) (parents : List (Fin (n+1))),
    parents.Nodup → (∀ v, 0 < (nodes v).fst) →
    (∀ v d, d ∈ (nodes v).snd → 0 < d) →
    (∃ v, ¬ (nodes 0).fst ∣ (nodes v).fst) →
    gammaDeterminant (finListing n) (gammaMinor nodes parents) = 0

theorem gamma_determinant_package : GammaDeterminantSpecification := by sorry

theorem gamma_block_determinant {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (choice : GammaChoice V)
    (periods : ∀ v, 0 < (nodes v).fst) (payloads : ∀ v d, d ∈ (nodes v).snd → 0 < d) :
    let retained := (electionT2ActualRetainedNonrootWord vertices choice.fst (gammaExcluded choice)).map nodes
    let absent := (electionT2ActualExcludedWord vertices (gammaExcluded choice)).map nodes
    gammaDeterminant (finListing (retained.length+absent.length))
      (gammaMinor (electionT2EqSourceTreeTupleNodes (nodes choice.fst) retained absent)
        ((List.finRange (retained.length+absent.length+1)).take (retained.length+1))) =
      (gammaTreeSum nodes choice.fst (fun v => ¬ gammaExcluded choice v) : Int) := by sorry

theorem gamma_partition_word_length {I : Type} [Finite I]
    (cycles : FiniteListing I) (nodes : I → GammaNode) (partition : Setoid I)
    (choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block)) :
    (gammaPartitionWord cycles nodes partition choices).length = Nat.card (Quotient partition) := by sorry

theorem gamma_unit_census {V : Type} [Finite V] (action : LabelIso V V) :
    gammaPhysicalCensus action (fun _ => [1]) = (Nat.card (GammaFixedGraph action) : Int) := by sorry

theorem gamma_empty_census (action : LabelIso (Fin 0) (Fin 0))
    (gamma : PermutationOrbit action → List Nat) : gammaPhysicalCensus action gamma = 0 := by sorry

theorem gamma_singleton_census {V : Type} [Finite V] [Subsingleton V] (base : V)
    (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat) :
    gammaPhysicalCensus action gamma = 1 := by sorry

theorem election_some_primitive_gamma (word : List Nat) (positive : ∀ d ∈ word, 0 < d) :
    electionValidPrimitive .some word = gammaNumericCensus (electionT2EqInitial word) := by sorry

inductive CycleAddress where
  | block (vertices output : NumericCycleProfile)
  | acyclic (vertices output : NumericCycleProfile)
  | marked (unmarked marked output : NumericCycleProfile)
  | reachable (pools vertices output : NumericCycleProfile)
  | markedReachable (unmarked marked output : NumericCycleProfile)
  | header (vertices : NumericCycleProfile)


def inventoryAnchoredBlock (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (p : NumericCycleProfile) (anchor : NumericCycleProfileIndex p) (output : NumericCycleProfile) : Nat :=
  (populationSum (fun v : NumericCycleSelectionVector (numericAnchorIndexRemainder p anchor) =>
    numericCycleSelectionBinomial (numericAnchorIndexRemainder p anchor) v *
      (profileAnchorContentCell headers blocks
        (numericAnchoredSelectedProfile p anchor.fst.val (numeric_anchor_index_cycle_present p anchor) v)
        (numericAnchoredRemainderProfile p anchor.fst.val (numeric_anchor_index_cycle_present p anchor) v)
        output : Int))).toNat


def inventoryBlock (headers : NumericCycleProfile → Nat)
    (blocks : NumericCycleProfile → NumericCycleProfile → Nat)
    (p output : NumericCycleProfile) : Nat :=
  match numericFirstCycleAnchor p with
  | none => emptyInventoryCoefficientCell output
  | some anchor => inventoryAnchoredBlock headers blocks p anchor output


def inventoryEdgePower (leftBound rightBound : Nat) (left right : NumericCycleProfile) : Int :=
  (2 ^ OrbitInventoryEdgeKernel leftBound rightBound left.multiplicity right.multiplicity : Nat)


def inventoryMatch (output left right : NumericCycleProfile) (coefficient : Int) : Int :=
  if numericCycleInventoryEqual (numericCycleProfileSum left right) output = true
  then coefficient else 0


def properInventoryMatch (size : Nat) (output left right : NumericCycleProfile)
    (coefficient : Int) : Int :=
  if size = 0 then 0 else inventoryMatch output left right coefficient


def cycleSplit (p : NumericCycleProfile)
    (term : NumericCycleProfile → NumericCycleProfile → Int) : Int :=
  populationSum (fun v : NumericCycleSelectionVector p =>
    numericCycleSelectionBinomial p v *
      term (numericCycleSelectedProfile p v) (numericCycleRemainderProfile p v))


def partitionInventorySum (bound : Nat) (weight : NumericCycleProfile → Int) : Int :=
  ((List.range (bound+1)).map (fun size => populationSum
    (fun parts : CyclePartition size => weight (cyclePartitionNumericProfile size parts)))).sum

def inventoryConvolution (leftSize rightSize : Nat)
    (left right : NumericCycleProfile → Int)
    (kernel : NumericCycleProfile → NumericCycleProfile → Int) : Int :=
  partitionInventorySum leftSize (fun l =>
    partitionInventorySum rightSize (fun r => left l * right r * kernel l r))


def inventoryReachable (acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools p output : NumericCycleProfile) : Nat :=
  ((acyclic p output : Int) * poolInventoryKernelCell pools p output -
    cycleSplit p (fun selected rest =>
      if numericCycleProfileWeight rest = 0 then 0 else
        inventoryConvolution (numericCycleProfileWeight selected) (numericCycleProfileWeight rest)
          (fun l => reachable pools selected l) (fun r => acyclic rest r)
          (fun l r => properInventoryMatch (numericCycleProfileWeight rest) output l r
            (inventoryEdgePower (numericCycleProfileWeight rest)
              (numericCycleProfileWeight selected) rest l)))).toNat


def inventoryMarked (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (unmarked marked output : NumericCycleProfile) : Int :=
  inventoryConvolution (numericCycleProfileWeight marked) (numericCycleProfileWeight unmarked)
    (fun l => blocks marked l) (fun r => acyclic unmarked r)
    (fun l r => inventoryMatch output l r
      (AlternatingSign (NatPrefixSum (numericCycleProfileWeight marked + 1) l.multiplicity) *
        inventoryEdgePower (numericCycleProfileWeight unmarked)
          (numericCycleProfileWeight marked) unmarked l))


def inventoryMarkedReachable
    (acyclic reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (unmarked marked output : NumericCycleProfile) : Int :=
  acyclic unmarked marked output *
    poolInventoryKernelCell unitPoolNumericProfile (numericCycleProfileSum unmarked marked) output -
    cycleSplit unmarked (fun leftU rightU => cycleSplit marked (fun leftM rightM =>
      if numericCycleProfileWeight rightU + numericCycleProfileWeight rightM = 0 then 0 else
        inventoryConvolution (numericCycleProfileWeight leftU + numericCycleProfileWeight leftM)
          (numericCycleProfileWeight rightU + numericCycleProfileWeight rightM)
          (reachable leftU leftM) (acyclic rightU rightM)
          (fun l r => properInventoryMatch
            (numericCycleProfileWeight rightU + numericCycleProfileWeight rightM) output l r
            (inventoryEdgePower (numericCycleProfileWeight rightU)
              (numericCycleProfileWeight leftU + numericCycleProfileWeight leftM) rightU l))))


def inventoryHeader
    (reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Int)
    (p : NumericCycleProfile) : Nat :=
  (cycleSplit p (fun marked unmarked =>
    (2 ^ numericCycleProfileCycleCount unmarked : Nat) *
      partitionInventorySum (numericCycleProfileWeight unmarked + numericCycleProfileWeight marked)
        (reachable unmarked marked))).toNat


def inventoryAcyclic (blocks acyclic : NumericCycleProfile → NumericCycleProfile → Nat)
    (p output : NumericCycleProfile) : Nat :=
  if numericCycleProfileWeight p = 0 then emptyInventoryCoefficientCell output else
    (cycleSplit p (fun selected rest =>
      if numericCycleProfileWeight selected = 0 then 0 else
        inventoryConvolution (numericCycleProfileWeight selected) (numericCycleProfileWeight rest)
          (fun l => blocks selected l) (fun r => acyclic rest r)
          (fun l r => inventoryMatch output l r
            (nonemptySourceSign (NatPrefixSum (numericCycleProfileWeight selected + 1) l.multiplicity) *
              inventoryEdgePower (numericCycleProfileWeight selected)
                (numericCycleProfileWeight rest) selected r)))).toNat


def inventoryTransition (values : CycleAddress → Int) : CycleAddress → Int
  | .block p o => inventoryBlock
      (fun q => (values (.header q)).toNat) (fun q r => (values (.block q r)).toNat) p o
  | .acyclic p o => inventoryAcyclic
      (fun q r => (values (.block q r)).toNat) (fun q r => (values (.acyclic q r)).toNat) p o
  | .marked p q o => inventoryMarked
      (fun q r => (values (.block q r)).toNat) (fun q r => (values (.acyclic q r)).toNat) p q o
  | .reachable a p o => inventoryReachable
      (fun q r => (values (.acyclic q r)).toNat) (fun a q r => (values (.reachable a q r)).toNat) a p o
  | .markedReachable p q o => inventoryMarkedReachable
      (fun p q r => values (.marked p q r)) (fun p q r => values (.markedReachable p q r)) p q o
  | .header p => inventoryHeader (fun p q r => values (.markedReachable p q r)) p


def inventoryRun : Nat → CycleAddress → Int
  | 0, _ => 0
  | n+1, address => inventoryTransition (inventoryRun n) address

def cycleMass (p : NumericCycleProfile) : Nat :=
  ((List.finRange (p.bound+1)).map (fun i => i.val*p.multiplicity i.val)).sum

def cycleRank : CycleAddress → Nat
  | .block p _ => 6*cycleMass p
  | .acyclic p _ => 6*cycleMass p+1
  | .marked p q _ => 6*(cycleMass p+cycleMass q)+2
  | .reachable _ p _ => 6*cycleMass p+3
  | .markedReachable p q _ => 6*(cycleMass p+cycleMass q)+4
  | .header p => 6*cycleMass p+5


def inventoryTable (address : CycleAddress) : Int := inventoryRun (cycleRank address+1) address

theorem inventory_table_fixed (address : CycleAddress) :
    inventoryTransition inventoryTable address = inventoryTable address := by sorry

theorem inventory_table_unique (values : CycleAddress → Int)
    (fixed : ∀ address, inventoryTransition values address = values address) :
    values = inventoryTable := by sorry

abbrev CycleVertices (p : NumericCycleProfile) :=
  (i : (length : Fin (p.bound+1)) × Fin (p.multiplicity length.val)) × Fin i.1.val

def cycleSuccessor (p : NumericCycleProfile) (v : CycleVertices p) : CycleVertices p :=
  ⟨v.1,⟨(v.2.val+1)%v.1.1.val,Nat.mod_lt _ (cycle_vertex_positive p v)⟩⟩


def rootedCycleSuccessor (p : NumericCycleProfile) : Option (CycleVertices p) → Option (CycleVertices p) :=
  Option.map (cycleSuccessor p)


def cycleFixedStrong (p : NumericCycleProfile) : Nat :=
  Nat.card {E : Option (CycleVertices p) → Option (CycleVertices p) → Prop //
    Strong E ∧ Loopless E ∧ T1T2Collapse E none ∧
      ∀ a b, E a b ↔ E (rootedCycleSuccessor p a) (rootedCycleSuccessor p b)}


theorem inventory_table_header (p : NumericCycleProfile) :
    inventoryTable (.header p) = (cycleFixedStrong p : Int) := by sorry

inductive CycleFamily where
  | rooted (loops : Bool)
  | source
  | strong


def cyclePartitionSum (n : Nat) (weight : NumericCycleProfile → Nat) : Nat :=
  populationSum (fun parts : CyclePartition n => weight (cyclePartitionNumericProfile n parts))


def inventoryReachSum (pools vertices : NumericCycleProfile) : Int :=
  partitionInventorySum (cycleMass vertices) (fun o => inventoryTable (.reachable pools vertices o))


def cycleCount (p : NumericCycleProfile) : Nat :=
  ((List.finRange (cycleMass p+1)).map (fun i => p.multiplicity i.val)).sum


def inventoryRooted (p : NumericCycleProfile) : Int :=
  cycleSplit p (fun selected rest => inventoryTable (.header selected) *
    inventoryReachSum (numericRootPoolProfile selected) rest)


def inventoryFixed (kind : CycleFamily) (p : NumericCycleProfile) : Nat :=
  match kind with
  | .rooted loops => (inventoryRooted p).toNat * (if loops then 2^(cycleCount p+1) else 1)
  | .source => (inventoryReachSum unitPoolNumericProfile p).toNat
  | .strong => (inventoryTable (.header p)).toNat


def inventoryNumerator (kind : CycleFamily) (n : Nat) : Nat :=
  cyclePartitionSum n (fun p => arithmeticCycleClassWeight p * inventoryFixed kind p)

def cycleFamilyPredicate {V : Type} (kind : CycleFamily) (h : V) : (V → V → Prop) → Prop
  | E => match kind with
    | .rooted false => Loopless E ∧ RootedReducible h E
    | .rooted true => RootedReducible h E
    | .source => Loopless E ∧ RootedSource h E
    | .strong => Strong E ∧ Loopless E ∧ T1T2Collapse E h


def cycleOrbitCount (kind : CycleFamily) (n : Nat) (h : Fin n) : Nat :=
  Nat.card (Quotient (rootedFamilySetoid h (cycleFamilyPredicate kind h)))


theorem inventory_orbit_count (kind : CycleFamily) (n : Nat) (h : Fin n) :
    cycleOrbitCount kind n h = inventoryNumerator kind (n-1)/(n-1).factorial := by sorry

theorem inventory_numerator_divisible (kind : CycleFamily) (n : Nat) :
    n.factorial ∣ inventoryNumerator kind n := by sorry

def inventoryExitPort (pointed : Bool) (p : NumericCycleProfile) : NumericCycleProfile :=
  if pointed then numericRootPoolProfile p else p


def inventoryCoUpdate (pointed : Bool)
    (previous reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (pools p output : NumericCycleProfile) : Nat :=
  ((if pointed then (reachable pools (numericRootPoolProfile p) output : Int)
    else (2^numericCycleProfileCycleCount p : Nat) * (reachable pools p output : Int)) -
    cycleSplit p (fun selected rest =>
      if numericCycleProfileWeight rest = 0 then 0 else
        inventoryConvolution (numericCycleProfileWeight (inventoryExitPort pointed selected))
          (numericCycleProfileWeight rest)
          (fun l => previous pools selected l)
          (fun r => reachable (numericCycleProfileSum pools (inventoryExitPort pointed selected)) rest r)
          (fun l r => properInventoryMatch (numericCycleProfileWeight rest) output l r 1))).toNat


def inventoryCoRun (pointed : Bool) (fuel : Nat) :
    NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat :=
  Nat.rec (fun _ _ _ => 0) (fun _ previous => inventoryCoUpdate pointed previous
    (fun a p o => (inventoryTable (.reachable a p o)).toNat)) fuel

def inventoryCo (pointed : Bool) (a p o : NumericCycleProfile) : Nat :=
  inventoryCoRun pointed (cycleMass p+1) a p o

def partitionNatSum (bound : Nat) (weight : NumericCycleProfile → Nat) : Nat :=
  ((List.range (bound+1)).map (fun size => cyclePartitionSum size weight)).sum


def inventoryCoSum (pointed : Bool) (a p : NumericCycleProfile) : Nat :=
  partitionNatSum (cycleMass (inventoryExitPort pointed p)) (inventoryCo pointed a p)


def inventoryEndpointFixed (pointed loops : Bool) (p : NumericCycleProfile) : Nat :=
  (if pointed then
    (inventoryTable (.header (numericRootPoolProfile p)) +
      cycleSplit p (fun selected rest => inventoryTable (.header selected) *
        (inventoryCoSum true (numericRootPoolProfile selected) rest : Int))).toNat
   else if cycleMass p=0 then 1 else 2*inventoryCoSum false unitPoolNumericProfile p) *
  (if loops then 2^(cycleCount p+(if pointed then 2 else 0)) else 1)

def inventoryEndpointNumerator (pointed loops : Bool) (n : Nat) : Nat :=
  cyclePartitionSum n (fun p => arithmeticCycleClassWeight p * inventoryEndpointFixed pointed loops p)

def endpointPredicate {V : Type} (pointed loops : Bool) (h t : V) : (V → V → Prop) → Prop :=
  if pointed then
    if loops then RootedExit h t else fun E => Loopless E ∧ RootedExit h t E
  else if loops then RootedSourceSink h t else fun E => Loopless E ∧ RootedSourceSink h t E

def endpointOrbitCount (pointed loops : Bool) (n : Nat) (h t : Fin n) : Nat :=
  Nat.card (Quotient (rootExitFamilySetoid h t (endpointPredicate pointed loops h t)))

theorem inventory_endpoint_numerator_exact (pointed loops : Bool) (n : Nat) (h t : Fin n)
    (different : t≠h) : inventoryEndpointNumerator pointed loops (n-2) =
      endpointOrbitCount pointed loops n h t * (n-2).factorial := by sorry

theorem inventory_endpoint_orbit_count (pointed loops : Bool) (n : Nat) (h t : Fin n)
    (different : t≠h) : endpointOrbitCount pointed loops n h t =
      inventoryEndpointNumerator pointed loops (n-2)/(n-2).factorial := by sorry

abbrev RotationVertices {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :=
  OrbitCycleVertex ell gamma


def rotationZero (ell : Nat) : Fin (ell+1) := ⟨0,Nat.zero_lt_succ ell⟩

theorem rotation_origin_bound {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :
    0<(ell+1)*(gamma (rotationZero t)+1) := by sorry

def rotationOrigin {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) : RotationVertices ell gamma :=
  ⟨rotationZero t,⟨0,rotation_origin_bound ell gamma⟩⟩


def rotationOne (ell : Nat) : Fin (ell+1) :=
  ⟨1%(ell+1),rotation_mod_bound ell 1⟩

theorem rotation_vertex_bound {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationVertices ell gamma) :
    (v.2.val+1)%((ell+1)*(gamma v.1+1))<((ell+1)*(gamma v.1+1)) := by sorry

def rotationNext {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationVertices ell gamma) : RotationVertices ell gamma :=
  ⟨v.1,⟨(v.2.val+1)%((ell+1)*(gamma v.1+1)),
    rotation_vertex_bound v⟩⟩

abbrev RotationAssignment {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :=
  {a : RotationVertices ell gamma → Fin (ell+1) //
    (∀ v, a (rotationNext v)=a v+rotationOne ell) ∧
      a (rotationOrigin ell gamma)=rotationZero ell}

theorem rotation_partition_injective {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a b : RotationAssignment ell gamma)
    (same : ∀ u v, a.val u=a.val v ↔ b.val u=b.val v) : a=b := by sorry

abbrev RotationFiber {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (k : Fin (ell+1)) := {v // a.val v=k}

def rotationStep {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (k : Fin (ell+1)) (v : RotationFiber a k) :
    RotationFiber a (k+rotationOne ell) := ⟨rotationNext v.val, by rw [a.property.1,v.property]⟩


abbrev RotationRegions {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) :=
  {G : (k : Fin (ell+1)) → PointedRegion (RotationFiber a k) // ∀ k,
    (G (k+rotationOne ell)).1=rotationStep a k (G k).1 ∧
    ∀ u v : RotationFiber a k, (G k).2.val u v ↔
      (G (k+rotationOne ell)).2.val (rotationStep a k u) (rotationStep a k v)}

abbrev RotationConfiguration {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :=
  (a : RotationAssignment ell gamma) × RotationRegions a


abbrev RotationReturnVertices {t : Nat} (gamma : Fin (t+1) → Nat) :=
  ReturnCycleVertex gamma

theorem rotation_return_bound {t : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationReturnVertices gamma) : (v.2.val+1)%(gamma v.1+1)<gamma v.1+1 := by sorry

def rotationReturnNext {t : Nat} {gamma : Fin (t+1) → Nat}
    (v : RotationReturnVertices gamma) : RotationReturnVertices gamma :=
  ⟨v.1,⟨(v.2.val+1)%(gamma v.1+1),rotation_return_bound v⟩⟩

def rotationReturnCount {t : Nat} (gamma : Fin (t+1) → Nat) : Nat :=
  Nat.card {G : PointedRegion (RotationReturnVertices gamma) //
    rotationReturnNext G.1=G.1 ∧ ∀ u v, G.2.val u v ↔
      G.2.val (rotationReturnNext u) (rotationReturnNext v)}

theorem rotation_configuration_count {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat) :
    Nat.card (RotationConfiguration ell gamma)=(ell+1)^t*rotationReturnCount gamma := by sorry

theorem rotation_configuration_no_header {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat)
    (noFixed : ∀ i, gamma i≠0) : Nat.card (RotationConfiguration ell gamma)=0 := by sorry

def rotationRootedCount {t : Nat} (gamma : Fin (t+1) → Nat)
    (h : RotationReturnVertices gamma) : Nat :=
  Nat.card {E : RotationReturnVertices gamma → RotationReturnVertices gamma → Prop //
    Strong E ∧ Loopless E ∧ T1T2Collapse E h ∧
      ∀ u v, E u v ↔ E (rotationReturnNext u) (rotationReturnNext v)}


theorem rotation_configuration_fixed_header {t : Nat} (ell : Nat) (gamma : Fin (t+1) → Nat)
    (h : RotationReturnVertices gamma) (fixed : rotationReturnNext h=h) :
    Nat.card (RotationConfiguration ell gamma)=
      (ell+1)^t*Nat.card {i : Fin (t+1) // gamma i=0}*rotationRootedCount gamma h := by sorry

def rotationIterate {V : Type} (f : V → V) (n : Nat) (v : V) : V :=
  Nat.rec v (fun _ w => f w) n

def rotationExactPeriod {V : Type} (f : V → V) (v : V) (period : Nat) : Prop :=
  0<period ∧ rotationIterate f period v=v ∧
    ∀ n, 0<n → n<period → rotationIterate f n v≠v


def rotationRegionReturn {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (v : RotationFiber a (rotationZero ell)) :
    RotationFiber a (rotationZero ell) :=
  ⟨rotationIterate rotationNext (ell+1) v.val,by
    have positions := rotation_position_iterate a (ell+1) v.val
    have zeroMod : (⟨(ell+1)%(ell+1),Nat.mod_lt _ (Nat.zero_lt_succ ell)⟩ : Fin (ell+1))=0 :=
      Fin.ext (Nat.mod_self _)
    exact positions.trans ((congrArg₂ (fun x y : Fin (ell+1) => x+y) v.property zeroMod).trans (Fin.add_zero 0))⟩

theorem rotation_return_period {t ell : Nat} {gamma : Fin (t+1) → Nat}
    (a : RotationAssignment ell gamma) (v : RotationFiber a (rotationZero ell)) (period : Nat)
    (exactReturn : rotationExactPeriod (rotationRegionReturn a) v period) :
    rotationExactPeriod rotationNext v.val ((ell+1)*period) := by sorry

theorem gamma_choice_finite (V : Type) [Finite V] : Finite (GammaChoice V) := by sorry

end

attribute [local instance] gamma_choice_finite

section

def gammaPartitionCensus {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (partition : Setoid V) (observe : List GammaNode → Int) : Int :=
  populationSum (fun choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block) =>
    populationProduct (fun block : Quotient partition =>
      gammaBlockCoefficient (partitionBlockListing vertices partition block)
        (fun v => nodes v.val) (choices block)) *
      observe ((quotientListing vertices partition).elements.map (fun block =>
        electionT2PhysicalChoiceReturnedKey (partitionBlockListing vertices partition block)
          (fun v => nodes v.val) (choices block))))


def gammaInverseSum {I : Type} [Finite I] (cycles : FiniteListing I)
    (nodes : I → GammaNode) (lookup : List GammaNode → Int) : Int :=
  populationSum (fun partition : {P : Setoid I // P ≠ discretePartition I} =>
    (-1 : Int) ^ (Nat.card I - Nat.card (Quotient partition.val) + 1) *
      gammaPartitionCensus cycles nodes partition.val lookup)


structure GammaPhysicalSpecification : Prop where
  recurrence : ∀ (V : Type) [Finite V] (vertices : FiniteListing V) (base : V)
    (action : LabelIso V V), 2 ≤ Nat.card V → ∀ gamma : PermutationOrbit action → List Nat,
    (∀ orbit d, d ∈ gamma orbit → 0 < d) →
    gammaPhysicalCensus action gamma =
      (-1 : Int) ^ (Nat.card (PermutationOrbit action) + 1) * gammaPhysicalCycle action base gamma +
      gammaInverseSum (permutationOrbitListing vertices action)
        (fun orbit => (gammaPeriod action orbit, gamma orbit)) gammaNumericCensus
  decreases : ∀ (I : Type) [Finite I] (cycles : FiniteListing I) (nodes : I → GammaNode)
    (partition : Setoid I), partition ≠ discretePartition I →
    ∀ choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block),
      (gammaPartitionWord cycles nodes partition choices).length < Nat.card I

theorem gamma_physical_package : GammaPhysicalSpecification := by sorry

end

end ReducibleFlow.Statement
