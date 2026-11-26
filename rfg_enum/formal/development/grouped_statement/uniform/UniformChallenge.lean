module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum

/-! Combined mathematical interface under development; not yet whole-paper coverage. -/

@[expose] public section
noncomputable section

namespace ReducibleFlow.Formal
universe u w
variable {V : Type u}
/-- Reflexive directed reachability. -/
inductive Reach (E : V → V → Prop) (a : V) : V → Prop where
  | refl : Reach E a a
  | tail {b c : V} : Reach E a b → E b c → Reach E a c
/-- Strong connectivity, including the usual vacuous empty-carrier case. -/
def Strong (E : V → V → Prop) : Prop := ∀ a b, Reach E a b
/-- Delete a vertex and its incident edges. -/
def deleteVertex (E : V → V → Prop) (x a b : V) : Prop := a ≠ x ∧ b ≠ x ∧ E a b
def SameSCC (E : V → V → Prop) (a b : V) : Prop := Reach E a b ∧ Reach E b a
/-- A vertex dominates the target if every root-to-target path contains it. -/
def Dominates (E : V → V → Prop) (root x target : V) : Prop :=
  x=root ∨ x=target ∨ ¬ Reach (deleteVertex E x) root target
def Acyclic (E : V → V → Prop) : Prop := ∀ u v, E u v → ¬ Reach E v u
/-- The Hecht--Ullman acyclic-retained-edge characterization. -/
def HUreducible (E : V → V → Prop) (root : V) : Prop :=
  ∃ F : V → V → Prop, (∀ u v, F u v → E u v) ∧ Acyclic F ∧
    (∀ u v, E u v → ¬ F u v → Dominates E root v u)
def Flow (E : V → V → Prop) (root : V) : Prop := ∀ v, Reach E root v
def DeletedSCC (E : V → V → Prop) (root t v : V) : Prop :=
  v≠root ∧ SameSCC (deleteVertex E root) t v
/-- Every SCC after any deletion has one common entering target. -/
def SingleEntryAfterDeletion (E : V → V → Prop) : Prop :=
  ∀ root t, t≠root → ∀ u v p q, ¬ DeletedSCC E root t u → DeletedSCC E root t v →
    ¬ DeletedSCC E root t p → DeletedSCC E root t q → E u v → E p q → v=q
def dropLoop (E : V → V → Prop) (x a b : V) : Prop := E a b ∧ ¬ (a=x ∧ b=x)
abbrev Survivors (v : V) := {x : V // x≠v}
noncomputable def mergeMap (u v : V) (different : u≠v) : V → Survivors v := by
  classical
  exact fun x => if h : x=v then ⟨u,different⟩ else ⟨x,h⟩
def contractRelation (E : V → V → Prop) (u v : V) (different : u≠v)
    (a b : Survivors v) : Prop :=
  ∃ x y, E x y ∧ mergeMap u v different x=a ∧ mergeMap u v different y=b
/-- Literal T1 loop deletion and T2 unique-predecessor contraction.
The root is never removed; the terminal graph is an edgeless singleton. -/
inductive T1T2Collapse : {V : Type u} → (V → V → Prop) → V → Prop where
  | terminal {V : Type u} {E : V → V → Prop} {root : V}
      (single : ∀ v, v=root) (empty : ∀ a b, ¬ E a b) : T1T2Collapse E root
  | loop {V : Type u} {E : V → V → Prop} {root x : V}
      (edge : E x x) (rest : T1T2Collapse (dropLoop E x) root) : T1T2Collapse E root
  | merge {V : Type u} {E : V → V → Prop} {root u v : V}
      (edge : E u v) (different : u≠v) (notRoot : root≠v)
      (unique : ∀ x, E x v → x=u)
      (rest : T1T2Collapse (contractRelation E u v different) ⟨root,notRoot⟩) :
      T1T2Collapse E root
def Loopless (E : V → V → Prop) : Prop := ∀ v, ¬ E v v
def Source (E : V → V → Prop) (root : V) : Prop := ∀ v, ¬ E v root
def Sink (E : V → V → Prop) (sink : V) : Prop := ∀ v, ¬ E sink v
abbrev SimpleCoreFamily (Q : (V → V → Prop) → Prop) := {E // Loopless E ∧ Q E}
def RootedReducible (root : V) (E : V → V → Prop) : Prop := Flow E root ∧ T1T2Collapse E root
def RootedSource (root : V) (E : V → V → Prop) : Prop := RootedReducible root E ∧ Source E root
def RootedSourceSink (root sink : V) (E : V → V → Prop) : Prop :=
  RootedReducible root E ∧ Source E root ∧ Sink E sink ∧ ∀ v, Reach E v sink
def RootedExit (h exit : V) (E : V → V → Prop) : Prop :=
  RootedReducible h E ∧ ∀ v, Reach E v exit
def StrongRootedGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ T1T2Collapse E h}
def StrongSimpleGraph (V : Type u) := {E : V → V → Prop // Strong E ∧ Loopless E}
def RootSubsetGraph (V : Type u) (selected : V → Prop) :=
  {E : V → V → Prop // Strong E ∧ Loopless E ∧ ∀ h, selected h → T1T2Collapse E h}
def SomewhereStrongGraph (V : Type u) := {graph : StrongSimpleGraph V // ∃ h, T1T2Collapse graph.val h}
abbrev FreshSourceSinkGraph (V : Type u) (h : V) :=
  {E : Option V → Option V → Prop // Loopless E ∧ RootedSourceSink (some h) none E}
/-- Move each non-root entry edge to a loop at its tail, and conversely. -/
def encodeEntryLoops (E : V → V → Prop) (root a b : V) : Prop :=
  b≠root ∧ ((a=b ∧ E a root) ∨ (a≠b ∧ E a b))
def decodeEntryLoops (F : V → V → Prop) (root a b : V) : Prop :=
  a≠b ∧ ((b=root ∧ F a a) ∨ (b≠root ∧ F a b))
structure GraphIso {V : Type u} {W : Type w} (E : V → V → Prop) (F : W → W → Prop) where
  forward : V → W
  backward : W → V
  left_inverse : ∀ v, backward (forward v)=v
  right_inverse : ∀ w, forward (backward w)=w
  edge_iff : ∀ a b, E a b ↔ F (forward a) (forward b)
def RootedIsomorphic (root : V) (E F : V → V → Prop) : Prop :=
  ∃ iso : GraphIso E F, iso.forward root=root
theorem rooted_iso_refl (root : V) (E : V → V → Prop) : RootedIsomorphic root E E := by sorry
theorem rooted_iso_symm {root : V} {E F : V → V → Prop}
    (isomorphic : RootedIsomorphic root E F) : RootedIsomorphic root F E := by sorry
theorem rooted_iso_trans {root : V} {E F G : V → V → Prop}
    (first : RootedIsomorphic root E F) (second : RootedIsomorphic root F G) :
    RootedIsomorphic root E G := by sorry
def rootedFamilySetoid (root : V) (P : (V → V → Prop) → Prop) : Setoid {E // P E} where
  r := fun a b => RootedIsomorphic root a.val b.val
  iseqv := ⟨fun a => rooted_iso_refl root a.val,rooted_iso_symm,rooted_iso_trans⟩
def SimpleReducibleOrbits (root : V) := Quotient (rootedFamilySetoid root
  (fun E => Loopless E ∧ Flow E root ∧ T1T2Collapse E root))
def LoopySourceOrbits (root : V) := Quotient (rootedFamilySetoid root
  (fun E => Source E root ∧ Flow E root ∧ T1T2Collapse E root))
/-- A tree is given independently of reducibility by its acyclic parent map. -/
structure RootedParentTree (V : Type u) (h : V) where
  parent : V → V
  root : parent h=h
  acyclic : Acyclic (fun a b => b≠h ∧ a=parent b)
  flow : Flow (fun a b => b≠h ∧ a=parent b) h
def TreeArc {h : V} (tree : RootedParentTree V h) (a b : V) : Prop := b≠h ∧ a=tree.parent b
def doubledTree {h : V} (tree : RootedParentTree V h) (a b : V) : Prop :=
  TreeArc tree a b ∨ TreeArc tree b a
def AtLeastTwoPredecessors (E : V → V → Prop) (v : V) : Prop :=
  ∃ p q, E p v ∧ E q v ∧ p≠q
def ExactlyOnePredecessor (E : V → V → Prop) (v : V) : Prop :=
  ∃ p, E p v ∧ ∀ q, E q v → q=p
def ExactlyTwoPredecessors (E : V → V → Prop) (v : V) : Prop :=
  ∃ p q, E p v ∧ E q v ∧ p≠q ∧ ∀ r, E r v → r=p ∨ r=q
/-- Both marked roots are reducible and every unmarked vertex has at least
two predecessors. Fan shape and all-root validity are conclusions, not premises. -/
structure TwoRootTerminal (E : V → V → Prop) (a b : V) : Prop where
  distinct : a≠b
  loopless : Loopless E
  strong : Strong E
  atFirst : T1T2Collapse E a
  atSecond : T1T2Collapse E b
  ordinary : ∀ v, v≠a → v≠b → AtLeastTwoPredecessors E v
/-- Actual SCCs, not arbitrary supplied component partitions. -/
def inducedRelation (E : V → V → Prop) (S : V → Prop) (a b : {v // S v}) : Prop := E a.val b.val
theorem sameSCC_refl (E : V → V → Prop) (a : V) : SameSCC E a a := by sorry
theorem sameSCC_symm {E : V → V → Prop} {a b : V} (h : SameSCC E a b) : SameSCC E b a := by sorry
theorem sameSCC_trans {E : V → V → Prop} {a b c : V}
    (hab : SameSCC E a b) (hbc : SameSCC E b c) : SameSCC E a c := by sorry
def sccSetoid (E : V → V → Prop) : Setoid V where
  r := SameSCC E
  iseqv := ⟨sameSCC_refl E,sameSCC_symm,sameSCC_trans⟩
def Component (E : V → V → Prop) := Quotient (sccSetoid E)
def componentOf (E : V → V → Prop) (v : V) : Component E := Quotient.mk (sccSetoid E) v
def Condensation (E : V → V → Prop) (C D : Component E) : Prop :=
  C≠D ∧ ∃ a b, componentOf E a=C ∧ componentOf E b=D ∧ E a b
abbrev SourceComponent (E : V → V → Prop) := {C : Component E // Source (Condensation E) C}
abbrev HeaderElection (E : V → V → Prop) := ∀ C : SourceComponent E, {v // componentOf E v=C.val}
def electionRelation (E : V → V → Prop) (election : HeaderElection E) : Option V → Option V → Prop
  | none,none => False
  | none,some v => ∃ C : SourceComponent E, (election C).val=v
  | some _,none => False
  | some a,some b => E a b
def SomeElectionReducible (E : V → V → Prop) : Prop :=
  ∃ election : HeaderElection E, T1T2Collapse (electionRelation E election) none
def EveryElectionReducible (E : V → V → Prop) : Prop :=
  ∀ election : HeaderElection E, T1T2Collapse (electionRelation E election) none
inductive ElectionMode where | some | every
def ElectionModeValid (mode : ElectionMode) (E : V → V → Prop) : Prop :=
  match mode with | .some => SomeElectionReducible E | .every => EveryElectionReducible E
/-- Flat all-root graphs and the physical return-leaf construction. -/
def ValidFlatGraph (V : Type u) (h : V) :=
  {E : V → V → Prop // Strong E ∧ Acyclic (deleteVertex E h) ∧ (∀ v, ¬ E v v) ∧ ∀ root, T1T2Collapse E root}
def attachReturn (E : V → V → Prop) (u h : V) : Option V → Option V → Prop
  | some a,some b => E a b
  | some a,none => a=u
  | none,some b => b=h
  | none,none => False
def returnLeafBase (F : Option V → Option V → Prop) (a b : V) : Prop := F (some a) (some b)
structure ReturnLeafCertificate (h : V) (F : Option V → Option V → Prop) : Prop where
  baseStrong : Strong (returnLeafBase F)
  flat : Acyclic (deleteVertex F (some h))
  loopless : ∀ v, ¬ F v v
  everywhere : ∀ root, T1T2Collapse F root
  outgoing : ∀ v, F none v ↔ v=some h
  incoming : ∃ u, ∀ v, F v none ↔ v=some u
def ReturnLeafGraph (V : Type u) (h : V) := {F // ReturnLeafCertificate h F}
def SeseBlockStructure (V : Type u) :=
  {t : (V → V → Prop) × (V × V) // (∀ v, ¬ t.1 v v) ∧ Strong t.1 ∧
    ∀ root, T1T2Collapse (attachReturn t.1 t.2.2 t.2.1) root}
/-- Formal power series: ordinary Cauchy product, shift, exponential and substitution. -/
abbrev RationalSeries := Nat → Rat
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
universe u w v
variable {V : Type u}
/-- Restriction on the ambient carrier, retaining isolated outside vertices. -/
def inside (E : V → V → Prop) (S : V → Prop) (a b : V) : Prop := S a ∧ S b ∧ E a b
def insertEdge (E : V → V → Prop) (a b u v : V) : Prop := E u v ∨ (u=a ∧ v=b)
/-- Simple directed paths record their internal vertices explicitly. -/
inductive Path (E : V → V → Prop) : V → List V → V → Prop where
  | nil {a} : Path E a [] a
  | cons {a b c xs} : E a b → Path E b xs c → a ∉ xs++[c] → Path E a (a::xs) c
def ChildRegion (E : V → V → Prop) (S : V → Prop) (root t v : V) : Prop :=
  S v ∧ DeletedSCC (inside E S) root t v
/-- Recursive SCC hierarchy with ambient unique-entry conditions. -/
inductive EntryHierarchy (E : V → V → Prop) : (V → Prop) → V → Prop where
  | node {S root} (rootIn : S root) (entry : ∀ u v, ¬S u → S v → E u v → v=root)
      (header : V → V) (headerIn : ∀ t, S t → t≠root → ChildRegion E S root t (header t))
      (children : ∀ t, S t → t≠root → EntryHierarchy E (ChildRegion E S root t) (header t)) :
      EntryHierarchy E S root
inductive HierarchyDescent (E : V → V → Prop) (S : V → Prop) (root : V) : (V → Prop) → V → Prop where
  | self : HierarchyDescent E S root S root
  | child {P : V → Prop} {p t e : V} (parent : HierarchyDescent E S root P p)
      (member : P t) (different : t≠p) (headerIn : ChildRegion E P p t e)
      (certificate : EntryHierarchy E (ChildRegion E P p t) e) :
      HierarchyDescent E S root (ChildRegion E P p t) e
section
variable {I : Type w}
def BlockCross (E : V → V → Prop) (label : V → I) (i j : I) : Prop :=
  i≠j ∧ ∃ a b, label a=i ∧ label b=j ∧ E a b
/-- An arbitrary acyclic header-targeting assembly; SCCs are a conclusion. -/
structure RegionAssembly (E : V → V → Prop) (root : V) (label : V → I) (header : I → V) : Prop where
  header_in : ∀ i, label (header i)=i
  root_header : header (label root)=root
  strong : ∀ a b, label a=label b → Reach (inside E (fun v => label v=label a)) a b
  reducible : ∀ i, T1T2Collapse (inducedRelation E (fun v => label v=i)) ⟨header i,header_in i⟩
  entry : ∀ a b, E a b → label a≠label b → b=header (label b)
  acyclic : Acyclic (BlockCross E label)
  reachable : Flow (BlockCross E label) (label root)
end
def quotientRelation {Q : Type v} (E : V → V → Prop) (f : V → Q) (a b : Q) : Prop :=
  a≠b ∧ ∃ x y, f x=a ∧ f y=b ∧ E x y
noncomputable def blockVertex (S : V → Prop) (a : V) : Option {w // ¬S w} := by
  classical
  exact if h : S a then none else some ⟨a,h⟩
def blockRelation (E : V → V → Prop) (S : V → Prop) := quotientRelation E (blockVertex S)
/-- Contract the outside of a single-entry block to its fresh return vertex. -/
def returnRelation (E : V → V → Prop) (S : V → Prop) (b : {w // S w}) :
    Option {w // S w} → Option {w // S w} → Prop
  | some a,some d => E a.val d.val
  | some a,none => ∃ w, ¬S w ∧ E a.val w
  | none,some d => d=b
  | none,none => False
def rootSkeleton (E : V → V → Prop) (h : V) := quotientRelation E (componentOf (deleteVertex E h))
def RootReturnCertificates (E : V → V → Prop) (h : V) : Prop :=
  ∀ t, t≠h → ∃ b : {q // DeletedSCC E h t q},
    (∀ a d, ¬DeletedSCC E h t a → DeletedSCC E h t d → E a d → d=b.val) ∧
      ∀ root, T1T2Collapse (returnRelation E (DeletedSCC E h t) b) root
def StrongFibers {Q : Type v} (E : V → V → Prop) (f : V → Q) : Prop :=
  ∀ a b, f a=f b → Reach (inside E (fun w => f w=f a)) a b
def ExitSource (E : V → V → Prop) (S : V → Prop) (a : V) : Prop := S a ∧ ∃ b, ¬S b ∧ E a b
def DominatorCone (E : V → V → Prop) (h x v : V) : Prop := Dominates E h x v
def UniqueConeEscapeTargets (E : V → V → Prop) (h : V) : Prop :=
  ∀ x, x≠h → ∀ a d p q, DominatorCone E h x a → ¬DominatorCone E h x d →
    DominatorCone E h x p → ¬DominatorCone E h x q → E a d → E p q → d=q
def componentRelation (E : V → V → Prop) (C : Component E) := inducedRelation E (fun v => componentOf E v=C)
def ComponentEntryAt (E : V → V → Prop) (C : Component E) (h : {v // componentOf E v=C}) : Prop :=
  ∀ a b, E a b → componentOf E b=C → componentOf E a≠C → b=h.val
def NonSourceElectionRegions (E : V → V → Prop) : Prop :=
  ∀ C : Component E, ¬Source (Condensation E) C → ∃ h : {v // componentOf E v=C},
    ComponentEntryAt E C h ∧ T1T2Collapse (componentRelation E C) h
/-- Unpointed contractions act on partitions of the original vertex labels. -/
def PartitionCross (E : V → V → Prop) (R : Setoid V) (a b : V) : Prop :=
  ¬R.r a b ∧ ∃ x y, R.r x a ∧ R.r y b ∧ E x y
def PartitionEligible (E : V → V → Prop) (R : Setoid V) (p v : V) : Prop :=
  PartitionCross E R p v ∧ ∀ x, PartitionCross E R x v → R.r x p
def MergeGroup (R : Setoid V) (p v x : V) : Prop := R.r x p ∨ R.r x v
def MergeRelation (R : Setoid V) (p v x y : V) : Prop := R.r x y ∨ (MergeGroup R p v x ∧ MergeGroup R p v y)
def mergePartition (R : Setoid V) (p v : V) : Setoid V where
  r := MergeRelation R p v
  iseqv := by sorry
def PartitionStep (E : V → V → Prop) (R S : Setoid V) : Prop :=
  ∃ p v, PartitionEligible E R p v ∧ S=mergePartition R p v
def PartitionNormal (E : V → V → Prop) (R : Setoid V) : Prop := ∀ p v, ¬PartitionEligible E R p v
def discretePartition (V : Type u) : Setoid V where
  r := Eq
  iseqv := by sorry
def PartitionOneCell (R : Setoid V) : Prop := ∃ a, ∀ b, R.r b a
def HasUnpointedHeader (E : V → V → Prop) : Prop := ∃ root, T1T2Collapse E root
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
abbrev PartitionBlock (partition : Setoid V) (block : Quotient partition) :=
  {v : V // Quotient.mk partition v=block}
def TwoHeaderStrongGraph (V : Type u) (a b : V) :=
  {E : V → V → Prop // Loopless E ∧ Strong E ∧ T1T2Collapse E a ∧ T1T2Collapse E b}
abbrev ProtectedLocalRoot (partition : Setoid V) (a b : V) (block : Quotient partition)
    (allowed : PartitionBlock partition block → Prop) :=
  {v : PartitionBlock partition block // allowed v ∧
    (block=Quotient.mk partition a → v.val=a) ∧ (block=Quotient.mk partition b → v.val=b)}
def AnchoredBlock (V : Type u) (h a : V) :=
  {selected : V → Prop // ¬ selected h ∧ selected a}
abbrev TwoRootTerminalGraph (V : Type u) (a b : V) :=
  {E : V → V → Prop // TwoRootTerminal E a b}
/-- Exactly one entering edge, rather than merely one entering target. -/
def ElectionOriginalUniqueEntryEdge {V : Type} (E : V → V → Prop) : Prop :=
  Strong E ∧ ∀ root t, t≠root → ∃ edge : V×V,
    (¬DeletedSCC E root t edge.fst ∧ DeletedSCC E root t edge.snd ∧ E edge.fst edge.snd) ∧
      ∀ other : V×V, (¬DeletedSCC E root t other.fst ∧ DeletedSCC E root t other.snd ∧ E other.fst other.snd) → other=edge
end ReducibleFlow.Formal

namespace ReducibleFlow.Formal
universe u
/-- Finite arithmetic trees with literals, table reads and three ring operations. -/
inductive CachedIntExpr (Address : Type u) where
  | literal : Int → CachedIntExpr Address
  | read : Address → CachedIntExpr Address
  | add : CachedIntExpr Address → CachedIntExpr Address → CachedIntExpr Address
  | sub : CachedIntExpr Address → CachedIntExpr Address → CachedIntExpr Address
  | mul : CachedIntExpr Address → CachedIntExpr Address → CachedIntExpr Address
def CachedIntExpr.eval {Address : Type u} (values : Address → Int) : CachedIntExpr Address → Int
  | .literal value => value
  | .read address => values address
  | .add first second => first.eval values+second.eval values
  | .sub first second => first.eval values-second.eval values
  | .mul first second => first.eval values*second.eval values
def CachedIntExpr.operations {Address : Type u} : CachedIntExpr Address → Nat
  | .literal _ => 0
  | .read _ => 0
  | .add first second => first.operations+second.operations+1
  | .sub first second => first.operations+second.operations+1
  | .mul first second => first.operations+second.operations+1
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
end ReducibleFlow.Formal

namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open scoped BigOperators

/-- Ordinary rational formal-series operations, independent of legacy instances. -/
def sProduct (f g : RationalSeries) : RationalSeries :=
  fun n => ((List.finRange (n+1)).map (fun i => f i.val*g (n-i.val))).sum
def sOne : RationalSeries := fun n => if n=0 then 1 else 0
def sShift (f : RationalSeries) : RationalSeries | 0 => 0 | n+1 => f n
def sExp (f : RationalSeries) : RationalSeries
  | 0 => 1
  | n+1 => mkRat 1 (n+1) * ((List.finRange (n+1)).map (fun i =>
      (i.val+1 : Nat)*f (i.val+1)*sExp f (n-i.val))).sum
termination_by n => n
decreasing_by omega
def sPower (f : RationalSeries) : Nat → RationalSeries
  | 0 => sOne
  | k+1 => sProduct (sPower f k) f
def sCompose (f g : RationalSeries) : RationalSeries :=
  fun n => ((List.finRange (n+1)).map (fun k => f k.val*sPower g k.val n)).sum
def denominator (tau : RationalSeries) : RationalSeries :=
  fun n => 2*sExp tau n-sOne n-2*sProduct tau (sExp tau) n
def numerator (tau : RationalSeries) : RationalSeries :=
  sProduct (sProduct tau (sExp tau)) (fun n => 2*sExp tau n-sOne n)

/-- Ordinary finite cardinalities of the literal loopless graph populations. -/
def rooted (n : Nat) (h : Fin n) : Nat :=
  Nat.card (SimpleCoreFamily (RootedReducible h))
def source (n : Nat) (h : Fin n) : Nat :=
  Nat.card (SimpleCoreFamily (RootedSource h))
def strongRoot : Nat → Nat
  | 0 => 0
  | n+1 => Nat.card (StrongRootedGraph (Fin (n+1)) ⟨0,Nat.zero_lt_succ n⟩)
def headers {n : Nat} (E : Fin n → Fin n → Prop) : Nat :=
  Nat.card {h : Fin n // T1T2Collapse E h}
def moment (n s : Nat) : Nat :=
  Nat.card (RootSubsetGraph (Fin n) (fun h => h.val < s))
def distribution (n j : Nat) : Nat :=
  Nat.card {E : Fin n → Fin n → Prop // Strong E ∧ Loopless E ∧ headers E = j}
def strong (n : Nat) : Nat := Nat.card (StrongSimpleGraph (Fin n))
def somewhere (n : Nat) : Nat := Nat.card (SomewhereStrongGraph (Fin n))
def everywhere (n : Nat) : Nat := Nat.card (RootSubsetGraph (Fin n) (fun _ => True))
def edges {n : Nat} (E : Fin n → Fin n → Prop) : Nat :=
  Nat.card {pair : Fin n × Fin n // E pair.1 pair.2}

/-- Endpoint counts use distinct entry and exit for sizes at least two. -/
def sourceSink : Nat → Nat
  | 0 => 0
  | 1 => Nat.card (SimpleCoreFamily (RootedSourceSink (0 : Fin 1) (0 : Fin 1)))
  | n+2 => Nat.card (FreshSourceSinkGraph (Fin (n+1)) ⟨0,Nat.zero_lt_succ n⟩)
def rootedExit : Nat → Nat
  | 0 => 0
  | 1 => Nat.card (SimpleCoreFamily (RootedExit (0 : Fin 1) (0 : Fin 1)))
  | n+2 => Nat.card (SimpleCoreFamily (RootedExit (0 : Fin (n+2)) (1 : Fin (n+2))))
def election (mode : ElectionMode) (n : Nat) : Nat :=
  Nat.card (SimpleCoreFamily (V := Fin n) (ElectionModeValid mode))
def electionStrong (mode : ElectionMode) : Nat → Nat :=
  ElectionMode.casesOn (motive := fun _ => Nat → Nat) mode somewhere everywhere
def ordinaryKernel (n : Nat) : Int := n * strongRoot n
def correctionKernel (mode : ElectionMode) (n : Nat) : Int :=
  (electionStrong mode n : Int) - ordinaryKernel n

/-- Exact loop/entry identities on the literal graph populations. -/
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

/-- The all-orders semantic characterizations, with finiteness explicit in Fin n. -/
structure StructuralSpecification : Prop where
  hu : ∀ n (E : Fin n → Fin n → Prop) h, Flow E h →
    (T1T2Collapse E h ↔ HUreducible E h)
  singleEntry : ∀ n (E : Fin n → Fin n → Prop), Strong E →
    ((∀ h, T1T2Collapse E h) ↔ SingleEntryAfterDeletion E)
  reversal : ∀ n (E : Fin n → Fin n → Prop), Strong E →
    (∀ h, T1T2Collapse E h) → ∀ h, T1T2Collapse (fun a b => E b a) h

/-- The sharp edge theorem includes the doubled-tree witnesses, not just a bound. -/
structure EdgeSpecification : Prop where
  upper : ∀ n (E : Fin n → Fin n → Prop), Strong E → Loopless E →
    (∀ h, T1T2Collapse E h) → edges E ≤ 2*(n-1)
  doubledTree : ∀ n (h : Fin n) (tree : RootedParentTree (Fin n) h),
    Strong (doubledTree tree) ∧ Loopless (doubledTree tree) ∧
    (∀ root, T1T2Collapse (doubledTree tree) root) ∧ edges (doubledTree tree) = 2*(n-1)

/-- Direct graph-defined terminal population; no fan shape is assumed. -/
structure TerminalSpecification : Prop where
  structureTheorem : ∀ n (E : Fin n → Fin n → Prop) a b, TwoRootTerminal E a b →
    ExactlyOnePredecessor E a ∧ ExactlyOnePredecessor E b ∧
    (∀ v, v ≠ a → v ≠ b → ExactlyTwoPredecessors E v) ∧ (∀ root, T1T2Collapse E root)
  count : ∀ n (a b : Fin n), b ≠ a →
    Nat.card {E : Fin n → Fin n → Prop // TwoRootTerminal E a b} =
      (n-2).factorial * 3^(n-2)

/-- Endpoint variants share the same reachable table A as the main system. -/
structure SinkSpecification (A T : Nat → Nat → Nat → Nat) : Prop where
  empty : ∀ a, T a 0 0 = 1
  step : ∀ a n k, (T a n k : Int) = (2^n : Nat) * (A a n k : Int) -
    ∑ s ∈ Finset.range n, (n.choose s : Int) * ∑ m ∈ Finset.range k,
      (T a s m : Int) * (A (a+s) (n-s) (k-m) : Int)
  one : sourceSink 1 = 1
  two : sourceSink 2 = 1
  count : ∀ n, (sourceSink (n+3) : Int) = 2 * ∑ k ∈ Finset.range (n+2), (T 1 (n+1) k : Int)
  above : ∀ a n k, n < k → T a n k = 0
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

/-- Exact signed two-colour assembly, for both existential and universal elections. -/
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

/-- Binomial moments, full inversion, and the prohibition on exactly one header.
The zero-vertex conventions are inherited from the explicit populations. -/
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

/-- EGFs of the actual flat, return-leaf and SESE-block graph populations. -/
def flat (n : Nat) : Nat := Nat.card (ValidFlatGraph (Fin (n+1)) (0 : Fin (n+1)))
def returns (n : Nat) : Nat := Nat.card (ReturnLeafGraph (Fin (n+1)) (0 : Fin (n+1)))
def blocks (n : Nat) : Nat := Nat.card (SeseBlockStructure (Fin n))
def flatCoefficients : RationalSeries := fun n => mkRat (flat n : Int) n.factorial
def returnCoefficients : RationalSeries := fun n => mkRat (returns n : Int) n.factorial
/-- The closed all-root species system, stated coefficientwise over the rationals.
Product, exponential and composition below are literal formal-series operations. -/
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

end ReducibleFlow.Statement

namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open scoped BigOperators
universe u v

/-- A finite sum depends on the population, not a chosen enumeration order. -/
def populationSum {A : Type u} [Finite A] {R : Type v} [AddCommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∑ a, weight a
/-- A finite product with the same ordinary mathematical convention. -/
def populationProduct {A : Type u} [Finite A] {R : Type v} [CommMonoid R] (weight : A → R) : R := by
  classical
  letI := Fintype.ofFinite A
  exact ∏ a, weight a

end ReducibleFlow.Statement

namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u
variable {V : Type u} [Finite V]

/-- There are finitely many partitions of a finite carrier. -/
instance finitePartitions : Finite (Setoid V) :=
  Finite.of_injective (fun partition : Setoid V => partition.r) (by
    intro first second same
    cases first
    cases second
    cases same
    rfl)
instance finiteSomewhereGraphs : Finite (SomewhereStrongGraph V) := by
  unfold SomewhereStrongGraph StrongSimpleGraph
  infer_instance
instance finitePartitionBlock (partition : Setoid V) (block : Quotient partition) :
    Finite (PartitionBlock partition block) := by
  unfold PartitionBlock
  infer_instance
/-- Outdegree-weighted mass over the actual strong graphs with some valid root. -/
def massWeight (capacity : V → Nat) (E : V → V → Prop) : Nat :=
  populationProduct (fun v => capacity v ^ Nat.card {w : V // E v w})
def headerMass (capacity : V → Nat) : Nat :=
  populationSum (fun graph : SomewhereStrongGraph V => massWeight capacity graph.val.val)
def retainedMass (weight : V → Nat) (allowed : V → Prop) : Nat :=
  populationSum (fun v : {v : V // allowed v} => weight v.val)
/-- Closed retained-root tree factor; the singleton boundary is explicit. -/
def unsignedBlock (weight : V → Nat) (allowed : V → Prop) : Nat :=
  if Nat.card V=1 then Nat.card {v : V // allowed v} else
    populationSum (fun v : {v : V // allowed v} => 2^weight v.val-1) ^ (Nat.card V-2) *
      populationSum (fun v : {v : V // allowed v} =>
        (2^weight v.val-1)*2^(retainedMass weight allowed-weight v.val))
def partitionSign (partition : Setoid V) : Int :=
  if Nat.card (Quotient partition)=Nat.card V then 0 else
    (-1 : Int)^(Nat.card V-Nat.card (Quotient partition)+1)
def partitionCapacity (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop)
    (block : Quotient partition) : Nat :=
  2^retainedMass (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val)-1
def partitionFactor (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) : Nat :=
  populationProduct (fun block : Quotient partition =>
    unsignedBlock (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val)) *
      headerMass (partitionCapacity partition weight allowed)
/-- All-orders inverse-contraction recurrence. Every nonzero partition term
has fewer vertices; all local coefficients are explicit functions of masses. -/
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

end ReducibleFlow.Statement

namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u
variable {V : Type u} [Finite V]

instance finiteTwoRootGraphs (a b : V) : Finite (TwoHeaderStrongGraph V a b) := by
  unfold TwoHeaderStrongGraph
  infer_instance
instance finiteTerminalGraphs (a b : V) : Finite {E : V → V → Prop // TwoRootTerminal E a b} := by
  infer_instance
def twoRootMass (capacity : V → Nat) (a b : V) : Nat :=
  populationSum (fun graph : TwoHeaderStrongGraph V a b => massWeight capacity graph.val)
def terminalMass (capacity : V → Nat) (a b : V) : Nat :=
  populationSum (fun graph : {E : V → V → Prop // TwoRootTerminal E a b} => massWeight capacity graph.val)
/-- A fixed root in a retained tree; no graph-count oracle is involved. -/
def fixedRootFactor (weight : V → Nat) (allowed : V → Prop) (root : V) : Nat :=
  if Nat.card V=1 then 1 else (2^weight root-1) *
    populationSum (fun v : {v : V // allowed v} => 2^weight v.val-1) ^ (Nat.card V-2) *
      2^(retainedMass weight allowed-weight root)
def protectedBlockFactor (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop)
    (a b : V) (block : Quotient partition) : Nat :=
  populationSum (fun root : ProtectedLocalRoot partition a b block (fun v => allowed v.val) =>
    fixedRootFactor (fun v : PartitionBlock partition block => weight v.val) (fun v => allowed v.val) root.val)
def protectedFactor (partition : Setoid V) (weight : V → Nat) (allowed : V → Prop) (a b : V) : Nat :=
  populationProduct (protectedBlockFactor partition weight allowed a b) *
    twoRootMass (partitionCapacity partition weight allowed) (Quotient.mk partition a) (Quotient.mk partition b)
/-- Independent protected-root inverse-contraction recurrence, with explicit
retained-root restrictions in each block. Terminal mass is the literal weighted
terminal family; its separate closed fan evaluation is not assumed here. -/
structure ProtectedSpecification : Prop where
  recurrence : ∀ (V : Type) [Finite V] (weight : V → Nat) (a b : V), a≠b →
    (twoRootMass (fun v => 2^weight v-1) a b : Int) =
      (terminalMass (fun v => 2^weight v-1) a b : Int) +
      populationSum (fun partition : Setoid V => partitionSign partition *
        populationSum (fun allowed : V → Prop => (-1 : Int)^(Nat.card V-Nat.card {v : V // allowed v}) *
          (protectedFactor partition weight allowed a b : Int)))

end ReducibleFlow.Statement

namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Hierarchy, unique region assembly, safe perturbations, return decomposition,
SESE geometry and election characterization on every finite carrier. -/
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

end ReducibleFlow.Statement

namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Unrooted isomorphism classes of loopless unique-entry-edge graphs. -/
def ueeSetoid (V : Type) : Setoid {E : V → V → Prop // Loopless E ∧ ElectionOriginalUniqueEntryEdge E} where
  r := fun first second => Nonempty (GraphIso first.val second.val)
  iseqv := by sorry

def ueeRooted (n : Nat) : Rat := Nat.card (Quotient (rootedFamilySetoid (Sum.inl () : Sum Unit (Fin n))
  (fun E => Loopless E ∧ ElectionOriginalUniqueEntryEdge E)))
def ueeUnrooted (n : Nat) : Rat :=
  Nat.card {graph : Quotient (ueeSetoid (Fin n)) // Nonempty (Fin n)}
/-- Coefficient recursion for a quotient by a unit-constant series. -/
def sQuotient (den num : RationalSeries) : RationalSeries
  | 0 => num 0
  | n+1 => num (n+1)-((List.finRange (n+1)).map (fun i => den (i.val+1)*sQuotient den num (n-i.val))).sum
termination_by n => n
decreasing_by omega
def sLog (content : RationalSeries) : RationalSeries
  | 0 => 0
  | n+1 => content (n+1)-mkRat 1 (n+1)*((List.finRange n).map (fun i =>
      (i.val+1 : Nat)*sLog content (i.val+1)*content (n-i.val))).sum
termination_by n => n
decreasing_by omega
def eulerTrace (content : RationalSeries) : RationalSeries := fun n =>
  ((List.finRange n).map (fun i => if n%(i.val+1)=0 then mkRat 1 (i.val+1)*content (n/(i.val+1)) else 0)).sum
def phi (n : Nat) : Nat := ((List.range n).map (fun i => if Nat.gcd (i+1) n=1 then 1 else 0)).sum
def adams (period : Nat) (content : RationalSeries) : RationalSeries :=
  fun degree => if period∣degree then content (degree/period) else 0
def oneMinus (rooted : RationalSeries) : RationalSeries := fun n => sOne n-sShift rooted n
def rootedUEEOperator (rooted : RationalSeries) : RationalSeries :=
  sExp (eulerTrace (sProduct (sShift rooted) (sQuotient (oneMinus rooted) sOne)))
/-- Unrooted cycle construction and its dissymmetry correction. -/
def unrootedUEEOperator (rooted : RationalSeries) : RationalSeries :=
  let child := sShift rooted
  fun degree => ((List.finRange degree).map (fun i => (phi (i.val+1) : Rat)*mkRat 1 (i.val+1)*
    sLog (sQuotient (fun mass => sOne mass-adams (i.val+1) child mass) sOne) degree)).sum-
      sProduct child (sProduct child (sQuotient (fun mass => sOne mass-child mass) sOne)) degree

end ReducibleFlow.Statement

namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u
variable {V : Type u} [Finite V]

instance finiteFanBlocks (a b : V) : Finite (AnchoredBlock V a b) := by
  unfold AnchoredBlock
  infer_instance

/-- Sum over the final letter of an ordered fan: the empty tail uses the
fallback, otherwise each last letter occurs (tail size - 1)! times. -/
def fanEndpoint (root : V) (fallback : Nat) (observe : V → Nat) : Nat :=
  if Nat.card {v : V // v≠root}=0 then fallback else
    (Nat.card {v : V // v≠root}-1).factorial *
      populationSum (fun v : {v : V // v≠root} => observe v.val)
/-- Actual terminal graphs with prescribed predecessor of the first mark. -/
def predecessorMass (capacity : V → Nat) (a b p : V) : Nat :=
  populationSum (fun graph : TwoRootTerminalGraph V a b =>
    if graph.val p a then massWeight capacity graph.val else 0)
def flatFanMass (capacity : V → Nat) (a b : V) (different : b≠a)
    (observe : V → Nat) : Nat :=
  capacity a^(Nat.card V-1) *
    populationProduct (fun v : {v : V // v≠a} => capacity v.val) *
    fanEndpoint (⟨b,different⟩ : {v : V // v≠a}) (observe b) (fun v => observe v.val)
/-- Closed exterior factor after replacing a smaller terminal block by one port. -/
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
/-- The weighted terminal evaluator has no terminal-count oracle: its only
recursive calls are the explicitly displayed smaller anchored subsets. -/
structure FanSpecification : Prop where
  recurrence : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b p : V) (different : b≠a),
    predecessorMass capacity a b p = flatFanMass capacity a b different (fun v => if v=p then 1 else 0) +
      populationSum (fun block : AnchoredBlock V a b =>
        fanBlockMass capacity block (fun v => if v=p then 1 else 0))
  decreases : ∀ (V : Type) [Finite V] (a b : V) (block : AnchoredBlock V a b),
    Nat.card {v : V // block.val v}<Nat.card V
  total : ∀ (V : Type) [Finite V] (capacity : V → Nat) (a b : V),
    populationSum (fun p => predecessorMass capacity a b p)=terminalMass capacity a b

end ReducibleFlow.Statement


namespace ReducibleFlow.Statement
open ReducibleFlow.Formal


open ReducibleFlow.Formal
universe u

/-- Arithmetic syntax for the displayed table recurrences. Prefix sums are
expanded into binary additions, so their arithmetic cost is not hidden. -/
def programSum : List (CachedIntExpr A) → CachedIntExpr A
  | [] => .literal 0
  | first::rest => .add first (programSum rest)
def programPrefix (n : Nat) (term : Nat → CachedIntExpr A) : CachedIntExpr A :=
  programSum ((List.finRange n).map (fun i => term i.val))
abbrev ProgramExpr := CachedIntExpr LabeledTableAddress

/-- One explicit arithmetic expression for each kind of table cell. -/
def programStrong (size : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal 0) (fun previous => Nat.casesOn previous (.literal 1) (fun n =>
    programPrefix (n+2) (fun m =>
      .mul (.mul (.read (.binomial (n+1) m)) (.read (.dyadic (n+1-m))))
        (programPrefix (n+2) (fun k => .read (.markedReachable 1 (n+1-m) m k))))))
def programBlock (size blocks : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal (if blocks=0 then 1 else 0)) (fun n =>
    Nat.casesOn blocks (.literal 0) (fun k => programPrefix (n+1) (fun i =>
      .mul (.mul (.mul (.read (.binomial n i)) (.literal (i+1))) (.read (.strong (i+1))))
        (.read (.blocks (n-i) k)))))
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
def programMarkedReach (a u v k : Nat) : ProgramExpr :=
  if k=0 then .literal (if u=0 ∧ v=0 then 1 else 0) else
    .sub (.mul (.read (.dyadic (a*k))) (.read (.marked u v k)))
      (programPrefix k (fun m => programPrefix (u+1) (fun i => programPrefix (v+1) (fun j =>
        .mul (.mul (.mul (.mul (.read (.binomial u i)) (.read (.binomial v j)))
          (.read (.markedReachable a i j m))) (.read (.dyadic ((u-i)*m))))
          (.read (.marked (u-i) (v-j) (k-m)))))))
def programSource (size : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal 0) (fun n => programPrefix (n+1) (fun k => .read (.reachable 1 n k)))
def programRooted (size : Nat) : ProgramExpr :=
  Nat.casesOn size (.literal 0) (fun n => .mul (.read (.dyadic n)) (.read (.source (n+1))))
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

/-- The finite domain and mass/stage order used by the uniform evaluator. -/
def programWithin (N : Nat) : LabeledTableAddress → Prop
  | .binomial n k | .blocks n k | .acyclic n k => n≤N ∧ k≤N
  | .dyadic e => e≤N*N
  | .strong n | .source n | .rooted n => n≤N
  | .reachable a n k => a≤N ∧ n≤N ∧ k≤N
  | .marked u v k => u+v≤N ∧ k≤N
  | .markedReachable a u v k => a≤N ∧ u+v≤N ∧ k≤N
instance programWithinDecidable (N : Nat) (address : LabeledTableAddress) :
    Decidable (programWithin N address) := by
  cases address <;> unfold programWithin <;> infer_instance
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
/-- Literal sequential execution, starting with zero and storing every cell once. -/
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
def programRun : List LabeledTableAddress → (LabeledTableAddress → Int) → (LabeledTableAddress → Int)
  | [],values => values
  | target::rest,values => programRun rest (programStore values target ((programExpression target).eval values))
def programCache (N : Nat) := programRun (programCells N) (fun _ => 0)
def programmedReach (a n k : Nat) : Nat :=
  (programCache (a+n+k+1) (.reachable a n k)).toNat
def programOperations (N : Nat) : Nat :=
  ((programCells N).map (fun a => (programExpression a).operations)).sum
def programOperandValues {Address : Type u} (values : Address → Int) (expression : CachedIntExpr Address) : List Int :=
  expression.recOn (fun value => [value]) (fun address => [values address])
    (fun first second left right => (first.eval values+second.eval values)::(left++right))
    (fun first second left right => (first.eval values-second.eval values)::(left++right))
    (fun first second left right => (first.eval values*second.eval values)::(left++right))
def programIntermediates : List LabeledTableAddress → (LabeledTableAddress → Int) → List Int
  | [],_ => []
  | target::rest,values => programOperandValues values (programExpression target) ++
      programIntermediates rest (programStore values target ((programExpression target).eval values))
def programBits (N : Nat) := 60*(N+1)*(N+1)+2
/-- Charge each arithmetic tree node, read, literal and store at the uniform
word cost 8 M(bits). This also bounds the value-sensitive bit-cost model. -/
def programBitCharge (M : Nat → Nat) (N : Nat) :=
  (2*programOperations N+2*(programCells N).length)*8*M (programBits N)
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


/-- Equivariant loop/entry bijection and all labeled and unlabeled count identities. -/
theorem identity_package : IdentitySpecification := by sorry
/-- The semantic equivalences are on every finite graph, not just enumerated examples. -/
theorem structural_package : StructuralSpecification := by sorry
/-- Sharp edge bound and the independent doubled-tree equality witnesses. -/
theorem edge_package : EdgeSpecification := by sorry
/-- Terminal degrees and their exact factorial count. The weighted second-moment
recurrence is a separate remaining package. -/
theorem terminal_package : TerminalSpecification := by sorry
/-- One common reachable table supplies the rooted, source and endpoint counts. -/
theorem executable_labeled_package : ProgramSpecification ∧
    ∃ T F, SinkSpecification programmedReach T ∧ ExitSpecification programmedReach F := by sorry
/-- Both modes of source-SCC header election have the stated two-colour recurrence. -/
theorem election_package (mode : ElectionMode) : ∃ B D, ElectionSpecification mode B D := by sorry
/-- Moments, inversion, total mass, endpoint moments and the no-single-header theorem. -/
theorem moment_package : MomentSpecification := by sorry
/-- Unique all-root species solution, with its physical graph coefficients. -/
theorem series_package : ∃ tau marked blockSeries, SeriesSpecification tau marked blockSeries ∧
    (∀ n, blockSeries n=mkRat (blocks n : Int) n.factorial) ∧
    (∀ n, mkRat (everywhere (n+1) : Int) n.factorial=sCompose flatCoefficients blockSeries n) ∧
    (∀ t p c, SeriesSpecification t p c → t=tau ∧ p=marked ∧ c=blockSeries) := by sorry

theorem mass_package : MassSpecification := by sorry

theorem protected_package : ProtectedSpecification := by sorry

theorem geometry_package : GeometrySpecification := by sorry

theorem uee_package : ueeRooted=rootedUEEOperator ueeRooted ∧
    ueeUnrooted=unrootedUEEOperator ueeRooted ∧
    ∀ a b : RationalSeries, a=rootedUEEOperator a → b=unrootedUEEOperator a → a=ueeRooted ∧ b=ueeUnrooted := by sorry

theorem fan_package : FanSpecification := by sorry


theorem uee_isomorphism (V : Type) (first second : {E : V → V → Prop // Loopless E ∧ ElectionOriginalUniqueEntryEdge E}) :
    (ueeSetoid V).r first second ↔ Nonempty (GraphIso first.val second.val) := by sorry
theorem quotient_zero (den num : RationalSeries) : sQuotient den num 0=num 0 := by sorry
theorem quotient_succ (den num : RationalSeries) (n : Nat) : sQuotient den num (n+1)=
    num (n+1)-((List.finRange (n+1)).map (fun i => den (i.val+1)*sQuotient den num (n-i.val))).sum := by sorry
theorem log_zero (content : RationalSeries) : sLog content 0=0 := by sorry
theorem log_succ (content : RationalSeries) (n : Nat) : sLog content (n+1)=
    content (n+1)-mkRat 1 (n+1)*((List.finRange n).map (fun i =>
      (i.val+1 : Nat)*sLog content (i.val+1)*content (n-i.val))).sum := by sorry
end ReducibleFlow.Statement
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
theorem publication_return_internal (E : V → V → Prop) (S : V → Prop) (b a d : {w // S w}) :
    returnRelation E S b (some a) (some d) ↔ E a.val d.val := by sorry
theorem publication_return_exit (E : V → V → Prop) (S : V → Prop) (b a : {w // S w}) :
    returnRelation E S b (some a) none ↔ ∃ w, ¬S w ∧ E a.val w := by sorry
theorem publication_return_entry (E : V → V → Prop) (S : V → Prop) (b d : {w // S w}) :
    returnRelation E S b none (some d) ↔ d=b := by sorry
theorem publication_return_none (E : V → V → Prop) (S : V → Prop) (b : {w // S w}) :
    ¬returnRelation E S b none none := by sorry
theorem block_vertex_none {S : V → Prop} {a : V} : blockVertex S a=none ↔ S a := by sorry
theorem block_vertex_some (S : V → Prop) (a : {w // ¬S w}) : blockVertex S a.val=some a := by sorry
theorem publication_merge_relation (R : Setoid V) (p v x y : V) :
    (mergePartition R p v).r x y ↔ MergeRelation R p v x y := by sorry
theorem publication_discrete_relation (x y : V) : (discretePartition V).r x y ↔ x=y := by sorry
end ReducibleFlow.Formal
