module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
/-!
# Grouped mathematical counting interfaces (development fragment)
Only canonical Mathlib is imported. The finite graph populations, reductions,
recurrences and boundary conditions are explicit. This fragment does not yet
cover the complete paper; GROUPED_PACKAGE_PLAN.json records the remaining scope.
-/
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

/-- The simultaneous labeled recurrence, with ordinary sums and binomials.
The five intermediate tables are existentially quantified, not count oracles:
their boundaries, arithmetic recurrences and actual graph counts are explicit. -/
structure LabeledSpecification
    (B D : Nat → Nat → Nat) (A : Nat → Nat → Nat → Nat)
    (G : Nat → Nat → Nat → Int) (H : Nat → Nat → Nat → Nat → Int) : Prop where
  blockEmpty : ∀ k, B 0 k = if k = 0 then 1 else 0
  blockZero : ∀ n, B (n+1) 0 = 0
  blockStep : ∀ n k, B (n+1) (k+1) = ∑ i ∈ Finset.range (n+1),
    n.choose i * (i+1) * strongRoot (i+1) * B (n-i) k
  dagZero : ∀ n, (D n 0 : Int) = if n = 0 then 1 else 0
  dagAbove : ∀ n k, n < k → D n k = 0
  dagStep : ∀ n k, 0 < k → k ≤ n → (D n k : Int) =
    ∑ j ∈ Finset.range k, (-1 : Int)^(j+2) * ∑ i ∈ Finset.range (n-k+1),
      (n.choose (j+1+i) : Int) * B (j+1+i) (j+1) *
        (2^((j+1+i)*(k-(j+1))) : Nat) * D (n-(j+1+i)) (k-(j+1))
  reachZero : ∀ a n, (A a n 0 : Int) = if n = 0 then 1 else 0
  reachStep : ∀ a n k, (A a n k : Int) = (2^(a*k) : Nat) * (D n k : Int) -
    ∑ m ∈ Finset.range k, ∑ s ∈ Finset.range (n+1),
      (n.choose s : Int) * A a s m * (2^((n-s)*m) : Nat) * D (n-s) (k-m)
  marked : ∀ u v k, G u v k = ∑ m ∈ Finset.range (k+1), (-1 : Int)^m *
    (D u (k-m) : Int) * B v m * (2^(u*m) : Nat)
  markedReachZero : ∀ a u v, H a u v 0 = if u = 0 ∧ v = 0 then 1 else 0
  markedReachStep : ∀ a u v k, H a u v k = (2^(a*k) : Nat) * G u v k -
    ∑ m ∈ Finset.range k, ∑ i ∈ Finset.range (u+1), ∑ j ∈ Finset.range (v+1),
      (u.choose i : Int) * v.choose j * H a i j m * (2^((u-i)*m) : Nat) * G (u-i) (v-j) (k-m)
  sourceCount : ∀ n (h : Fin n), (source n h : Int) = ∑ k ∈ Finset.range n, (A 1 (n-1) k : Int)
  rootedCount : ∀ n (h : Fin n), (rooted n h : Int) = ∑ m ∈ Finset.range n,
    ((n-1).choose m : Int) * (strongRoot (m+1) : Int) *
      ∑ k ∈ Finset.range (n-(m+1)+1), (A (m+1) (n-(m+1)) k : Int)
  rootSeed : strongRoot 1 = 1
  strongCount : ∀ n, 0 < n → (strongRoot (n+1) : Int) = ∑ m ∈ Finset.range (n+1),
    (n.choose m : Int) * (2^(n-m) : Nat) * ∑ k ∈ Finset.range (n+1), H 1 (n-m) m k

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
theorem labeled_package : ∃ B D A G H T F,
    LabeledSpecification B D A G H ∧ SinkSpecification A T ∧ ExitSpecification A F := by sorry
/-- Both modes of source-SCC header election have the stated two-colour recurrence. -/
theorem election_package (mode : ElectionMode) : ∃ B D, ElectionSpecification mode B D := by sorry
/-- Moments, inversion, total mass, endpoint moments and the no-single-header theorem. -/
theorem moment_package : MomentSpecification := by sorry
/-- Unique all-root species solution, with its physical graph coefficients. -/
theorem series_package : ∃ tau marked blockSeries, SeriesSpecification tau marked blockSeries ∧
    (∀ n, blockSeries n=mkRat (blocks n : Int) n.factorial) ∧
    (∀ n, mkRat (everywhere (n+1) : Int) n.factorial=sCompose flatCoefficients blockSeries n) ∧
    (∀ t p c, SeriesSpecification t p c → t=tau ∧ p=marked ∧ c=blockSeries) := by sorry
end ReducibleFlow.Statement
