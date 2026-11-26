module
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Sum
public import Solution

@[expose] public section
noncomputable section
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

end ReducibleFlow.Statement
