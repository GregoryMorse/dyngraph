module
public import PublicationStructurePackages

/-! Complete, independent data specifications for proof-bearing records.
Listing elements, setoid relations and bijection forward maps determine the
entire record, since its other certificates are proofs (and an inverse map
is uniquely determined). No graph count or supplied counting algorithm is
introduced by these ports. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u w

def FinListingOutput (candidate : (n : Nat) → FiniteListing (Fin n)) : Prop :=
  ∀ n, (candidate n).elements = List.finRange n

abbrev OrbitSetoidValue := {V : Type u} → LabelIso V V → Setoid V

def OrbitSetoidOutput (candidate : OrbitSetoidValue.{u}) : Prop :=
  ∀ {V : Type u} (action : LabelIso V V), (candidate action).r = SamePermutationOrbit action

abbrev OptionLabelsValue := {V : Type u} → {W : Type w} →
  LabelIso V W → LabelIso (Option V) (Option W)

def OptionLabelsOutput (candidate : OptionLabelsValue.{u,w}) : Prop :=
  ∀ {V : Type u} {W : Type w} (labels : LabelIso V W),
    (candidate labels).forward = Option.map labels.forward

abbrev RootedSetoidValue := {V : Type u} → (root : V) →
  (P : (V → V → Prop) → Prop) → Setoid {E // P E}

def RootedSetoidOutput (candidate : RootedSetoidValue.{u}) : Prop :=
  ∀ {V : Type u} (root : V) (P : (V → V → Prop) → Prop),
    (candidate root P).r = fun a b => RootedIsomorphic root a.val b.val

abbrev SCCSetoidValue := {V : Type u} → (V → V → Prop) → Setoid V

def SCCSetoidOutput (candidate : SCCSetoidValue.{u}) : Prop :=
  ∀ {V : Type u} (E : V → V → Prop), (candidate E).r = SameSCC E

abbrev SigmaListingValue := {A : Type u} → {B : A → Type w} →
  (first : FiniteListing A) → ((a : A) → FiniteListing (B a)) → FiniteListing (Sigma B)

def SigmaListingOutput (candidate : SigmaListingValue.{u,w}) : Prop :=
  ∀ {A : Type u} {B : A → Type w} (first : FiniteListing A) (second : (a : A) → FiniteListing (B a)),
    (candidate first second).elements = listSigma first.elements (fun a => (second a).elements)

abbrev PoleLabelsValue := {V : Type} → LabelIso V V → LabelIso (Sum (Fin 2) V) (Sum (Fin 2) V)

def PoleLabelsOutput (candidate : PoleLabelsValue) : Prop :=
  ∀ {V : Type} (action : LabelIso V V), (candidate action).forward = Sum.map id action.forward

abbrev UEESetoidValue := (V : Type) →
  Setoid {E : V → V → Prop // Loopless E ∧ ElectionOriginalUniqueEntryEdge E}

def UEESetoidOutput (candidate : UEESetoidValue) : Prop :=
  ∀ V, (candidate V).r = fun a b => Nonempty (GraphIso a.val b.val)

/-- Explicit registry constraints; the auxiliary predicate definitions and
their complete uniqueness proofs stay in the supporting audit. -/
structure StructuralDataSpecification : Prop where
  fin : ∀ n, (finListing n).elements = List.finRange n
  orbit : ∀ {V : Type u} (action : LabelIso V V),
    (permutationOrbitSetoid action).r = SamePermutationOrbit action
  option : ∀ {V : Type u} {W : Type w} (labels : LabelIso V W),
    (protectedOptionLabels labels).forward = Option.map labels.forward
  rooted : ∀ {V : Type u} (root : V) (P : (V → V → Prop) → Prop),
    (rootedFamilySetoid root P).r = fun a b => RootedIsomorphic root a.val b.val
  scc : ∀ {V : Type u} (E : V → V → Prop), (sccSetoid E).r = SameSCC E
  sigma : ∀ {A : Type u} {B : A → Type w} (first : FiniteListing A) (second : (a : A) → FiniteListing (B a)),
    (sigmaListing first second).elements = listSigma first.elements (fun a => (second a).elements)
  pole : ∀ {V : Type} (action : LabelIso V V), (barePoleAction action).forward = Sum.map id action.forward
  uee : ∀ V, (ueeSetoid V).r = fun a b => Nonempty (GraphIso a.val b.val)

end ReducibleFlow.Statement
