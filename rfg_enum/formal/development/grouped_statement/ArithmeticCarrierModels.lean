module
public import StructuralDataPackages

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u w

/-- Only the data projections of proof-bearing carriers are specified;
proof irrelevance determines the rest. No graph counts are supplied. -/
structure ArithmeticCarrierSpecification : Prop where
  fin : ∀ n, (finListing n).elements = List.finRange n
  orbit : ∀ {V : Type u} (g : LabelIso V V), (permutationOrbitSetoid g).r = SamePermutationOrbit g
  scc : ∀ {V : Type u} (E : V → V → Prop), (sccSetoid E).r = SameSCC E
  sigma : ∀ {A : Type u} {B : A → Type w} (first : FiniteListing A) (second : ∀ a, FiniteListing (B a)),
    (sigmaListing first second).elements = listSigma first.elements (fun a => (second a).elements)
  plain : ∀ {V : Type u} (family : (V → V → Prop) → Prop),
    (graphFamilyPlainSetoid family).r = fun a b => Nonempty (GraphIso a.val b.val)

abbrev PlainFamilySetoidValue := {V : Type u} →
  (family : (V → V → Prop) → Prop) → Setoid {E // family E}

def PlainFamilySetoidOutput (candidate : PlainFamilySetoidValue.{u}) : Prop :=
  ∀ {V : Type u} (family : (V → V → Prop) → Prop),
    (candidate family).r = fun a b => Nonempty (GraphIso a.val b.val)

end ReducibleFlow.Statement
