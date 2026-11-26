module
public import OrdinaryPrimitivePackages
public import BareEveryElectionPackages

/-! Independent meanings for the two producer ports shared by the linked
entries. These are total, unique specifications, not supplied count oracles.
The concrete six-table and eleven-class arithmetic programs remain unchanged.
Their defining constructions are retained in their own registry subjects. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Every period and word, including all nonpositive-word boundaries. -/
def OrdinaryComponentPort (candidate : Nat → List Nat → Int) : Prop :=
  ∀ period word, candidate period word = electionOrdinaryPrimitive period word

theorem ordinary_component_port_native : OrdinaryComponentPort cOrdinaryPrimitive :=
  c_ordinary_primitive_exact

theorem ordinary_component_port_unique (candidate : Nat → List Nat → Int)
    (specified : OrdinaryComponentPort candidate) : candidate = cOrdinaryPrimitive := by
  funext period word
  exact (specified period word).trans (c_ordinary_primitive_exact period word).symm

/-- An exact integer rational, fixed by the actual all-root graph census.
Both numerator and denominator are constrained; no rational value is free. -/
def EveryRootFractionPort (candidate : List Nat → Rat) : Prop :=
  ∀ word, (candidate word).num = electionValidPrimitive .every word ∧
    (candidate word).den = 1

theorem every_root_fraction_port_native : EveryRootFractionPort bareEveryWordFraction := by
  intro word
  exact ⟨bare_every_election_package.primitive word,
    bare_every_election_package.integral word⟩

theorem every_root_fraction_port_unique (candidate : List Nat → Rat)
    (specified : EveryRootFractionPort candidate) : candidate = bareEveryWordFraction := by
  funext word
  apply Rat.ext
  · exact (specified word).1.trans (every_root_fraction_port_native word).1.symm
  · exact (specified word).2.trans (every_root_fraction_port_native word).2.symm

end ReducibleFlow.Statement
