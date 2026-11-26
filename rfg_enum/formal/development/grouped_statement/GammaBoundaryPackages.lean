module
public import GammaPhysicalPackages

/-! Exact boundary and unit-payload interpretation of the Gamma census. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem gamma_unit_crossing {V : Type} (action : LabelIso V V)
    (graph : GammaFixedGraph action) (orbit : PermutationOrbit (action.product action)) :
    gammaCrossingFactor action (fun _ => [1]) graph orbit = 1 := by
  unfold gammaCrossingFactor
  simp only [List.map_singleton, List.sum_singleton, Nat.gcd_one_left]
  simp

theorem gamma_unit_census {V : Type} [Finite V] (action : LabelIso V V) :
    gammaPhysicalCensus action (fun _ => [1]) = (Nat.card (GammaFixedGraph action) : Int) := by
  unfold gammaPhysicalCensus
  simp only [gamma_unit_crossing]
  simp [populationProduct, populationSum, Fintype.card_eq_nat_card]

theorem gamma_empty_census (action : LabelIso (Fin 0) (Fin 0))
    (gamma : PermutationOrbit action → List Nat) : gammaPhysicalCensus action gamma = 0 := by
  letI : IsEmpty (GammaFixedGraph action) := ⟨fun graph =>
    Fin.elim0 (Classical.choose graph.val.property)⟩
  simp [gammaPhysicalCensus, populationSum]

def gamma_subsingleton_fixed_graph {V : Type} [Subsingleton V] (base : V)
    (action : LabelIso V V) : Unique (GammaFixedGraph action) := by
  let empty : GammaFixedGraph action :=
    ⟨⟨⟨fun _ _ => False,
      ⟨fun a b => (Subsingleton.elim a b) ▸ Reach.refl, fun _ edge => edge⟩⟩,
      ⟨base, T1T2Collapse.terminal (fun v => Subsingleton.elim v base) (fun _ _ edge => edge)⟩⟩,
      fun _ _ => Iff.rfl⟩
  refine ⟨⟨empty⟩, fun graph => ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext a b
  apply propext
  constructor
  · intro edge
    exact graph.val.val.property.2 a ((Subsingleton.elim b a) ▸ edge)
  · exact False.elim

theorem gamma_singleton_census {V : Type} [Finite V] [Subsingleton V] (base : V)
    (action : LabelIso V V) (gamma : PermutationOrbit action → List Nat) :
    gammaPhysicalCensus action gamma = 1 := by
  letI := gamma_subsingleton_fixed_graph base action
  have factor : ∀ (graph : GammaFixedGraph action) (orbit : PermutationOrbit (action.product action)),
      gammaCrossingFactor action gamma graph orbit = 1 := by
    intro graph orbit
    unfold gammaCrossingFactor
    rw [ite_eq_left (Subsingleton.elim _ _)]
  unfold gammaPhysicalCensus
  simp only [factor]
  simp [populationProduct, populationSum]

#print axioms gamma_unit_census
#print axioms gamma_singleton_census
end ReducibleFlow.Statement
