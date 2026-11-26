module
public import ElevenBareUnpointedModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- The multiplicity of a cycle length is the number of actual permutation
orbits with that many vertices. Neither a listing order nor an orbit-count
answer is supplied to the definition. -/
def cardinalCycleInventory {V : Type} (action : LabelIso V V) (length : Nat) : Nat :=
  Nat.card {orbit : PermutationOrbit action //
    Nat.card (OrbitVertexFiber action orbit)=length}

/-- A physical cycle-type assertion for every finite carrier and action.
The only hypothesis identifies the actual cycle inventory with the displayed
profile. The carrier's finiteness is a proposition, not a counting oracle. -/
def CardinalInventoryLaw
    (claim : {V : Type} → LabelIso V V → NumericCycleProfile → Prop) : Prop :=
  ∀ (V : Type) [Finite V] (action : LabelIso V V) (profile : NumericCycleProfile),
    cardinalCycleInventory action=profile.multiplicity → claim action profile

end ReducibleFlow.Statement
