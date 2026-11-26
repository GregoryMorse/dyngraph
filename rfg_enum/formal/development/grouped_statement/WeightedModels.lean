module
public import PopulationSums
public import CountingModels

@[expose] public section
noncomputable section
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
