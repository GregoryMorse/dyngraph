module
public import WeightedModels

@[expose] public section
noncomputable section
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
