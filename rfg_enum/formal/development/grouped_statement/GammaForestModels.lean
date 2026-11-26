module
public import WeightedPackages

/-! Mathematical equivariant inverse-contraction kernels. Parent functions,
root/retained choices and set partitions replace source dictionary machinery.
No Bareiss step, Counter update or fixed-digraph scan occurs on the right-hand
side of the inverse recurrence below.
-/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
open scoped BigOperators

/-- Current orbit length together with its return-map payload cycle lengths. -/
abbrev GammaNode := Nat × List Nat

/-- Exact equivariant parent-phase and nonempty arc-subset weight. -/
def gammaParentWeight (parent : GammaNode) (childPeriod : Nat) : Nat :=
  if childPeriod % parent.fst = 0 then
    parent.fst * (2 ^ (parent.snd.map (fun d => Nat.gcd d (childPeriod / parent.fst))).sum - 1)
  else 0

/-- An outward rooted tree, specified independently by its parent function.
Every nonroot's parent must belong to the allowed set. -/
abbrev GammaTree (V : Type) (root : V) (allowed : V → Prop) :=
  {parent : V → V // parent root = root ∧
    Acyclic (fun a b => b ≠ root ∧ a = parent b) ∧
    Flow (fun a b => b ≠ root ∧ a = parent b) root ∧
    ∀ child, child ≠ root → allowed (parent child)}

/-- Product of the full two-endpoint weights, once for every nonroot edge. -/
def gammaTreeWeight {V : Type} [Finite V] (nodes : V → GammaNode)
    (root : V) (parent : V → V) : Nat :=
  populationProduct (fun child : {v : V // v ≠ root} =>
    gammaParentWeight (nodes (parent child.val)) (nodes child.val).fst)

/-- The complete allowed-tree kernel; the singleton tree has empty product one. -/
def gammaTreeSum {V : Type} [Finite V] (nodes : V → GammaNode)
    (root : V) (allowed : V → Prop) : Nat :=
  populationSum (fun tree : GammaTree V root allowed => gammaTreeWeight nodes root tree.val)

/-- A distinguished root occurrence and independent retained bits at the other nodes. -/
abbrev GammaChoice (V : Type) := (root : V) × ({v : V // v ≠ root} → Prop)

theorem gamma_choice_finite (V : Type) [Finite V] : Finite (GammaChoice V) := by
  classical
  let listing := electionT2PhysicalRootRetainedChoiceListing (ordinaryListing V)
  letI : Fintype (GammaChoice V) := Fintype.ofList listing.elements listing.complete
  infer_instance

attribute [local instance] gamma_choice_finite

/-- The excluded set never contains the distinguished root. -/
def gammaExcluded {V : Type} (choice : GammaChoice V) (v : V) : Prop :=
  ∃ w : {v : V // v ≠ choice.fst}, w.val = v ∧ ¬ choice.snd w

/-- Signed block weight: excluded-orbit parity, all tree phases and independent returns. -/
def gammaBlockCoefficient {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (choice : GammaChoice V) : Int :=
  (-1 : Int) ^ Nat.card {v : {v : V // v ≠ choice.fst} // ¬ choice.snd v} *
    (gammaTreeSum nodes choice.fst (fun v => ¬ gammaExcluded choice v) : Int) *
      (2 ^ ((electionT2PhysicalChoiceRetainedWord vertices nodes choice).map
        (fun node => node.snd.length)).sum : Nat)

/-- Sum over independent root/retained choices in every actual partition block.
The returned keys contain scaled retained payloads, not merely their sizes.
The observer can depend jointly on every returned key. -/
def gammaPartitionCensus {V : Type} [Finite V] (vertices : FiniteListing V)
    (nodes : V → GammaNode) (partition : Setoid V) (observe : List GammaNode → Int) : Int :=
  populationSum (fun choices : (block : Quotient partition) → GammaChoice (PartitionBlock partition block) =>
    populationProduct (fun block : Quotient partition =>
      gammaBlockCoefficient (partitionBlockListing vertices partition block)
        (fun v => nodes v.val) (choices block)) *
      observe ((quotientListing vertices partition).elements.map (fun block =>
        electionT2PhysicalChoiceReturnedKey (partitionBlockListing vertices partition block)
          (fun v => nodes v.val) (choices block))))

/-- The closed all-selected cycle term; mixed periods have weight zero. -/
def gammaCycleTerm {V : Type} [Finite V] (vertices : FiniteListing V)
    (action : LabelIso V V) (base : V) (gamma : PermutationOrbit action → List Nat) : Int :=
  if 2 ≤ Nat.card V ∧ (∀ orbit, finiteOrbitPeriod vertices action orbit =
      finiteOrbitPeriod vertices action (permutationOrbitOf action base)) then
    (electionAVBlockPhi (finiteOrbitPeriod vertices action (permutationOrbitOf action base)) *
      (Nat.card (PermutationOrbit action) - 1).factorial *
      (finiteOrbitPeriod vertices action (permutationOrbitOf action base)) ^
        (Nat.card (PermutationOrbit action) - 1) *
      ((permutationOrbitListing vertices action).elements.map (fun orbit => 2 ^ (gamma orbit).length - 1)).prod : Nat)
  else 0

/-- Every finite bijection is determined by its two function fields. -/
theorem gamma_label_iso_finite (V : Type) [Finite V] : Finite (LabelIso V V) := by
  apply Finite.of_injective (fun e : LabelIso V V => (e.forward, e.backward))
  intro a b same
  cases a with | mk af ab al ar =>
    cases b with | mk bf bb bl br =>
      obtain ⟨first, second⟩ := Prod.mk.inj same
      cases first
      cases second
      rfl

attribute [local instance] gamma_label_iso_finite

/-- Ordinary finite Leibniz determinant. The sign is the cofactor parity of
the permutation word in the displayed row order, not a determinant oracle. -/
def gammaDeterminant {V : Type} [Finite V] (vertices : FiniteListing V)
    (matrix : V → V → Int) : Int :=
  populationSum (fun permutation : LabelIso V V =>
    electionT2PermutationWordSign vertices.elements (vertices.elements.map permutation.forward) *
      populationProduct (fun row : V => matrix row (permutation.forward row)))

end ReducibleFlow.Statement
