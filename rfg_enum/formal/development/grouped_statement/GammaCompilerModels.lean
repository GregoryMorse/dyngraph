module
public import GammaBoundaryPackages

/-! A closed numeric Gamma producer. Its only recursion is on strictly
shorter orbit words; no physical graph census is an arithmetic operand. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

/-- Positive periods and positive nonempty payloads. Repeated occurrences
are distinct, and neither sortedness nor distinct keys is required. -/
def GammaWordValid (word : List GammaNode) : Prop :=
  ∀ node ∈ word, 0 < node.fst ∧ node.snd ≠ [] ∧ ∀ d ∈ node.snd, 0 < d

/-- Only strictly shorter words can be supplied to one program step. -/
abbrev GammaEarlier (word : List GammaNode) :=
  (next : List GammaNode) → next.length < word.length → Int

/-- Actual finite cycle carrier, literal all-selected term and complete
strict-partition substitution. Empty and singleton carriers are explicit;
the bounded lookup is zero outside its proved strictly smaller domain. -/
def gammaCompilerStep (word : List GammaNode) (previous : GammaEarlier word) : Int :=
  if positive : ∀ i : Fin word.length, 0 < (word[i.val]).fst then
    let sizes := fun i : Fin word.length => (word[i.val]).fst
    let vertices := cyclicAtlasVertexListing (finListing word.length) sizes
    let action := cyclicAtlasPermutation sizes positive
    let payload := fun orbit => (word[((cyclicAtlasOrbitIndexLabels sizes positive).forward orbit).val]).snd
    match vertices.elements with
    | [] => 0
    | base :: rest => if rest = [] then 1 else
      (-1 : Int) ^ (Nat.card (PermutationOrbit action) + 1) * gammaPhysicalCycle action base payload +
        gammaInverseSum (permutationOrbitListing vertices action)
          (fun orbit => (gammaPeriod action orbit, payload orbit))
          (fun next => if smaller : next.length < word.length then previous next smaller else 0)
  else 0

/-- One all-orders program, not a family of supplied counts or algorithms. -/
def gammaCompiler (word : List GammaNode) : Int :=
  gammaCompilerStep word (fun next smaller => gammaCompiler next)
termination_by word.length
decreasing_by omega

/-- The compiled some-root source primitive uses unit-payload initial
states. Nonpositive input words have the same explicit zero extension. -/
def compiledSomePrimitive (word : List Nat) : Int :=
  if ∀ d ∈ word, 0 < d then gammaCompiler (electionT2EqInitial word) else 0

end ReducibleFlow.Statement
