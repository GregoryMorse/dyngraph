module
/- Terminal physical exit choices, without sparse-list state. -/
public import DenseHistogramTransferModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open Classical

/-- Complete output histogram for a class whose selected vertices take
their exit. The stored shot flag is unchanged and no new shot is emitted.
The output degree may be one greater than the input degree cap. -/
def denseEscapeSplit (entry : (Nat×Bool)×Nat) (picked : Nat) : DensePopulation :=
  (fun tag => (if entry.fst=tag then entry.snd-picked else 0)+
    (if (entry.fst.fst+1,entry.fst.snd)=tag then picked else 0),0)

/-- Every physical vertex chooses its exit independently, with binomial
weight. A zero-degree vertex must exit, so all smaller picks have zero
weight. Impossible rows remain harmless even for arbitrary observations. -/
def denseEscapeMass (entry : (Nat×Bool)×Nat) (observe : DensePopulation → Int) : Int :=
  populationSum (fun picked : Fin (entry.snd+1) =>
    ((if entry.fst.fst=0 ∧ picked.val≠entry.snd then 0 else entry.snd.choose picked.val : Nat) : Int)*
      observe (denseEscapeSplit entry picked.val))

/-- Joint terminal escape histogram of independent physical classes. -/
def denseEscapeFold : List ((Nat×Bool)×Nat) → (DensePopulation → Int) → Int
  | [],observe => observe densePopulationZero
  | entry::rest,observe => denseEscapeMass entry (fun output =>
      denseEscapeFold rest (fun tail => observe (densePopulationAdd output tail)))

/-- All old degree/shot bins, with unrestricted natural populations. -/
def denseEscapeOutgoingMass (cap : Nat) (histogram : (Nat×Bool) → Nat)
    (observe : DensePopulation → Int) : Int :=
  denseEscapeFold ((denseDegreeTags cap).map (fun tag => (tag,histogram tag))) observe

/-- The freshly placed previous cohort has degree zero and must exit.
Keep it separate from older zero-degree bins; no duplicate-tag assumption
or unproved Vandermonde merge is needed. -/
def denseTerminalEscapeMass (cap previous : Nat) (older : (Nat×Bool) → Nat)
    (observe : DensePopulation → Int) : Int :=
  denseEscapeOutgoingMass cap older (fun tail =>
    observe (densePopulationAdd (denseEscapeSplit ((0,false),previous) previous) tail))

end ReducibleFlow.Statement
