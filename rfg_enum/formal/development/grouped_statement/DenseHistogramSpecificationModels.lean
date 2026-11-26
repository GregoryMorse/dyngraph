module
/- Full refined-transfer contract on the exact histogram state quotient. -/
public import DenseHistogramRecurrenceModels
public import RefinedTransferModels

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u

/-- All four original obligations: closed recurrence, adequate-fuel
stability, arbitrary valid-smaller continuation dependence, and exact full
physical root counts. The state domain is the exact histogram quotient,
not just initial states, selected histograms or count marginals. -/
structure DenseHistogramSpecification : Prop where
  recurrence : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) → ∀ width (cache : DenseRefinedCache C)
    (valid : DenseRefinedValid cones focus width cache) key histogram,
    denseRefinedValue cones focus width cache key histogram=denseTerminalValue cones width cache key histogram+
      denseRefinedStep cones focus width cache (denseRefinedValue cones focus width) key histogram
  fuel : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C),
    Acyclic (fun a b => focus a=some b) → ∀ width fuel (cache : DenseRefinedCache C)
    (valid : DenseRefinedValid cones focus width cache) key histogram,
    denseRefinedRemaining cones width cache≤fuel →
      denseRefinedFuel cones focus width fuel cache key histogram=denseRefinedValue cones focus width cache key histogram
  smaller : ∀ {C : Type u} [DecidableEq C] (cones : FiniteListing C) (focus : C → Option C) width
    (cache : DenseRefinedCache C) (valid : DenseRefinedValid cones focus width cache)
    (first second : DenseRefinedLookup C),
    (∀ child (childValid : DenseRefinedValid cones focus width child),
      denseRefinedRemaining cones width child<denseRefinedRemaining cones width cache →
      ∀ key histogram, first child key histogram=second child key histogram) →
    ∀ key histogram, denseRefinedStep cones focus width cache first key histogram=
      denseRefinedStep cones focus width cache second key histogram
  root : ∀ {C : Type u} {F : Type} [DecidableEq C] (cones : FiniteListing C) (frees : FiniteListing F)
    (forest : RootedFocusForest C) (allowed : C → Prop) (ret : Option F) key histogram,
    denseRefinedRootValue cones frees forest allowed ret key histogram=
      layerAssemblyMass cones frees forest allowed ret (refinedGraphWeight cones frees ret key histogram)

end ReducibleFlow.Statement
