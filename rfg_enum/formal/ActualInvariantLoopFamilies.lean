module
public import InvariantLoopFactors
public import RootedPointedEnumeration

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def noInvariantLoopsForbidden (permutation : LabelIso V V) : InvariantPredicate permutation :=
  ⟨fun _ => False, fun _ => Iff.rfl⟩

def fixedLoopForbidden (permutation : LabelIso V V) (root : V)
    (fixed : permutation.forward root = root) : InvariantPredicate permutation :=
  ⟨fun v => v = root, fun v => by
    constructor
    · intro same
      subst v
      exact fixed
    · intro same
      exact label_iso_injective permutation (same.trans fixed.symm)⟩

def twoFixedLoopsForbidden (permutation : LabelIso V V) (root exit : V)
    (rootFixed : permutation.forward root = root)
    (exitFixed : permutation.forward exit = exit) : InvariantPredicate permutation :=
  ⟨fun v => v = root ∨ v = exit, fun v =>
    or_congr ((fixedLoopForbidden permutation root rootFixed).property v)
      ((fixedLoopForbidden permutation exit exitFixed).property v)⟩

theorem invariant_loop_rooted_exit_property (vertices : FiniteListing V) (root exit : V)
    (edges : V → V → Prop) :
    RootedExit root exit edges ↔ RootedExit root exit (withoutLoops edges) := by
  constructor
  · intro graph
    exact ⟨(rooted_withoutLoops_iff vertices.elements vertices.complete root edges).mp graph.1,
      fun v => reach_withoutLoops.mpr (graph.2 v)⟩
  · intro graph
    exact ⟨(rooted_withoutLoops_iff vertices.elements vertices.complete root edges).mpr graph.1,
      fun v => reach_withoutLoops.mp (graph.2 v)⟩

theorem invariant_loop_strong_rooted_property (vertices : FiniteListing V) (root : V)
    (edges : V → V → Prop) :
    (Strong edges ∧ RootedReducible root edges) ↔
      (Strong (withoutLoops edges) ∧ RootedReducible root (withoutLoops edges)) := by
  exact and_congr strong_withoutLoops.symm
    (rooted_withoutLoops_iff vertices.elements vertices.complete root edges)

theorem actual_invariant_reducible_loop_factor (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root : V) :
    (rootedGraphInvariantListing vertices (RootedReducible root) permutation).elements.length =
      (rootedGraphInvariantListing vertices
        (fun edges => Loopless edges ∧ RootedReducible root edges) permutation).elements.length *
      2 ^ (quotientListing (allowedLoopListing vertices
        (noInvariantLoopsForbidden permutation).val)
        (permutationOrbitSetoid (allowedInvariantLoopPermutation permutation
          (noInvariantLoopsForbidden permutation)))).elements.length := by
  apply invariant_loop_property_factor
  intro edges
  constructor
  · intro graph
    exact ⟨(rooted_withoutLoops_iff vertices.elements vertices.complete root edges).mp graph,
      fun _ empty => False.elim empty⟩
  · intro graph
    exact (rooted_withoutLoops_iff vertices.elements vertices.complete root edges).mpr graph.1

theorem actual_invariant_source_loop_factor (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root : V) (fixed : permutation.forward root = root) :
    (rootedGraphInvariantListing vertices (RootedSource root) permutation).elements.length =
      (rootedGraphInvariantListing vertices
        (fun edges => Loopless edges ∧ RootedSource root edges) permutation).elements.length *
      2 ^ (quotientListing (allowedLoopListing vertices (fixedLoopForbidden permutation root fixed).val)
        (permutationOrbitSetoid (allowedInvariantLoopPermutation permutation
          (fixedLoopForbidden permutation root fixed)))).elements.length :=
  invariant_loop_property_factor vertices permutation (RootedSource root)
    (fixedLoopForbidden permutation root fixed)
    (source_loop_invariance vertices.elements vertices.complete root)

theorem actual_invariant_strong_rooted_loop_factor (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root : V) :
    (rootedGraphInvariantListing vertices
      (fun edges => Strong edges ∧ RootedReducible root edges) permutation).elements.length =
      (rootedGraphInvariantListing vertices
        (fun edges => Loopless edges ∧ Strong edges ∧ RootedReducible root edges) permutation).elements.length *
      2 ^ (quotientListing (allowedLoopListing vertices
        (noInvariantLoopsForbidden permutation).val)
        (permutationOrbitSetoid (allowedInvariantLoopPermutation permutation
          (noInvariantLoopsForbidden permutation)))).elements.length := by
  apply invariant_loop_property_factor
  intro edges
  constructor
  · intro graph
    exact ⟨(invariant_loop_strong_rooted_property vertices root edges).mp graph,
      fun _ empty => False.elim empty⟩
  · intro graph
    exact (invariant_loop_strong_rooted_property vertices root edges).mpr graph.1

theorem actual_invariant_rooted_exit_loop_factor (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root exit : V) :
    (rootedGraphInvariantListing vertices (RootedExit root exit) permutation).elements.length =
      (rootedGraphInvariantListing vertices
        (fun edges => Loopless edges ∧ RootedExit root exit edges) permutation).elements.length *
      2 ^ (quotientListing (allowedLoopListing vertices
        (noInvariantLoopsForbidden permutation).val)
        (permutationOrbitSetoid (allowedInvariantLoopPermutation permutation
          (noInvariantLoopsForbidden permutation)))).elements.length := by
  apply invariant_loop_property_factor
  intro edges
  constructor
  · intro graph
    exact ⟨(invariant_loop_rooted_exit_property vertices root exit edges).mp graph,
      fun _ empty => False.elim empty⟩
  · intro graph
    exact (invariant_loop_rooted_exit_property vertices root exit edges).mpr graph.1

theorem actual_invariant_source_sink_loop_factor (vertices : FiniteListing V)
    (permutation : LabelIso V V) (root exit : V)
    (rootFixed : permutation.forward root = root)
    (exitFixed : permutation.forward exit = exit) :
    (rootedGraphInvariantListing vertices (RootedSourceSink root exit) permutation).elements.length =
      (rootedGraphInvariantListing vertices
        (fun edges => Loopless edges ∧ RootedSourceSink root exit edges) permutation).elements.length *
      2 ^ (quotientListing (allowedLoopListing vertices
        (twoFixedLoopsForbidden permutation root exit rootFixed exitFixed).val)
        (permutationOrbitSetoid (allowedInvariantLoopPermutation permutation
          (twoFixedLoopsForbidden permutation root exit rootFixed exitFixed)))).elements.length :=
  invariant_loop_property_factor vertices permutation (RootedSourceSink root exit)
    (twoFixedLoopsForbidden permutation root exit rootFixed exitFixed)
    (source_sink_loop_invariance vertices.elements vertices.complete root exit)

end ReducibleFlow.Formal

