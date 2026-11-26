module
public import EndpointFourRegionProduct

@[expose] public section

/-! Complete graph-independent invariant source/sink/isolated frames. Both
population maps retain every graph, cut, physical vertex and endpoint mark. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

structure EndpointRegionFrame (permutation : LabelIso V V) (entry exit : V) where
  sourceOnly : InvariantPredicate permutation
  sinkOnly : InvariantPredicate permutation
  isolated : InvariantPredicate permutation
  sourceSinkDisjoint : ∀ v, sourceOnly.val v → ¬ sinkOnly.val v
  sourceIsolatedDisjoint : ∀ v, sourceOnly.val v → ¬ isolated.val v
  sinkIsolatedDisjoint : ∀ v, sinkOnly.val v → ¬ isolated.val v
  entrySelected : sourceOnly.val entry ∨ isolated.val entry
  exitSelected : sinkOnly.val exit ∨ isolated.val exit

def endpointRegionFrameKeyPredicate (permutation : LabelIso V V) (entry exit : V)
    (key : InvariantPredicate permutation × (InvariantPredicate permutation × InvariantPredicate permutation)) : Prop :=
  (∀ v, key.fst.val v → ¬ key.snd.fst.val v) ∧
  (∀ v, key.fst.val v → ¬ key.snd.snd.val v) ∧
  (∀ v, key.snd.fst.val v → ¬ key.snd.snd.val v) ∧
  (key.fst.val entry ∨ key.snd.snd.val entry) ∧
  (key.snd.fst.val exit ∨ key.snd.snd.val exit)

def endpointRegionFrameKeyLabels (permutation : LabelIso V V) (entry exit : V) :
    LabelIso (EndpointRegionFrame permutation entry exit)
      {key // endpointRegionFrameKeyPredicate permutation entry exit key} where
  forward frame := ⟨(frame.sourceOnly, frame.sinkOnly, frame.isolated),
    frame.sourceSinkDisjoint, frame.sourceIsolatedDisjoint, frame.sinkIsolatedDisjoint,
    frame.entrySelected, frame.exitSelected⟩
  backward key := ⟨key.val.fst, key.val.snd.fst, key.val.snd.snd,
    key.property.1, key.property.2.1, key.property.2.2.1, key.property.2.2.2.1, key.property.2.2.2.2⟩
  left_inverse := by intro frame; cases frame; rfl
  right_inverse := by intro key; apply Subtype.ext; rfl

noncomputable def endpointRegionFrameListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (entry exit : V) : FiniteListing (EndpointRegionFrame permutation entry exit) :=
  listingViaLabels (endpointRegionFrameKeyLabels permutation entry exit)
    (subtypeListing (productListing (invariantPredicateListing vertices permutation)
      (productListing (invariantPredicateListing vertices permutation) (invariantPredicateListing vertices permutation)))
      (endpointRegionFrameKeyPredicate permutation entry exit))

def endpointRegionFrameOfCuts {permutation : LabelIso V V} {E : V → V → Prop} {entry exit : V}
    (cuts : EndpointSeparatedCuts permutation E entry exit) : EndpointRegionFrame permutation entry exit :=
  ⟨cuts.sourceOnly, cuts.sinkOnly, cuts.isolated, cuts.sourceSinkDisjoint,
    cuts.sourceIsolatedDisjoint, cuts.sinkIsolatedDisjoint, cuts.entrySelected, cuts.exitSelected⟩

abbrev EndpointSeparatedPopulation (permutation : LabelIso V V) (loops : Bool) (entry exit : V) :=
  (graph : SccSourceFixedGraph permutation loops) × EndpointSeparatedCuts permutation graph.val.val entry exit

abbrev EndpointFramePopulation (permutation : LabelIso V V) (loops : Bool) (entry exit : V) :=
  (frame : EndpointRegionFrame permutation entry exit) ×
    EndpointFourRegionFixedGraph permutation loops frame.sourceOnly frame.sinkOnly frame.isolated

def endpointSeparatedToFrame {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
    (population : EndpointSeparatedPopulation permutation loops entry exit) : EndpointFramePopulation permutation loops entry exit :=
  ⟨endpointRegionFrameOfCuts population.snd, endpointSeparatedFourRegionGraph population.fst population.snd⟩

def endpointFrameToSeparated {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
    (population : EndpointFramePopulation permutation loops entry exit) : EndpointSeparatedPopulation permutation loops entry exit :=
  ⟨population.snd.val, ⟨population.fst.sourceOnly, population.fst.sinkOnly, population.fst.isolated,
    population.snd.property.1, population.snd.property.2.1, population.snd.property.2.2.1, population.snd.property.2.2.2,
    population.fst.sourceSinkDisjoint, population.fst.sourceIsolatedDisjoint, population.fst.sinkIsolatedDisjoint,
    population.fst.entrySelected, population.fst.exitSelected⟩⟩

theorem endpoint_frame_separated_inverse {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
    (population : EndpointSeparatedPopulation permutation loops entry exit) :
    endpointFrameToSeparated (endpointSeparatedToFrame population) = population := by
  rcases population with ⟨graph, cuts⟩
  cases cuts
  rfl

theorem endpoint_separated_frame_inverse {permutation : LabelIso V V} {loops : Bool} {entry exit : V}
    (population : EndpointFramePopulation permutation loops entry exit) :
    endpointSeparatedToFrame (endpointFrameToSeparated population) = population := by
  rcases population with ⟨frame, graph⟩
  cases frame
  rcases graph with ⟨graph, properties⟩
  rfl

def endpointFramePopulationLabels (permutation : LabelIso V V) (loops : Bool) (entry exit : V) :
    LabelIso (EndpointSeparatedPopulation permutation loops entry exit) (EndpointFramePopulation permutation loops entry exit) where
  forward := endpointSeparatedToFrame
  backward := endpointFrameToSeparated
  left_inverse := endpoint_frame_separated_inverse
  right_inverse := endpoint_separated_frame_inverse

noncomputable def endpointSeparatedPopulationListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) : FiniteListing (EndpointSeparatedPopulation permutation loops entry exit) :=
  sigmaListing (rootedGraphInvariantListing vertices (sccSourceLoopFamily loops) permutation)
    (fun graph => endpointSeparatedCutListing vertices permutation graph.val.val entry exit)

noncomputable def endpointFramePopulationListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (entry exit : V) : FiniteListing (EndpointFramePopulation permutation loops entry exit) :=
  sigmaListing (endpointRegionFrameListing vertices permutation entry exit)
    (fun frame => endpointFourRegionFixedGraphListing vertices permutation loops frame.sourceOnly frame.sinkOnly frame.isolated)

end ReducibleFlow.Formal

