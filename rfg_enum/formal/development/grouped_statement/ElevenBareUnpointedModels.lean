module
public import ElevenBareBlockConclusion
public import BlockTreePackages

/-! The closed ordinary block program, with its explicit empty boundary,
supplies BOTH block-tree columns: the pointed column is the derivative of
the same program at containing order N+1. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement

def bareCompleteBlock (bound : Nat) : CycleFunctional :=
  Nat.casesOn bound cZero (fun previous=>(bareBlockTerms (previous+1)).total)

structure BareUnpointedSpecification : Prop where
  blocks : BareBlockSpecification
  blockTree : BlockTreeSpecification bareCompleteBlock

end ReducibleFlow.Statement
