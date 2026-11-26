module
public import ProofPortRepairLaws
public import FiniteCounting
public import ProfileModels

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u

/-- Listing data is independent of the two proposition-valued certificates. -/
theorem proof_port_listing_irrelevance {V : Type u} (entries : List V)
    (first second : entries.Nodup) (completeFirst completeSecond : ∀ v, v ∈ entries) :
    (⟨entries,first,completeFirst⟩ : FiniteListing V)=⟨entries,second,completeSecond⟩ := rfl

/-- The same rotation, with any proof of the unchanged modular bound. -/
theorem proof_port_cycle_successor (p : NumericCycleProfile) (v : CycleVertices p)
    (bound : (v.2.val+1)%v.1.1.val<v.1.1.val) :
    (⟨v.1,⟨(v.2.val+1)%v.1.1.val,bound⟩⟩ : CycleVertices p)=cycleSuccessor p v := rfl

end ReducibleFlow.Statement
