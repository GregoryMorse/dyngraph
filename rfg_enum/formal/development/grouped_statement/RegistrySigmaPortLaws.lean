module
public import RegistryProofPortLaws

@[expose] public section
namespace ReducibleFlow.Statement
universe u v

/-- The native completeness certificate names the reconstructed dependent
pair. Retaining this exact statement does not alter any listing data. -/
theorem proof_port_sigma_pair_eta {A : Type u} {B : A → Type v} (value : Sigma B) :
    Sigma.mk value.fst value.snd=value := by
  cases value
  rfl

end ReducibleFlow.Statement
