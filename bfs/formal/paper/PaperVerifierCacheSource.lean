module
public import PaperVerifierPopulateModel

@[expose] public section

namespace DynamicLexBFS.PaperVerifierCacheSource
open History CandidateTree PaperVerifierPopulateModel

theorem ids_bound (bits : Nat) (h : CandidateTree.View Nat) (hf : Fits bits h) :
    ∀ q,q∈ids h → q<2^bits := by
  induction h with
  | cell i C => intro q hq;simp only [ids,List.mem_singleton] at hq;subst q;exact hf.1
  | done i v t => intro q hq;simp only [ids,List.mem_singleton] at hq;subst q;exact hf.1
  | branch i k t cache l r ihl ihr =>
    intro q hq
    simp only [ids,List.mem_cons,List.mem_append] at hq
    exact hq.elim (fun he => by subst q;exact hf.1) (fun he => he.elim (ihl hf.2.2.1 q) (ihr hf.2.2.2 q))

theorem residual_bound (bits : Nat) (h : CandidateTree.View Nat) (hf : Fits bits h) :
    ∀ q,q∈CandidateCollect.residual h → q<2^bits := by
  induction h with
  | cell i C => exact hf.2
  | done i v t => intro q hq;cases hq
  | branch i k t cache l r ihl ihr =>
    intro q hq
    simp only [CandidateCollect.residual,List.mem_append] at hq
    exact hq.elim (ihl hf.2.2.1 q) (ihr hf.2.2.2 q)

theorem prepend_requests (C tail : List Nat) : (PaperVerifierCandidate.prepend C tail).requests=0 := by
  induction C with
  | nil => rfl
  | cons v vs ih => simpa only [PaperVerifierCandidate.prepend] using ih

theorem residual_requests (h : CandidateTree.View Nat) (tail : List Nat) : (PaperVerifierCandidate.residualFrom h tail).requests=0 := by
  induction h generalizing tail with
  | cell i C => exact prepend_requests C tail
  | done i v t => rfl
  | branch i k t cache l r ihl ihr => simp only [PaperVerifierCandidate.residualFrom,ihl,ihr,Nat.zero_add]

theorem residual_value (h : CandidateTree.View Nat) : (PaperVerifierCandidate.residualFrom h []).value=CandidateCollect.residual h := by
  rw [(PaperVerifierCandidate.residual_refines h []).1,CandidateCollect.residualFrom_correct,List.append_nil]

theorem validate_value (V order : List Nat) (h : CandidateTree.View Nat) (leaf : List (Nat × Nat))
    (rest : List (Nat × Option Nat)) (residue : List Nat) :
    (PaperVerifierCandidate.validate V order h leaf rest residue).value=
      ((PaperVerifierCandidate.identity h).value &&
        (PaperVerifierMaps.check V (PaperVerifierCandidate.populate CandidatePopulate.empty h).value.leaf leaf).value &&
        (PaperVerifierMaps.check order (PaperVerifierCandidate.populate CandidatePopulate.empty h).value.rest rest).value &&
        (PaperVerifierCompare.bagCheck residue (PaperVerifierCandidate.residualFrom h []).value).value) := by rfl

end DynamicLexBFS.PaperVerifierCacheSource
