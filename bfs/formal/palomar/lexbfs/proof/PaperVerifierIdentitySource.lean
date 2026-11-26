module
public import PaperVerifierCandidate

@[expose] public section

namespace DynamicLexBFS.PaperVerifierIdentitySource

theorem scan_nil (bag : TreeBagCompare.Bag Nat) : (PaperVerifierCandidate.scan bag []).value=true := by rfl

theorem scan_positive (bag : TreeBagCompare.Bag Nat) (v : Nat) (vs : List Nat) (he : v≠0 ∧ bag.count v=1) :
    (PaperVerifierCandidate.scan bag (v::vs)).value=(PaperVerifierCandidate.scan bag vs).value := by
  simp only [PaperVerifierCandidate.scan,ite_eq_left he]

theorem scan_negative (bag : TreeBagCompare.Bag Nat) (v : Nat) (vs : List Nat) (he : ¬(v≠0 ∧ bag.count v=1)) :
    (PaperVerifierCandidate.scan bag (v::vs)).value=false := by
  simp only [PaperVerifierCandidate.scan,ite_eq_right he]

theorem identity_value {α : Type} (h : CandidateTree.View α) :
    (PaperVerifierCandidate.identity h).value=
      (PaperVerifierCandidate.scan (PaperVerifierCompare.build (PaperVerifierCandidate.idsFrom h []).value).value
        (PaperVerifierCandidate.idsFrom h []).value).value := by rfl

theorem ids_result {α : Type} (h : CandidateTree.View α) :
    (PaperVerifierCandidate.idsFrom h []).value=CandidateTree.ids h := by
  rw [(PaperVerifierCandidate.ids_refines h []).1,CandidateCollect.idsFrom_correct,List.append_nil]

theorem ids_requests {α : Type} (h : CandidateTree.View α) (tail : List Nat) :
    (PaperVerifierCandidate.idsFrom h tail).requests=0 := by
  induction h generalizing tail with
  | cell i C => rfl
  | done i v time => rfl
  | branch i k time cache l r ihl ihr =>
    change (PaperVerifierCandidate.idsFrom r tail).requests+
      (PaperVerifierCandidate.idsFrom l (PaperVerifierCandidate.idsFrom r tail).value).requests=0
    rw [ihr tail,ihl _]

end DynamicLexBFS.PaperVerifierIdentitySource
