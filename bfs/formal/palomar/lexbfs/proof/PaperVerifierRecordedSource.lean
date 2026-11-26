module
public import PaperRecordedVerifier

@[expose] public section

namespace DynamicLexBFS.PaperVerifierRecordedSource
open History

theorem convert_requests (h : CandidateTree.View Nat) : (PaperVerifierCandidate.convert h).requests=0 := by
  induction h with
  | cell i C => rfl
  | done i v t => rfl
  | branch i k t cache l r ihl ihr => simp only [PaperVerifierCandidate.convert,ihl,ihr,Nat.zero_add]

theorem finish_value (actual : Tree Nat) (V order : List Nat) (C : CandidateCertificate.Input Nat) :
    (PaperVerifierSurface.finish (some actual) V order C).value=
      ((PaperVerifierCompare.compare actual (CandidateTree.forget C.tree)).value &&
        (PaperVerifierCandidate.validate V order C.tree C.leaf C.rest C.residue).value) := by
  simp only [PaperVerifierSurface.finish,(PaperVerifierCandidate.convert_refines C.tree).1,PaperVerifierSurface.compareRecorded]

theorem check_value (succ : Nat → List Nat) (r : Nat) (V order : List Nat) (C : CandidateCertificate.Input Nat) :
    (PaperRecordedVerifier.check succ r V order C).value=
      (PaperVerifierSurface.finish (PaperRecordingRecord.record succ r V order).value V order C).value := by rfl

end DynamicLexBFS.PaperVerifierRecordedSource
