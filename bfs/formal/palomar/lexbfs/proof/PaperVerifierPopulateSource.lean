module
public import PaperVerifierCandidate

@[expose] public section

namespace DynamicLexBFS.PaperVerifierPopulateSource
open History CandidateTree

theorem cell_nil (M : RawMapCheck.Index Nat Nat) (i : Nat) : (PaperVerifierMaps.installCell M i []).value=M := by rfl

theorem cell_cons (M : RawMapCheck.Index Nat Nat) (i v : Nat) (vs : List Nat) :
    (PaperVerifierMaps.installCell M i (v::vs)).value=(PaperVerifierMaps.installCell (RawMapCheck.put M v i) i vs).value := by rfl

theorem populate_cell (M : CandidatePopulate.Maps Nat) (i : Nat) (C : List Nat) :
    (PaperVerifierCandidate.populate M (.cell i C)).value=⟨(PaperVerifierMaps.installCell M.leaf i C).value,M.rest⟩ := by rfl

theorem populate_done (M : CandidatePopulate.Maps Nat) (i v t : Nat) :
    (PaperVerifierCandidate.populate M (.done i v t)).value=⟨RawMapCheck.put M.leaf v i,RawMapCheck.put M.rest v none⟩ := by rfl

theorem populate_branch (M : CandidatePopulate.Maps Nat) (i t : Nat) (k : Kind Nat) (cache : List Nat) (l r : View Nat) :
    (PaperVerifierCandidate.populate M (.branch i k t cache l r)).value=
      let out := (PaperVerifierCandidate.populate (PaperVerifierCandidate.populate M l).value r).value
      match k with
      | .pop v => ⟨out.leaf,RawMapCheck.put out.rest v (some (root r))⟩
      | _ => out := by cases k <;> rfl

end DynamicLexBFS.PaperVerifierPopulateSource
