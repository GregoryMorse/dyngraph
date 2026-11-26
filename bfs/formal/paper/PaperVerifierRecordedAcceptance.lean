module
public import PaperVerifierRecordedMean

@[expose] public section

namespace DynamicLexBFS.PaperVerifierRecordedAcceptance
open History Completion PaperRequestProgram
open PaperVerifierRecordedDomain PaperVerifierRecordedWord PaperVerifierRecordedMean

theorem fresh_acceptance {width : Nat} (bits : Nat) (graph : PaperRecordingWordGraph.Graph)
    (E : Nat → Nat → Bool) (succ : Nat → List Nat) (r : Nat) (V order : List Nat) (C : CandidateCertificate.Input Nat)
    (hr : r∈V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w,w∈succ v ↔ E v w=true) (hs : ∀ v,(succ v).Nodup)
    (hg : PaperRecordingWordGraph.Rep bits graph succ) (hw : 2*bits+4≤width) (hb : 10≤bits)
    (hv : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v) (hf : InputFits width bits C)
    (hmargin : 64*volume E V order C<2^bits) :
    ∀ seed,(run seed (check width bits graph r V order C) fresh).value.1=true ↔
      Equiv (CandidateTree.forget C.tree) (History.run E 1 order (Size.initial r V)) ∧ CandidateCaches.Valid V order C.tree C.leaf C.rest C.residue := by
  have he := (check_fresh_mean bits graph E succ r V order C hr hn hc ho ha hs hg hw hb hv hf hmargin).1
  intro seed
  rw [he seed,PaperRecordedVerifier.same_acceptance]
  exact (CandidateCertificate.check_correct_cost E succ r V order C hr hn hc ho ha hs).1

theorem fresh_recoveries {width : Nat} (bits : Nat) (graph : PaperRecordingWordGraph.Graph)
    (E : Nat → Nat → Bool) (succ : Nat → List Nat) (r : Nat) (V order : List Nat) (C : CandidateCertificate.Input Nat)
    (hr : r∈V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w,w∈succ v ↔ E v w=true) (hs : ∀ v,(succ v).Nodup)
    (hg : PaperRecordingWordGraph.Rep bits graph succ) (hw : 2*bits+4≤width) (hb : 10≤bits)
    (hv : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v) (hf : InputFits width bits C)
    (hmargin : 64*volume E V order C<2^bits) (seed : PaperAffineHash.Seed width)
    (hy : (run seed (check width bits graph r V order C) fresh).value.1=true) :
    ((PaperVerifierRecovery.recover (CandidateTree.forget C.tree)).value=order ∧
      PaperVerifierMeter.units (PaperVerifierRecovery.recover (CandidateTree.forget C.tree))≤512*Size.nodes (CandidateTree.forget C.tree) ∧
      (PaperVerifierRecovery.recover (CandidateTree.forget C.tree)).requests=0) ∧
    (∀ T,IndexedSplit.Cellwise (PaperVerifierRecovery.query T (CandidateTree.forget C.tree)).value
      (fringe (History.run E 1 (order.take T) (Size.initial r V))) ∧
      PaperVerifierMeter.units (PaperVerifierRecovery.query T (CandidateTree.forget C.tree))≤2048*TreeCompare.weight (CandidateTree.forget C.tree) ∧
      (PaperVerifierRecovery.query T (CandidateTree.forget C.tree)).requests=0) ∧
    (ProjectionCost.Represents E r order (PaperProjectionMachine.project r (CandidateTree.forget C.tree)).forest ∧
      (PaperProjectionMachine.project r (CandidateTree.forget C.tree)).words≤384*Size.nodes (CandidateTree.forget C.tree)) := by
  have he := (check_fresh_mean bits graph E succ r V order C hr hn hc ho ha hs hg hw hb hv hf hmargin).1 seed
  exact PaperRecordedVerifier.checked_recoveries E succ r V order C hr hn hc ho ha hs (he ▸ hy)

end DynamicLexBFS.PaperVerifierRecordedAcceptance
