module
public import PaperVerifierRecordedAcceptance

@[expose] public section

/-! LEX:prop:verify. The priced verifier decision and three recoveries
concern the same encoded candidate, supplied replay-valid order, and
word and size promises. The decision holds for all hash seeds. -/
namespace DynamicLexBFS.PaperVerifierPaperClaim
open History Completion PaperRequestProgram PaperVerifierMeter
open PaperVerifierRecordedDomain PaperVerifierRecordedWord PaperVerifierRecordedMean

theorem candidate_check_and_recover {width : Nat} (bits : Nat) (graph : PaperRecordingWordGraph.Graph)
    (E : Nat → Nat → Bool) (succ : Nat → List Nat) (r : Nat) (V order : List Nat)
    (C : CandidateCertificate.Input Nat) (K : Nat)
    (hr : r∈V) (hn : V.Nodup) (hc : Closed E V) (ho : RootedOrder E r V order)
    (ha : ∀ v w,w∈succ v ↔ E v w=true) (hs : ∀ v,(succ v).Nodup)
    (hg : PaperRecordingWordGraph.Rep bits graph succ) (hw : 2*bits+4≤width) (hb : 10≤bits)
    (hv : ∀ v,v∈V → PaperMemberWordModel.Vertex bits v) (hf : InputFits width bits C)
    (hmargin : 64*volume E V order C<2^bits)
    (hweight : TreeCompare.weight (CandidateTree.forget C.tree)≤K*(V.length+Size.arcs E V+1))
    (hmaps : C.leaf.length+C.rest.length+C.residue.length≤K*(V.length+Size.arcs E V+1)) :
    let candidate := CandidateTree.forget C.tree
    let checked := fun seed => run seed (check width bits graph r V order C) fresh
    (∀ seed, (checked seed).value.1=true ↔
      Equiv candidate (History.run E 1 order (Size.initial r V)) ∧ CandidateCaches.Valid V order C.tree C.leaf C.rest C.residue) ∧
    PaperAffineHash.mean (fun seed => units (checked seed))≤
      68719476736*((2*K+6)*(V.length+Size.arcs E V+1))*PaperAffineHash.samples width ∧
    (∀ seed, (checked seed).value.1=true →
      ((PaperVerifierRecovery.recover candidate).value=order ∧
        units (PaperVerifierRecovery.recover candidate)≤512*Size.nodes candidate ∧
        (PaperVerifierRecovery.recover candidate).requests=0) ∧
      (∀ T,IndexedSplit.Cellwise (PaperVerifierRecovery.query T candidate).value
        (fringe (History.run E 1 (order.take T) (Size.initial r V))) ∧
        units (PaperVerifierRecovery.query T candidate)≤2048*TreeCompare.weight candidate ∧
        (PaperVerifierRecovery.query T candidate).requests=0) ∧
      (ProjectionCost.Represents E r order (PaperProjectionMachine.project r candidate).forest ∧
        (PaperProjectionMachine.project r candidate).words≤384*Size.nodes candidate)) := by
  have accepted := PaperVerifierRecordedAcceptance.fresh_acceptance bits graph E succ r V order C
    hr hn hc ho ha hs hg hw hb hv hf hmargin
  have mean := promised_mean bits graph E succ r V order C K hr hn hc ho ha hs hg hw hb hv hf hmargin hweight hmaps
  have recoveries := PaperVerifierRecordedAcceptance.fresh_recoveries bits graph E succ r V order C
    hr hn hc ho ha hs hg hw hb hv hf hmargin
  exact ⟨accepted,mean,recoveries⟩

end DynamicLexBFS.PaperVerifierPaperClaim
