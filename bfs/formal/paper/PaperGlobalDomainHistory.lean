module
public import PaperGlobalDomainSafe

@[expose] public section

/-! D4 / S04.expectation: the derived global input domain is INSIDE the
accepted actual-state history theorem. Safe is no longer a hypothesis.
Initial representation/invariant and finite input magnitudes remain explicit;
initializer instantiation and simultaneous mathematical space are separate. -/
namespace DynamicLexBFS.PaperGlobalDomainHistory
open History Completion PaperGrowingStored PaperGraphSupport PaperVerifierMeter
open PaperRawHistoryModel PaperGlobalDomainModel

theorem run_correct_mean {width : Nat} (bits r : Nat) (E : Nat → Nat → Bool)
    (V order : List Nat) (source : State Nat) (actions : List (Action Nat))
    (hm : Model E r V order source) (hr : r∈V) (hn : V.Nodup) (hs : Support E V)
    (data : Witness) (foot : Footprint) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (represented : ∀ seed,Represented bits seed data (old seed) source bounds)
    (invariant : Invariant bits V source data bounds) (below : Below data foot)
    (H : Nat) (counts : Counters H source) (lengths : Lengths H foot)
    (labels : ∀ action,action∈actions → ∀ v,v∈PaperRawEntryModel.vertices action → PaperMemberWordModel.Vertex bits v)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (room : need H V.length actions.length<2^bits) :
    ∃ final cost work, ∃ execution : PaperStoredHistory.Run r E V source actions final cost work, ∃ lastData : Witness,
      (∃ selected,Model (PaperStoredHistory.finalGraph E actions) r (PaperStoredHistory.finalUniverse V actions) selected final) ∧
      Invariant bits (PaperStoredHistory.finalUniverse V actions) final lastData bounds ∧
      (∀ seed,Represented bits seed lastData (PaperRawHistoryProgram.run bits r seed actions (old seed)).value final bounds) ∧
      Calls bits r bounds old execution ∧
      PaperAffineHash.mean (fun seed => units (PaperRawHistoryProgram.run bits r seed actions (old seed)))≤
        4611686018427387904*(work+1)*PaperAffineHash.samples width := by
  have legal:=PaperGlobalDomainSafe.safe_from_input bits r E V source foot actions H counts lengths labels hw hb room
  exact PaperRawHistoryMean.run_correct_mean bits r E V order source actions hm hr hn hs data foot bounds old represented invariant below legal

end DynamicLexBFS.PaperGlobalDomainHistory
