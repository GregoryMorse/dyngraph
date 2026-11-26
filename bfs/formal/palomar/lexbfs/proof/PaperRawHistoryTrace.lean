module
public import PaperRawHistoryBounds

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! RAW_HISTORY_TARGETS.json: induction on the existing mathematical source
execution. The main theorem constructs that execution from finite actions.
Each actual returned witness and next invariant comes from the accepted
raw API theorem. Only numeric word/length legality is supplied by Fits. -/
namespace DynamicLexBFS.PaperRawHistoryTrace
open History Completion PaperGrowingStored PaperVerifierMeter PaperRawHistoryModel PaperRawHistoryBounds

attribute [local irreducible] PaperRawEntryProgram.step PaperRawHistoryProgram.run

theorem correct_mean {width : Nat} (bits r : Nat) (E : Nat → Nat → Bool) (V : List Nat) (source : State Nat)
    (actions : List (Action Nat)) (final : State Nat) (cost work : Nat)
    (execution : Schedule r E V source actions final cost work)
    (data : Witness) (foot : Footprint) (bounds : Nat → Option Nat)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (represented : ∀ seed,Represented bits seed data (old seed) source bounds)
    (invariant : Invariant bits V source data bounds) (below : Below data foot)
    (fits : Fits width bits foot execution) :
    ∃ lastData,
      Invariant bits (PaperStoredHistory.finalUniverse V actions) final lastData bounds ∧
      (∀ seed,Represented bits seed lastData (PaperRawHistoryProgram.run bits r seed actions (old seed)).value final bounds) ∧
      CallTree bits r bounds old execution ∧
      PaperAffineHash.mean (fun seed => units (PaperRawHistoryProgram.run bits r seed actions (old seed)))≤
        4611686018427387904*(work+1)*PaperAffineHash.samples width := by
  induction execution generalizing data foot old with
  | nil model =>
    refine ⟨data,invariant,?_,True.intro,?_⟩
    · intro seed
      rw [PaperRawHistoryProgram.run]
      exact represented seed
    · simp only [PaperRawHistoryProgram.run,units,Nat.add_zero]
      rw [PaperAffineHash.mean_constant]
      omega
  | @cons E V order source action rest final cost work nextOrder hm hr hn hs hnext tail ih =>
    have room : EntryRoom width bits action V order source foot := fits.1
    have legal := domains width bits action V order source data foot room below
    have checked := PaperRawEntryMean.correct_mean bits action E r V order source hm hr hn hs bounds
      data.tree data.treeCursor data.position data.positionCursor data.records data.cursors old represented invariant legal
    obtain ⟨nr,nc,nt,nd,np,npc,model,nextInvariant,actual,banks,positions,tree,mean⟩ := checked
    let nextData : Witness := ⟨nt,nd,np,npc,nr,nc⟩
    let next := fun seed => PaperRawEntryProgram.step bits r action seed (old seed)
    let B := PaperRawEntryModel.budget action V order source
    have nextBelow : Below nextData (advance foot B) := post_below data nextData foot B below banks positions tree
    obtain ⟨lastData,post,returned,calls,historyMean⟩ := ih nextData (advance foot B) (fun seed => (next seed).value)
      actual nextInvariant nextBelow fits.2
    refine ⟨lastData,post,?_,?_,?_⟩
    · intro seed
      rw [PaperRawHistoryProgram.run]
      exact returned seed
    · exact ⟨⟨data,invariant,represented⟩,mean,calls⟩
    · let last := fun seed => PaperRawHistoryProgram.run bits r seed rest (next seed).value
      have total : (fun seed => units (PaperRawHistoryProgram.run bits r seed (action::rest) (old seed)))=
          (fun seed => units (next seed)+units (last seed)+64) := by
        funext seed
        rw [PaperRawHistoryProgram.run]
        exact Nat.add_zero _
      rw [total,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
      have nextMean : PaperAffineHash.mean (fun seed => units (next seed))≤
          2305843009213693952*stepBudget action E V order source*PaperAffineHash.samples width := mean
      have lastMean : PaperAffineHash.mean (fun seed => units (last seed))≤
          4611686018427387904*(work+1)*PaperAffineHash.samples width := historyMean
      apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add nextMean lastMean) (Nat.le_refl _))
      rw [Nat.mul_comm (PaperAffineHash.samples width) 64,←Nat.add_mul,←Nat.add_mul]
      apply Nat.mul_le_mul_right
      have positive := step_positive action E V order source
      omega

end DynamicLexBFS.PaperRawHistoryTrace
