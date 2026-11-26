module
public import PaperTimeClausesBounds

@[expose] public section

/-! D3 / LEX:thm:complexity, complexity:probability and mixed_sequences.
Normalize the SAME initialized history and every actual call's retained-seed
mean. Existing representation/output/invariant conclusions remain intact. -/
namespace DynamicLexBFS.PaperTimeClausesHistory
open History Completion PaperGrowingStored PaperGraphSupport PaperRawHistoryModel PaperVerifierMeter

theorem work_bound {r : Nat} {E : Nat → Nat → Bool} {V : List Nat} {source : State Nat}
    {actions : List (Action Nat)} {final : State Nat} {cost work : Nat}
    (schedule : Schedule r E V source actions final cost work) : work≤3*PaperTimeClausesModel.total schedule := by
  induction schedule with
  | nil model => exact Nat.le_refl 0
  | @cons E V order source action rest final cost work nextOrder hm hr hn hs hnext tail ih =>
    have head:=PaperTimeClausesBounds.step_bound action E r V order source hm hr hn hs
    change stepBudget action E V order source+work≤3*(PaperTimeClausesModel.measure action E V order source+PaperTimeClausesModel.total tail)
    omega

theorem calls {width : Nat} (bits r : Nat) (bounds : Nat → Option Nat)
    {E : Nat → Nat → Bool} {V : List Nat} {source : State Nat} {actions : List (Action Nat)}
    {final : State Nat} {cost work : Nat} (schedule : Schedule r E V source actions final cost work)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State) (checked : CallTree bits r bounds old schedule) :
    PaperTimeClausesModel.CallTree bits r old schedule := by
  induction schedule generalizing old with
  | nil model => exact True.intro
  | @cons E V order source action rest final cost work nextOrder hm hr hn hs hnext tail ih =>
    obtain ⟨_,mean,restCalls⟩:=checked
    have scalar:=PaperTimeClausesBounds.scalar_bounds action E r V order source hm hr hn hs
    exact ⟨Nat.le_trans mean (Nat.mul_le_mul_right (PaperAffineHash.samples width) scalar.1),
      Nat.le_trans mean (Nat.mul_le_mul_right (PaperAffineHash.samples width) scalar.2),ih _ restCalls⟩

theorem registration_total {r : Nat} (E : Nat → Nat → Bool) (V : List Nat) (source : State Nat)
    (vertices : List Nat) (final : State Nat) (cost work : Nat)
    (schedule : Schedule r E V source (vertices.map Action.register) final cost work) :
    PaperTimeClausesModel.total schedule=vertices.length := by
  induction vertices generalizing E V source cost work with
  | nil => cases schedule;rfl
  | cons v rest ih =>
    cases schedule with
    | cons hm hr hn hs hnext tail =>
      have paid:=ih _ _ _ _ _ tail
      change 1+PaperTimeClausesModel.total tail=(v::rest).length
      rw [paid,List.length_cons];omega

theorem run_mean {width : Nat} (bits r : Nat)
    {E : Nat → Nat → Bool} {V : List Nat} {source : State Nat} {actions : List (Action Nat)}
    {final : State Nat} {cost work : Nat} (schedule : Schedule r E V source actions final cost work)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (checked : PaperTimeClausesModel.CallTree bits r old schedule) :
    PaperAffineHash.mean (fun seed => units (PaperRawHistoryProgram.run bits r seed actions (old seed)))≤
      13835058055282163712*(PaperTimeClausesModel.total schedule+1)*PaperAffineHash.samples width := by
  induction schedule generalizing old with
  | nil model =>
    simp only [PaperRawHistoryProgram.run,units,Nat.add_zero,PaperTimeClausesModel.total]
    rw [PaperAffineHash.mean_constant]
    omega
  | @cons E V order source action rest final cost work nextOrder hm hr hn hs hnext tail ih =>
    obtain ⟨headMean,_,restCalls⟩:=checked
    let next:=fun seed => PaperRawEntryProgram.step bits r action seed (old seed)
    let last:=fun seed => PaperRawHistoryProgram.run bits r seed rest (next seed).value
    have tailMean:=ih (fun seed => (next seed).value) restCalls
    have same : (fun seed => units (PaperRawHistoryProgram.run bits r seed (action::rest) (old seed)))=
        (fun seed => units (next seed)+units (last seed)+64):=by
      funext seed
      rw [PaperRawHistoryProgram.run]
      exact Nat.add_zero _
    rw [same,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant]
    apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add headMean tailMean) (Nat.le_refl _))
    rw [Nat.mul_comm (PaperAffineHash.samples width) 64,←Nat.add_mul,←Nat.add_mul]
    apply Nat.mul_le_mul_right
    have stepPositive:=PaperRawHistoryBounds.step_positive action E V order source
    have stepBound:=PaperTimeClausesBounds.step_bound action E r V order source hm hr hn hs
    change _≤13835058055282163712*(PaperTimeClausesModel.measure action E V order source+PaperTimeClausesModel.total tail+1)
    omega

theorem registration_mean {width : Nat} (bits r : Nat) (E : Nat → Nat → Bool) (V : List Nat)
    (source : State Nat) (vertices : List Nat) (final : State Nat) (cost work : Nat)
    (schedule : Schedule r E V source (vertices.map Action.register) final cost work)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (checked : PaperTimeClausesModel.CallTree bits r old schedule) (nonempty : vertices≠[]) :
    PaperAffineHash.mean (fun seed => units (PaperRawHistoryProgram.run bits r seed (vertices.map Action.register) (old seed)))≤
      27670116110564327424*vertices.length*PaperAffineHash.samples width := by
  have bound:=run_mean bits r schedule old checked
  rw [registration_total E V source vertices final cost work schedule] at bound
  have positive:=List.length_pos_iff.mpr nonempty
  apply Nat.le_trans bound
  apply Nat.mul_le_mul_right
  omega

theorem from_calls {width : Nat} (bits r : Nat) (E : Nat → Nat → Bool) (V : List Nat)
    (graph : PaperGraphIndex.State Nat) (actions : List (Action Nat))
    (hg : PaperGraphIndex.Model E graph) (support : Support E V) (root : r∈V) (unique : V.Nodup)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    {final : State Nat} {cost work : Nat}
    (execution : PaperStoredHistory.Run r E V
      ⟨graph,(PaperCachedInitialize.create (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming) r V).state⟩ actions final cost work)
    (checked : Calls bits r (fun _ => none) old execution)
    (runCost : PaperAffineHash.Seed width → Nat)
    (bound : PaperAffineHash.mean runCost≤9223372036854775808*(PaperInitialSearchFacts.volume graph V+work+1)*PaperAffineHash.samples width) :
    ∃ schedule : Schedule r E V
        ⟨graph,(PaperCachedInitialize.create (PaperFirstHitPass.neighbors graph.outgoing) (PaperFirstHitPass.neighbors graph.incoming) r V).state⟩ actions final cost work,
      PaperTimeClausesModel.CallTree bits r old schedule ∧ work≤3*PaperTimeClausesModel.total schedule ∧
      PaperAffineHash.mean runCost≤27670116110564327424*
        (PaperTimeClausesModel.graphSize E V+PaperTimeClausesModel.total schedule+1)*PaperAffineHash.samples width := by
  obtain ⟨schedule,checked⟩:=checked
  have workBound:=work_bound schedule
  have initBound:=PaperTimeClausesDegrees.initial_volume E V graph r hg support unique root
  refine ⟨schedule,calls bits r (fun _ => none) schedule old checked,workBound,?_⟩
  apply Nat.le_trans bound
  have scalar : 9223372036854775808*(PaperInitialSearchFacts.volume graph V+work+1)≤
      27670116110564327424*(PaperTimeClausesModel.graphSize E V+PaperTimeClausesModel.total schedule+1):=by omega
  exact Nat.mul_le_mul_right (PaperAffineHash.samples width) scalar

end DynamicLexBFS.PaperTimeClausesHistory
