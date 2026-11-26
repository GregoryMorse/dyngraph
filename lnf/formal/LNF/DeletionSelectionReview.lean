module

public import LNF.DeletionReleaseReview
public import LNF.Reducible.DeletionRepairCommon

public section

/-! Kernel-checked review of the proposed common-header correction on the
six-vertex failure. The old/current inputs and actual repair are unchanged.
The computed candidate selects h rather than k, executes the same sweeps
and release filters, releases both stale representatives, and returns full
current R1--R3. This finite result does not prove general corrected deletion. -/

set_option autoImplicit false
namespace LNF.DeletionSelectionReview
open LNF Reducible ReducibleFlow.Formal LNF.DeletionReleaseReview

theorem rootChain : headerChain currentInputs.jungle committed.headers repairedStrict .h = [Vertex.h] := by
  rw [headerChain]
  have root : committed.headers .h = none := by decide
  rw [root]

theorem sourceChain : headerChain currentInputs.jungle committed.headers repairedStrict .a = [Vertex.a, .h] := by
  rw [headerChain]
  have link : committed.headers .a = some .h := by decide
  rw [link]
  change Vertex.a :: headerChain currentInputs.jungle committed.headers repairedStrict .h = [Vertex.a, .h]
  rw [rootChain]

theorem commonSelected : nearestCommonHeader currentInputs.jungle committed.headers repairedStrict .a .y = some .h := by
  unfold nearestCommonHeader
  rw [sourceChain]
  rw [seekHeader_step currentInputs.jungle committed.headers repairedStrict _ .y (by decide)]
  have targetLink : committed.headers .y = some .k := by decide
  rw [targetLink]
  rw [seekHeader_step currentInputs.jungle committed.headers repairedStrict _ .k (by decide)]
  have innerLink : committed.headers .k = some .h := by decide
  rw [innerLink]
  exact seekHeader_found currentInputs.jungle committed.headers repairedStrict _ .h (by decide)

def commonQuery (key : Vertex) : Vertex :=
  findLoopHeadFuel currentInputs.jungle repairedHeaders (currentInputs.jungle.pre (some key) + 1) key .h

theorem commonQueryActual : (fun key => findLoopHead currentInputs.jungle committed.headers repairedStrict key .h) = commonQuery := by
  funext key
  rw [findLoopHead_evaluate, repairedHeaders_eq]
  rfl

theorem candidateSelection : chooseDeletionHeaderRepairAware currentInputs.jungle committed.headers repairedStrict .a .y
    true (sourceDeletionBackCross currentInputs.jungle .a .y) = some (.h, [Vertex.a]) := by
  rw [backCross, chooseDeletionHeaderRepairAware_backcross, commonSelected]
  have source : findLoopHead currentInputs.jungle committed.headers repairedStrict .a .h = .a := by
    rw [findLoopHead_evaluate, repairedHeaders_eq]
    decide
  simp only [Option.map_some, source]

def commonInitial : DeletionSweepState Vertex :=
  initializeDeletionSweep currentInputs commonQuery .h .h repairedHeaders [] [Vertex.a]

def commonSwept : DeletionSweepState Vertex := deletionSweepPop currentInputs commonQuery .h .h commonInitial .k

def commonAscent : DeletionAscentResult Vertex := ⟨none, commonSwept⟩

theorem commonInitialQueue : commonInitial.queue = [Vertex.k] := by decide

theorem commonSweptQueue : commonSwept.queue = [] := by decide

theorem commonNotStop : ¬ DeletionSweepShortcut currentInputs.jungle commonInitial := by
  intro stop
  have accepted := (deletionAscentShortcut_iff currentInputs.jungle commonInitial).mpr stop
  have rejected : deletionAscentShortcut currentInputs.jungle commonInitial = false := by decide
  rw [rejected] at accepted
  contradiction

theorem commonInitialShape : DeletionAscentShape currentInputs.jungle .h .h commonInitial := by
  have proper : ∀ key parent, repairedHeaders key = some parent → currentInputs.jungle.Anc parent key ∧ parent ≠ key := by
    intro key parent link
    apply repairProper key parent
    rw [repairedHeaders_eq]
    exact link
  have guarded : ∀ key, key ∈ [Vertex.a] → repairedHeaders key = some .h := by
    intro key queued
    have same := List.mem_singleton.mp queued
    subst key
    decide
  exact initializeDeletionAscent_shape currentInputs commonQuery .h repairedHeaders [Vertex.a] proper guarded

theorem commonSweepRun : DeletionSweepRun currentInputs commonQuery .h .h commonInitial commonSwept 1 :=
  DeletionSweepRun.pop (DeletionSweepRun.refl commonInitial) .k (by decide)

theorem commonAscentRun : DeletionAscentRun currentInputs commonQuery .h .h commonInitial commonAscent 1 1 :=
  DeletionAscentRun.finish_none commonNotStop commonSweepRun commonSweptQueue (by decide)

theorem commonSweepExecuted (enclosing : currentInputs.jungle.Anc .h .h)
    (shape : DeletionSweepShape currentInputs.jungle .h .h commonInitial) :
    executeDeletionSweep currentInputs currentRegistered commonQuery .h .h enclosing commonInitial shape = commonSwept := by
  refine (executeDeletionSweep_pop currentInputs currentRegistered commonQuery .h .h enclosing commonInitial shape .k [] commonInitialQueue (by decide)).trans ?_
  exact executeDeletionSweep_empty currentInputs currentRegistered commonQuery .h .h enclosing commonSwept _ commonSweptQueue

theorem commonAscentExecuted (shape : DeletionAscentShape currentInputs.jungle .h .h commonInitial) :
    executeDeletionAscent currentInputs currentRegistered commonQuery .h .h commonInitial shape = commonAscent := by
  rw [executeDeletionAscent]
  split
  · rename_i stop
    exact False.elim (commonNotStop ((deletionAscentShortcut_iff currentInputs.jungle commonInitial).mp stop))
  · dsimp only
    split
    · simp only [commonSweepExecuted]
      rfl
    · rename_i parent next
      simp only [commonSweepExecuted] at next
      have absent : commonSwept.headers .h = none := by decide
      rw [absent] at next
      contradiction

def commonReleaseInitial : DeletionReleaseState Vertex := deletionReleaseStateOfSweep commonSwept

def commonReleasedFirst : DeletionReleaseState Vertex :=
  deletionReleasePop currentInputs commonQuery .h none commonSwept.body commonReleaseInitial .a

def commonReleased : DeletionReleaseState Vertex :=
  deletionReleasePop currentInputs commonQuery .h none commonSwept.body commonReleasedFirst .b

theorem commonReleaseInitialQueue : commonReleaseInitial.queue = [Vertex.a] := by decide

theorem commonReleasedFirstQueue : commonReleasedFirst.queue = [Vertex.b] := by decide

theorem commonReleasedQueue : commonReleased.queue = [] := by decide

theorem commonReleaseRun : DeletionReleaseRun currentInputs commonQuery .h none commonSwept.body commonReleaseInitial commonReleased [Vertex.b, .a] :=
  DeletionReleaseRun.pop (DeletionReleaseRun.pop (DeletionReleaseRun.refl commonReleaseInitial) .a (by decide)) .b (by decide)

theorem commonReleaseExecuted (enclosing : DeletionReleaseDestination currentInputs.jungle .h none)
    (different : (none : Option Vertex) ≠ some .h)
    (shape : DeletionReleaseShape currentInputs.jungle .h commonSwept.body commonReleaseInitial) :
    executeDeletionRelease currentInputs currentRegistered commonQuery .h none commonSwept.body
      enclosing different commonReleaseInitial shape = commonReleased := by
  refine (executeDeletionRelease_pop currentInputs currentRegistered commonQuery .h none commonSwept.body enclosing different
    commonReleaseInitial shape .a [] commonReleaseInitialQueue (by decide)).trans ?_
  refine (executeDeletionRelease_pop currentInputs currentRegistered commonQuery .h none commonSwept.body enclosing different
    commonReleasedFirst _ .b [] commonReleasedFirstQueue (by decide)).trans ?_
  exact executeDeletionRelease_empty currentInputs currentRegistered commonQuery .h none commonSwept.body enclosing different
    commonReleased _ commonReleasedQueue

theorem commonContinuationExecuted : executeDeletionAscentRelease currentInputs currentRegistered commonQuery .h commonInitial
    commonInitialShape commonNotStop = commonReleased := by
  unfold executeDeletionAscentRelease
  simp only [commonAscentExecuted]
  exact commonReleaseExecuted _ _ _

theorem commonActualNotStop :
    let query := fun key => findLoopHead currentInputs.jungle committed.headers repairedStrict key .h
    ¬ DeletionSweepShortcut currentInputs.jungle
      (initializeDeletionSweep currentInputs query .h .h committed.headers [] [query Vertex.a]) := by
  dsimp only
  change ¬ DeletionSweepShortcut currentInputs.jungle
    (initializeDeletionSweep currentInputs (fun key => findLoopHead currentInputs.jungle committed.headers repairedStrict key .h)
      .h .h committed.headers [] [(fun key => findLoopHead currentInputs.jungle committed.headers repairedStrict key .h) .a])
  rw [commonQueryActual, repairedHeaders_eq]
  have source : commonQuery .a = .a := by decide
  rw [source]
  exact commonNotStop

def candidateContinuation : DeletionReleaseState Vertex :=
  executeSourceDeletionRepairCommonNormal currentInputs currentRegistered committed.headers repairProper
    .a .y .h backCross commonSelected commonActualNotStop

theorem candidateContinuationExecuted : candidateContinuation = commonReleased := by
  unfold candidateContinuation executeSourceDeletionRepairCommonNormal executeSourceDeletionNormal
  have sourceActual (strict : StrictHeaders currentInputs.jungle repairedHeaders) :
      findLoopHead currentInputs.jungle repairedHeaders strict .a .h = .a := by
    rw [findLoopHead_evaluate]
    decide
  simp only [commonQueryActual]
  simp only [repairedHeaders_eq]
  simp only [sourceActual]
  exact commonContinuationExecuted

theorem commonFinalHeaders : commonReleased.headers = currentOracle.headers := by
  funext key
  cases key <;> decide

theorem candidateFinalHeaders : candidateContinuation.headers = currentOracle.headers := by
  rw [candidateContinuationExecuted]
  exact commonFinalHeaders

theorem committedCurrentTypes : committed.types = currentOracle.types := by
  funext key
  cases key <;> decide

theorem committedCurrentCounts : CountsExact currentInputs.vertices committed := by
  rfl

def candidateState : MaintainedState Vertex := { committed with headers := candidateContinuation.headers }

theorem candidateInvariant : MaintainedInvariant currentInputs candidateState :=
  ⟨⟨currentOracle, currentCollapse, candidateFinalHeaders, committedCurrentTypes⟩, committedCurrentCounts⟩

theorem candidateR123 : MaintainedInvariant currentInputs candidateState ∧ DominanceNested currentInputs candidateState ∧
    ∃ oracle, collapse currentInputs = some oracle ∧ candidateState.headers = oracle.headers ∧
      TypesCountsExact currentInputs candidateState oracle.bodies :=
  ⟨candidateInvariant, forest_exact_dominance_nested currentInputs currentRegistered currentUnique candidateState candidateInvariant.1,
    maintained_types_counts_exact currentInputs currentRegistered currentUnique candidateState candidateInvariant⟩

/-- The computed candidate policy repairs the established finite R1 failure
with the original graph/DFS data, actual old state, successful repair and
unchanged source sweep/release operations. -/
theorem candidateResolvesCounterexample :
    chooseDeletionHeader currentInputs.jungle committed.headers repairedStrict .a .y
      (sourceDeletionBackCross currentInputs.jungle .a .y) = some (.k, [Vertex.a]) ∧
    chooseDeletionHeaderRepairAware currentInputs.jungle committed.headers repairedStrict .a .y true
      (sourceDeletionBackCross currentInputs.jungle .a .y) = some (.h, [Vertex.a]) ∧
    ¬ MaintainedInvariant currentInputs completedState ∧ MaintainedInvariant currentInputs candidateState ∧
    candidateContinuation = commonReleased ∧ commonReleased.queue = [] :=
  ⟨actualDispatch, candidateSelection, completedNotInvariant, candidateInvariant, candidateContinuationExecuted, commonReleasedQueue⟩

end LNF.DeletionSelectionReview
