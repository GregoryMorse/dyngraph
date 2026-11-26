module

public import LNF.JungleIntervals
public import LNF.Reducible.FiniteRepairExecution
public import LNF.Reducible.DeletionPhysicalRelease
import all Init.Data.List.Sort.Basic

@[expose] public section

/-! Finite six-vertex review of the literal repaired TREE back-cross deletion.
Old and current graph validity, accepted static computations, actual repair,
and completed source execution are proved from arithmetic data. No correct
current forest, accepted run, or completed caller is an input assumption. -/

set_option autoImplicit false
namespace LNF.DeletionReleaseReview
open LNF Reducible ReducibleFlow.Formal

inductive Vertex where
  | h | k | a | z | y | b
  deriving DecidableEq, Repr

local instance vertexForall (p : Vertex → Prop) [DecidablePred p] : Decidable (∀ v, p v) :=
  decidable_of_iff (p .h ∧ p .k ∧ p .a ∧ p .z ∧ p .y ∧ p .b) (by
    constructor
    · rintro ⟨hh, hk, ha, hz, hy, hb⟩ v
      cases v <;> assumption
    · intro all
      exact ⟨all .h, all .k, all .a, all .z, all .y, all .b⟩)

local instance vertexExists (p : Vertex → Prop) [DecidablePred p] : Decidable (∃ v, p v) :=
  decidable_of_iff (p .h ∨ p .k ∨ p .a ∨ p .z ∨ p .y ∨ p .b) (by
    constructor
    · intro one
      rcases one with hh | hk | ha | hz | hy | hb
      · exact ⟨.h, hh⟩
      · exact ⟨.k, hk⟩
      · exact ⟨.a, ha⟩
      · exact ⟨.z, hz⟩
      · exact ⟨.y, hy⟩
      · exact ⟨.b, hb⟩
    · rintro ⟨v, included⟩
      cases v <;> simp only [included, true_or, or_true])

local instance optionForall (p : Option Vertex → Prop) [DecidablePred p] : Decidable (∀ v, p v) :=
  decidable_of_iff (p none ∧ ∀ v : Vertex, p (some v)) (by
    constructor
    · rintro ⟨root, real⟩ v
      cases v with
      | none => exact root
      | some v => exact real v
    · intro all
      exact ⟨all none, fun v => all (some v)⟩)

def vertices : List Vertex := [.h, .k, .a, .z, .y, .b]

def oldParent : Vertex → Option Vertex
  | .h => none
  | .k => some .h
  | .a => some .k
  | .z => some .k
  | .y => some .a
  | .b => some .k

def currentParent : Vertex → Option Vertex
  | .y => some .k
  | v => oldParent v

def oldPre : Option Vertex → Nat
  | none => 0
  | some .h => 1
  | some .k => 2
  | some .a => 3
  | some .z => 7
  | some .y => 4
  | some .b => 9

def oldPost : Option Vertex → Nat
  | none => 13
  | some .h => 12
  | some .k => 11
  | some .a => 6
  | some .z => 8
  | some .y => 5
  | some .b => 10

def currentPre : Option Vertex → Nat
  | none => 0
  | some .h => 1
  | some .k => 2
  | some .a => 5
  | some .z => 7
  | some .y => 3
  | some .b => 9

def currentPost : Option Vertex → Nat
  | none => 13
  | some .h => 12
  | some .k => 11
  | some .a => 6
  | some .z => 8
  | some .y => 4
  | some .b => 10

def oldData : IntervalTreeData Vertex where
  parent := oldParent
  pre := oldPre
  post := oldPost
  interval_valid := by decide
  pre_injective := by decide
  post_injective := by decide
  interval_laminar := by decide
  events_distinct := by decide
  parent_strict := by decide
  parent_inside := by decide
  root_inside := by decide
  parent_cover := by decide

def currentData : IntervalTreeData Vertex where
  parent := currentParent
  pre := currentPre
  post := currentPost
  interval_valid := by decide
  pre_injective := by decide
  post_injective := by decide
  interval_laminar := by decide
  events_distinct := by decide
  parent_strict := by decide
  parent_inside := by decide
  root_inside := by decide
  parent_cover := by decide

def oldJungle : Jungle Vertex := oldData.toJungle
def currentJungle : Jungle Vertex := currentData.toJungle

def oldEdge : Vertex → Vertex → Bool
  | .h, .k => true
  | .k, .a => true
  | .a, .y => true
  | .k, .z => true
  | .z, .y => true
  | .y, .k => true
  | .k, .h => true
  | .k, .y => true
  | .k, .b => true
  | .b, .a => true
  | _, _ => false

def currentEdge (source target : Vertex) : Bool :=
  if source = .a ∧ target = .y then false else oldEdge source target

def oldInputs : CollapseInputs Vertex := ⟨vertices, oldEdge, oldJungle⟩
def currentInputs : CollapseInputs Vertex := ⟨vertices, currentEdge, currentJungle⟩
def moved : List Vertex := [.y]

theorem registered : ∀ v, v ∈ vertices := by decide
theorem unique : vertices.Nodup := by decide

/-- Arithmetic edge classes suffice for the actual augmented configuration. -/
theorem input_valid_of_intervals (I : CollapseInputs Vertex)
    (realTree : ∀ source target, I.jungle.realTreeEdge source target → I.edge source target = true)
    (classes : ∀ source target, I.edge source target = true →
      (I.jungle.pre (some source) ≤ I.jungle.pre (some target) ∧ I.jungle.post (some target) ≤ I.jungle.post (some source)) ∨
      (I.jungle.pre (some target) ≤ I.jungle.pre (some source) ∧ I.jungle.post (some source) ≤ I.jungle.post (some target)) ∨
      I.jungle.post (some target) < I.jungle.pre (some source)) : ValidInput I := by
  constructor
  · exact realTree
  · intro source target edge
    rcases edge with ⟨realSource, realTarget, rfl, rfl, real⟩ | ⟨rfl, realTarget, rfl, _⟩
    · rcases classes realSource realTarget real with forward | back | cross
      · exact Or.inl ((I.jungle.ancestry_intervals _ _).mpr forward)
      · exact Or.inr (Or.inl ((I.jungle.ancestry_intervals _ _).mpr back))
      · exact Or.inr (Or.inr cross)
    · exact Or.inl (I.jungle.spans realTarget)

theorem oldValid : ValidInput oldInputs := input_valid_of_intervals oldInputs (by decide) (by decide)
theorem currentValid : ValidInput currentInputs := input_valid_of_intervals currentInputs (by decide) (by decide)

theorem single_edge_deletion (source target : Vertex) :
    currentInputs.edge source target = if source = .a ∧ target = .y then false else oldInputs.edge source target := rfl

theorem deleted_tree_edge : oldJungle.realTreeEdge .a .y ∧ oldInputs.edge .a .y = true ∧ currentInputs.edge .a .y = false := by decide

theorem moved_old_subtree : ∀ v, v ∈ moved ↔ oldJungle.Anc .y v := by
  intro v
  rw [ancestor_iff_interval]
  cases v <;> decide

theorem region : SubtreeRegion oldJungle currentJungle (fun v => v ∈ moved) :=
  Or.inl ⟨.y, moved_old_subtree⟩

theorem parents : ∀ v, v ∉ moved → oldJungle.parent v = currentJungle.parent v := by decide

theorem oldRegistered : ∀ v, v ∈ oldInputs.vertices := registered
theorem currentRegistered : ∀ v, v ∈ currentInputs.vertices := registered
theorem currentUnique : currentInputs.vertices.Nodup := unique
theorem oldUnique : oldInputs.vertices.Nodup := unique
theorem inputRegion : SubtreeRegion oldInputs.jungle currentInputs.jungle (fun v => v ∈ moved) := region
theorem inputParents : ∀ v, v ∉ moved → oldInputs.jungle.parent v = currentInputs.jungle.parent v := parents

/-- Extracting an accepted computation preserves its actual returned value. -/
theorem get_result {T : Type} (value : Option T) (accepted : value.isSome = true) :
    value = some (value.get accepted) := by
  cases value with
  | none => simp at accepted
  | some result => rfl

theorem oldOrder : reversePreorder oldInputs = [Vertex.b, .z, .y, .a, .k, .h] := by
  simp [reversePreorder, oldInputs, vertices, oldJungle, oldData, IntervalTreeData.toJungle, oldPre, List.mergeSort]

theorem currentOrder : reversePreorder currentInputs = [Vertex.b, .z, .a, .y, .k, .h] := by
  simp [reversePreorder, currentInputs, vertices, currentJungle, currentData, IntervalTreeData.toJungle, currentPre, List.mergeSort]

/-- The following finite computations are reduced by Lean's kernel. -/
theorem oldAccepted : (initializeMaintained oldInputs).isSome = true := by
  rw [initializeMaintained, collapse, oldOrder, collapseStages_eq_fuel]
  decide

def oldExecution : Option (MaintainedState Vertex) :=
  (collapseStagesFuel oldInputs [Vertex.b, .z, .y, .a, .k, .h] initialState).map (maintainedOfCollapse vertices)

theorem oldExecutionAccepted : oldExecution.isSome = true := by decide

def oldState : MaintainedState Vertex := oldExecution.get oldExecutionAccepted

theorem oldInitialized : initializeMaintained oldInputs = some oldState := by
  rw [initializeMaintained, collapse, oldOrder, collapseStages_eq_fuel]
  exact get_result _ oldExecutionAccepted

theorem oldInvariant : MaintainedInvariant oldInputs oldState :=
  initializeMaintained_invariant oldInputs oldInitialized

theorem oldForest : ForestExact oldInputs oldState := oldInvariant.1

theorem oldR123 : ForestExact oldInputs oldState ∧ DominanceNested oldInputs oldState ∧
    ∃ result, collapse oldInputs = some result ∧ oldState.headers = result.headers ∧
      TypesCountsExact oldInputs oldState result.bodies :=
  initializeMaintained_r1_r2_r3 oldInputs oldRegistered oldUnique oldInitialized

theorem oldStrict : StrictHeaders oldJungle oldState.headers :=
  maintained_strict_headers oldInputs oldRegistered oldUnique oldState oldForest

def oldHeaders : Vertex → Option Vertex
  | .h => none
  | .k => some .h
  | _ => some .k

def oldTypes : Vertex → LoopType
  | .h | .k => .reducible
  | _ => .nonheader

theorem oldHeaders_eq : oldState.headers = oldHeaders := by
  funext v
  cases v <;> decide

theorem oldTypes_eq : oldState.types = oldTypes := by
  funext v
  cases v <;> decide

theorem currentAccepted : (collapse currentInputs).isSome = true := by
  rw [collapse, currentOrder, collapseStages_eq_fuel]
  decide

def currentExecution : Option (CollapseState Vertex) :=
  collapseStagesFuel currentInputs [Vertex.b, .z, .a, .y, .k, .h] initialState

theorem currentExecutionAccepted : currentExecution.isSome = true := by decide

def currentOracle : CollapseState Vertex := currentExecution.get currentExecutionAccepted

theorem currentCollapse : collapse currentInputs = some currentOracle := by
  rw [collapse, currentOrder, collapseStages_eq_fuel]
  exact get_result _ currentExecutionAccepted

def affected : List Vertex :=
  affectedSet oldJungle currentJungle oldState.headers
    oldStrict
    oldState.types vertices moved

theorem affectedValues : affected = [Vertex.k] := by
  rw [affected, affectedSet_eq_fuel, oldHeaders_eq, oldTypes_eq]
  decide

theorem reattachmentValues : reattachmentCandidates currentJungle vertices moved = [Vertex.k, .h] := by
  rw [reattachmentCandidates, sharedAncestorWalks_eq_fuel]
  decide

/-- This is the actual computed K, including any repeated candidates. -/
def candidates : List Vertex :=
  repairCandidates oldJungle currentJungle oldState.headers
    oldStrict
    oldState.types vertices moved

theorem candidateValues : candidates = [Vertex.y, .k, .k, .h] := by
  unfold candidates
  rw [repairCandidates]
  change recomputeCandidates currentJungle vertices moved affected ++
    reattachmentCandidates currentJungle vertices moved = _
  rw [affectedValues, reattachmentValues]
  simp [recomputeCandidates, reversePreorder, vertices, moved,
    currentJungle, currentData, IntervalTreeData.toJungle, currentPre, List.mergeSort]

def repairExecution : Option (RepairResult Vertex) :=
  rehangRepairFuel oldInputs currentInputs oldHeaders oldTypes moved [Vertex.k] [Vertex.y, .k, .k, .h]

theorem repairExecutionAccepted : repairExecution.isSome = true := by decide

def repairRun : Option (RepairResult Vertex) :=
  rehangRepair oldInputs currentInputs oldRegistered oldUnique currentRegistered oldState oldForest moved inputRegion inputParents

theorem repairRunExact : repairRun = repairExecution := by
  unfold repairRun
  rw [rehangRepair_evaluate]
  change rehangRepairFuel oldInputs currentInputs oldState.headers oldState.types moved affected candidates = _
  rw [affectedValues, candidateValues, oldHeaders_eq, oldTypes_eq]
  rfl

theorem repairAccepted : repairRun.isSome = true := by
  rw [repairRunExact]
  exact repairExecutionAccepted

def repairResult : RepairResult Vertex := repairExecution.get repairExecutionAccepted

theorem repairSuccess :
    rehangRepair oldInputs currentInputs oldRegistered oldUnique currentRegistered oldState oldForest moved inputRegion inputParents =
      some repairResult := by
  change repairRun = some repairResult
  rw [repairRunExact]
  exact get_result _ repairExecutionAccepted

def committed : MaintainedState Vertex :=
  commitOverlay repairResult.overlay repairResult.demotions (fun v => currentEdge v v) oldState

def repairedHeaders : Vertex → Option Vertex
  | .h => none
  | .k | .a | .b => some .h
  | .z | .y => some .k

def oracleHeaders : Vertex → Option Vertex
  | .k => some .h
  | .z | .y => some .k
  | _ => none

theorem repairedHeaders_eq : committed.headers = repairedHeaders := by
  funext v
  cases v <;> decide

theorem oracleHeaders_eq : currentOracle.headers = oracleHeaders := by
  funext v
  cases v <;> decide

theorem currentHU : HUreducible (collapseGraph currentInputs) none := by
  apply Classical.byContradiction
  intro nonHU
  have rejected := (collapse_rejection_iff_not_hu currentInputs currentValid currentRegistered currentUnique).mpr nonHU
  rw [currentCollapse] at rejected
  contradiction

theorem oldHU : HUreducible (collapseGraph oldInputs) none := by
  apply Classical.byContradiction
  intro nonHU
  have rejected := (collapse_rejection_iff_not_hu oldInputs oldValid oldRegistered oldUnique).mpr nonHU
  have success : (collapse oldInputs).isSome = true := by
    rw [collapse, oldOrder, collapseStages_eq_fuel]
    decide
  rw [rejected] at success
  contradiction

theorem backCross : sourceDeletionBackCross currentInputs.jungle .a .y = true := by decide

theorem repairProper : ∀ key parent, committed.headers key = some parent →
    currentInputs.jungle.Anc parent key ∧ parent ≠ key := by
  have checked : ∀ key parent, repairedHeaders key = some parent →
      (currentPre (some parent) ≤ currentPre (some key) ∧ currentPost (some key) ≤ currentPost (some parent)) ∧ parent ≠ key := by decide
  intro key parent link
  rw [repairedHeaders_eq] at link
  exact ⟨(ancestor_iff_interval currentInputs.jungle parent key).mpr (checked key parent link).1, (checked key parent link).2⟩

theorem repairedStrict : StrictHeaders currentInputs.jungle committed.headers :=
  deletionAscent_initial_strict currentInputs.jungle committed.headers repairProper

def query (key : Vertex) : Vertex :=
  findLoopHeadFuel currentInputs.jungle repairedHeaders (currentInputs.jungle.pre (some key) + 1) key .k

theorem queryActual : (fun key => findLoopHead currentInputs.jungle committed.headers repairedStrict key .k) = query := by
  funext key
  rw [findLoopHead_evaluate, repairedHeaders_eq]
  rfl

theorem selected : firstAncestorHeader currentInputs.jungle committed.headers repairedStrict .a .y = some .k := by
  unfold firstAncestorHeader
  have link : committed.headers .y = some .k := by decide
  rw [link]
  exact seekHeader_found currentInputs.jungle committed.headers repairedStrict _ .k (by decide)

theorem actualDispatch : chooseDeletionHeader currentInputs.jungle committed.headers repairedStrict .a .y
    (sourceDeletionBackCross currentInputs.jungle .a .y) = some (.k, [.a]) := by
  rw [backCross, chooseDeletionHeader_backcross, selected]
  have source : findLoopHead currentInputs.jungle committed.headers repairedStrict .a .k = .a := by
    change (fun key => findLoopHead currentInputs.jungle committed.headers repairedStrict key .k) .a = .a
    rw [queryActual]
    decide
  simp only [Option.map_some, source]

theorem oldWasForward : decide (classify oldJungle Vertex.a Vertex.y = .forward) = false := by
  have tree := (classify_tree_iff oldJungle Vertex.a Vertex.y).mpr deleted_tree_edge.1
  simp [tree]

theorem earlyGuards : executeDeletionPostRepairEarlyGuards currentInputs.jungle committed .a .y
    (decide (classify oldJungle Vertex.a Vertex.y = .forward)) = none := by
  rw [oldWasForward]
  decide

def initial : DeletionSweepState Vertex :=
  initializeDeletionSweep currentInputs query .k .k repairedHeaders [] [Vertex.a]

def firstPop : DeletionSweepState Vertex := deletionSweepPop currentInputs query .k .k initial .y

def firstSwept : DeletionSweepState Vertex := deletionSweepPop currentInputs query .k .k firstPop .z

def outerInitial : DeletionSweepState Vertex := deletionAscentReseed currentInputs query .k .h firstSwept

def outerSwept : DeletionSweepState Vertex := deletionSweepPop currentInputs query .k .h outerInitial .k

theorem initialQueue : initial.queue = [Vertex.y] := by decide

theorem firstPopQueue : firstPop.queue = [Vertex.z] := by decide

theorem firstSweptQueue : firstSwept.queue = [] := by decide

theorem outerInitialQueue : outerInitial.queue = [Vertex.k] := by decide

theorem outerSweptQueue : outerSwept.queue = [] := by decide

theorem firstSweepRun : DeletionSweepRun currentInputs query .k .k initial firstSwept 2 :=
  DeletionSweepRun.pop (DeletionSweepRun.pop (DeletionSweepRun.refl initial) .y (by decide)) .z (by decide)

theorem outerSweepRun : DeletionSweepRun currentInputs query .k .h outerInitial outerSwept 1 :=
  DeletionSweepRun.pop (DeletionSweepRun.refl outerInitial) .k (by decide)

theorem firstNotStop : ¬ DeletionSweepShortcut currentInputs.jungle initial := by
  intro stop
  have accepted := (deletionAscentShortcut_iff currentInputs.jungle initial).mpr stop
  have rejected : deletionAscentShortcut currentInputs.jungle initial = false := by decide
  rw [rejected] at accepted
  contradiction

theorem outerNotStop : ¬ DeletionSweepShortcut currentInputs.jungle outerInitial := by
  intro stop
  have accepted := (deletionAscentShortcut_iff currentInputs.jungle outerInitial).mpr stop
  have rejected : deletionAscentShortcut currentInputs.jungle outerInitial = false := by decide
  rw [rejected] at accepted
  contradiction

def ascent : DeletionAscentResult Vertex := ⟨none, outerSwept⟩

theorem ascentRun : DeletionAscentRun currentInputs query .k .k initial ascent 2 3 := by
  exact DeletionAscentRun.ascend firstNotStop firstSweepRun firstSweptQueue (by decide) (by decide)
    (DeletionAscentRun.finish_none outerNotStop outerSweepRun outerSweptQueue (by decide))

def releaseInitial : DeletionReleaseState Vertex := deletionReleaseStateOfSweep outerSwept

def released : DeletionReleaseState Vertex :=
  deletionReleasePop currentInputs query .k none outerSwept.body releaseInitial .a

theorem releaseRun : DeletionReleaseRun currentInputs query .k none outerSwept.body releaseInitial released [Vertex.a] :=
  DeletionReleaseRun.pop (DeletionReleaseRun.refl releaseInitial) .a (by decide)

theorem releaseQueueEmpty : released.queue = [] := by decide

theorem unreleasedPredecessor : currentEdge Vertex.b Vertex.a = true ∧ query .b = .b ∧
    releaseInitial.headers .b = some .h ∧ .b ∉ outerSwept.body ∧
    .b ∉ deletionSweepPredKeys currentInputs query .k .k released.headers outerSwept.body .a := by decide

theorem finalGhost : released.headers .b = some .h ∧ currentOracle.headers .b = none := by decide

def finalState : MaintainedState Vertex := { committed with headers := released.headers }

theorem finalNotForestExact : ¬ ForestExact currentInputs finalState := by
  rintro ⟨oracle, success, headers, _⟩
  have same : oracle = currentOracle := Option.some.inj (success.symm.trans currentCollapse)
  subst oracle
  have atVertex := congrFun headers Vertex.b
  change released.headers .b = currentOracle.headers .b at atVertex
  rw [finalGhost.1, finalGhost.2] at atVertex
  contradiction

theorem finalNotInvariant : ¬ MaintainedInvariant currentInputs finalState :=
  fun invariant => finalNotForestExact invariant.1

theorem initialPhysicalShape : DeletionAscentPhysicalShape currentInputs.jungle .k .k initial := by
  have shape := initializeDeletionAscent_backcross_shape currentInputs committed.headers repairProper
    .a .y .k backCross selected
  change DeletionAscentPhysicalShape currentInputs.jungle .k .k
    (initializeDeletionSweep currentInputs (fun key => findLoopHead currentInputs.jungle committed.headers repairedStrict key .k)
      .k .k committed.headers [] [(fun key => findLoopHead currentInputs.jungle committed.headers repairedStrict key .k) .a]) at shape
  rw [queryActual, repairedHeaders_eq] at shape
  have source : query .a = .a := by decide
  rw [source] at shape
  exact shape

theorem firstSweepExecuted (enclosing : currentInputs.jungle.Anc .k .k)
    (shape : DeletionSweepShape currentInputs.jungle .k .k initial) :
    executeDeletionSweep currentInputs currentRegistered query .k .k enclosing initial shape = firstSwept := by
  refine (executeDeletionSweep_pop currentInputs currentRegistered query .k .k enclosing initial shape .y [] initialQueue (by decide)).trans ?_
  refine (executeDeletionSweep_pop currentInputs currentRegistered query .k .k enclosing firstPop _ .z [] firstPopQueue (by decide)).trans ?_
  exact executeDeletionSweep_empty currentInputs currentRegistered query .k .k enclosing firstSwept _ firstSweptQueue

theorem outerSweepExecuted (enclosing : currentInputs.jungle.Anc .h .k)
    (shape : DeletionSweepShape currentInputs.jungle .k .h outerInitial) :
    executeDeletionSweep currentInputs currentRegistered query .k .h enclosing outerInitial shape = outerSwept := by
  rw [executeDeletionSweep_pop currentInputs currentRegistered query .k .h enclosing outerInitial shape .k [] outerInitialQueue (by decide)]
  apply executeDeletionSweep_empty
  exact outerSweptQueue

theorem outerAscentExecuted (shape : DeletionAscentPhysicalShape currentInputs.jungle .k .h outerInitial) :
    executeDeletionAscentPhysical currentInputs currentRegistered query .k .h outerInitial shape = ascent := by
  rw [executeDeletionAscentPhysical]
  split
  · rename_i stop
    exact False.elim (outerNotStop ((deletionAscentShortcut_iff currentInputs.jungle outerInitial).mp stop))
  · dsimp only
    split
    · simp only [outerSweepExecuted]
      rfl
    · rename_i parent next
      simp only [outerSweepExecuted] at next
      have absent : outerSwept.headers .h = none := by decide
      rw [absent] at next
      contradiction

theorem ascentExecuted (shape : DeletionAscentPhysicalShape currentInputs.jungle .k .k initial) :
    executeDeletionAscentPhysical currentInputs currentRegistered query .k .k initial shape = ascent := by
  rw [executeDeletionAscentPhysical]
  split
  · rename_i stop
    exact False.elim (firstNotStop ((deletionAscentShortcut_iff currentInputs.jungle initial).mp stop))
  · dsimp only
    split
    · rename_i next
      simp only [firstSweepExecuted] at next
      have link : firstSwept.headers .k = some .h := by decide
      rw [link] at next
      contradiction
    · rename_i parent next
      simp only [firstSweepExecuted] at next
      have link : firstSwept.headers .k = some .h := by decide
      have same : Vertex.h = parent := Option.some.inj (link.symm.trans next)
      subst parent
      split
      · rename_i pendingEmpty
        simp only [firstSweepExecuted] at pendingEmpty
        have nonempty : firstSwept.remaining ≠ [] := by decide
        exact False.elim (nonempty pendingEmpty)
      · simp only [firstSweepExecuted]
        exact outerAscentExecuted _

theorem releaseExecuted (enclosing : DeletionReleaseDestination currentInputs.jungle .k none)
    (different : (none : Option Vertex) ≠ some .k)
    (shape : DeletionReleasePhysicalShape currentInputs.jungle .k outerSwept.body releaseInitial)
    (atMostOne : releaseInitial.queue.length ≤ 1) :
    executeDeletionReleasePhysicalSingleton currentInputs currentRegistered query .k none outerSwept.body
      enclosing different releaseInitial shape atMostOne = released := by
  rw [executeDeletionReleasePhysicalSingleton]
  apply executeDeletionRelease_empty
  exact releaseQueueEmpty

theorem physicalContinuationExecuted :
    executeDeletionPhysicalAscentRelease currentInputs currentRegistered query .k initial initialPhysicalShape
      (by decide) firstNotStop = released := by
  unfold executeDeletionPhysicalAscentRelease
  simp only [ascentExecuted]
  exact releaseExecuted _ _ _ _

theorem actualFirstNotStop :
    let query := fun key => findLoopHead currentInputs.jungle committed.headers repairedStrict key .k
    ¬ DeletionSweepShortcut currentInputs.jungle
      (initializeDeletionSweep currentInputs query .k .k committed.headers [] [query Vertex.a]) := by
  dsimp only
  change ¬ DeletionSweepShortcut currentInputs.jungle
    (initializeDeletionSweep currentInputs (fun key => findLoopHead currentInputs.jungle committed.headers repairedStrict key .k)
      .k .k committed.headers [] [(fun key => findLoopHead currentInputs.jungle committed.headers repairedStrict key .k) .a])
  rw [queryActual, repairedHeaders_eq]
  have source : query .a = .a := by decide
  rw [source]
  exact firstNotStop

def sourceContinuation : DeletionReleaseState Vertex :=
  executeSourceDeletionBackCrossNormal currentInputs currentRegistered committed.headers repairProper
    .a .y .k backCross selected actualFirstNotStop

theorem actualContinuationExecuted : sourceContinuation = released := by
  unfold sourceContinuation executeSourceDeletionBackCrossNormal
  have sourceActual (strict : StrictHeaders currentInputs.jungle repairedHeaders) :
      findLoopHead currentInputs.jungle repairedHeaders strict .a .k = .a := by
    rw [findLoopHead_evaluate]
    decide
  simp only [queryActual]
  simp only [repairedHeaders_eq]
  simp only [sourceActual]
  exact physicalContinuationExecuted

/-- Forest exactness fails for every maintained array carrying the actual
completed executor's headers, independently of its kinds and counters. -/
theorem completedHeadersFail (state : MaintainedState Vertex)
    (headers : state.headers = sourceContinuation.headers) : ¬ ForestExact currentInputs state := by
  rintro ⟨oracle, success, exactHeaders, _⟩
  have same : oracle = currentOracle := Option.some.inj (success.symm.trans currentCollapse)
  subst oracle
  have atVertex := congrFun exactHeaders Vertex.b
  rw [headers, actualContinuationExecuted, finalGhost.1, finalGhost.2] at atVertex
  contradiction

def completedState : MaintainedState Vertex := { committed with headers := sourceContinuation.headers }

theorem completedNotForestExact : ¬ ForestExact currentInputs completedState :=
  completedHeadersFail completedState rfl

theorem completedNotInvariant : ¬ MaintainedInvariant currentInputs completedState :=
  fun invariant => completedNotForestExact invariant.1

/-- Both event words erase precisely the old target subtree; even all
outside pre/post relative orders agree in this witness. -/
def eventWord (pre post : Option Vertex → Nat) : List (Option Vertex × Bool) :=
  (((none :: vertices.map some).flatMap (fun v => [(v, false), (v, true)])).mergeSort
    (fun left right => decide ((if left.2 then post left.1 else pre left.1) ≤
      (if right.2 then post right.1 else pre right.1)))).filter (fun event => decide (event.1 ≠ some .y))

theorem outsideEventOrder : eventWord oldPre oldPost = eventWord currentPre currentPost := by
  simp [eventWord, vertices, oldPre, oldPost, currentPre, currentPost, List.mergeSort]

/-- A complete legal and executable literal deletion continuation violates
R1 under the paper's DFS contract, successful repair and old R1--R3.
The current oracle is derived from a kernel-reduced accepted computation. -/
theorem deletionCounterexample : ValidInput oldInputs ∧ ValidInput currentInputs ∧
    HUreducible (collapseGraph oldInputs) none ∧ HUreducible (collapseGraph currentInputs) none ∧
    MaintainedInvariant oldInputs oldState ∧
    oldJungle.realTreeEdge .a .y ∧ (∀ v, v ∈ moved ↔ oldJungle.Anc .y v) ∧
    (∀ v, v ∉ moved → oldJungle.parent v = currentInputs.jungle.parent v) ∧
    repairRun = some repairResult ∧
    (∀ source target, currentInputs.edge source target = if source = .a ∧ target = .y then false else oldInputs.edge source target) ∧
    chooseDeletionHeader currentInputs.jungle committed.headers repairedStrict .a .y
      (sourceDeletionBackCross currentInputs.jungle .a .y) = some (.k, [Vertex.a]) ∧
    sourceContinuation = released ∧ ¬ MaintainedInvariant currentInputs completedState ∧
    DeletionAscentRun currentInputs query .k .k initial ascent 2 3 ∧
    DeletionReleaseRun currentInputs query .k none outerSwept.body releaseInitial released [Vertex.a] ∧
    released.queue = [] ∧ ¬ MaintainedInvariant currentInputs finalState :=
  ⟨oldValid, currentValid, oldHU, currentHU, oldInvariant, deleted_tree_edge.1,
    moved_old_subtree, parents, repairSuccess, single_edge_deletion, actualDispatch, actualContinuationExecuted,
    completedNotInvariant, ascentRun, releaseRun, releaseQueueEmpty, finalNotInvariant⟩

end LNF.DeletionReleaseReview
