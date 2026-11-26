module

public import LNF.JungleIntervals
public import LNF.Reducible.FiniteRepairExecution
public import LNF.Reducible.DeletionContributions
import all Init.Data.List.Sort.Basic
import LNF.Reducible.CommitHeaders
import LNF.Reducible.DeletionRepairTypes

@[expose] public section

/-! Kernel-checked five-vertex review of repair-only candidate equality.
All interval/parent inputs are finite checks. Graph validity and the actual
old initialization, repair and current full oracle are derived, not assumed.
The complete deletion caller is a separate remaining program obligation. -/

set_option autoImplicit false
namespace LNF.RepairStageReview
open LNF Reducible ReducibleFlow.Formal

inductive Vertex where
  | h | k | a | z | y
  deriving DecidableEq, Repr

local instance vertexForall (p : Vertex → Prop) [DecidablePred p] : Decidable (∀ v, p v) :=
  decidable_of_iff (p .h ∧ p .k ∧ p .a ∧ p .z ∧ p .y) (by
    constructor
    · rintro ⟨hh, hk, ha, hz, hy⟩ v
      cases v <;> assumption
    · intro all
      exact ⟨all .h, all .k, all .a, all .z, all .y⟩)

local instance vertexExists (p : Vertex → Prop) [DecidablePred p] : Decidable (∃ v, p v) :=
  decidable_of_iff (p .h ∨ p .k ∨ p .a ∨ p .z ∨ p .y) (by
    constructor
    · intro one
      rcases one with hh | hk | ha | hz | hy
      · exact ⟨.h, hh⟩
      · exact ⟨.k, hk⟩
      · exact ⟨.a, ha⟩
      · exact ⟨.z, hz⟩
      · exact ⟨.y, hy⟩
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

def vertices : List Vertex := [.h, .k, .a, .z, .y]

def oldParent : Vertex → Option Vertex
  | .h => none
  | .k => some .h
  | .a => some .k
  | .z => some .k
  | .y => some .a

def currentParent : Vertex → Option Vertex
  | .y => some .z
  | v => oldParent v

def oldPre : Option Vertex → Nat
  | none => 0
  | some .h => 1
  | some .k => 2
  | some .a => 3
  | some .z => 7
  | some .y => 4

def oldPost : Option Vertex → Nat
  | none => 11
  | some .h => 10
  | some .k => 9
  | some .a => 6
  | some .z => 8
  | some .y => 5

def currentPre : Option Vertex → Nat
  | none => 0
  | some .h => 1
  | some .k => 2
  | some .a => 3
  | some .z => 5
  | some .y => 6

def currentPost : Option Vertex → Nat
  | none => 11
  | some .h => 10
  | some .k => 9
  | some .a => 4
  | some .z => 8
  | some .y => 7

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

theorem oldOrder : reversePreorder oldInputs = [Vertex.z, .y, .a, .k, .h] := by
  simp [reversePreorder, oldInputs, vertices, oldJungle, oldData, IntervalTreeData.toJungle, oldPre, List.mergeSort]

theorem currentOrder : reversePreorder currentInputs = [Vertex.y, .z, .a, .k, .h] := by
  simp [reversePreorder, currentInputs, vertices, currentJungle, currentData, IntervalTreeData.toJungle, currentPre, List.mergeSort]

/-- The following finite computations are reduced by Lean's kernel. -/
theorem oldAccepted : (initializeMaintained oldInputs).isSome = true := by
  rw [initializeMaintained, collapse, oldOrder, collapseStages_eq_fuel]
  decide

def oldExecution : Option (MaintainedState Vertex) :=
  (collapseStagesFuel oldInputs [Vertex.z, .y, .a, .k, .h] initialState).map (maintainedOfCollapse vertices)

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
  collapseStagesFuel currentInputs [Vertex.y, .z, .a, .k, .h] initialState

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

theorem reattachmentValues : reattachmentCandidates currentJungle vertices moved = [Vertex.z, .k, .h] := by
  rw [reattachmentCandidates, sharedAncestorWalks_eq_fuel]
  decide

/-- This is the actual computed K, including any repeated candidates. -/
def candidates : List Vertex :=
  repairCandidates oldJungle currentJungle oldState.headers
    oldStrict
    oldState.types vertices moved

theorem candidateValues : candidates = [Vertex.y, .k, .z, .k, .h] := by
  unfold candidates
  rw [repairCandidates]
  change recomputeCandidates currentJungle vertices moved affected ++
    reattachmentCandidates currentJungle vertices moved = _
  rw [affectedValues, reattachmentValues]
  simp [recomputeCandidates, reversePreorder, vertices, moved,
    currentJungle, currentData, IntervalTreeData.toJungle, currentPre, List.mergeSort]

def repairExecution : Option (RepairResult Vertex) :=
  rehangRepairFuel oldInputs currentInputs oldHeaders oldTypes moved [Vertex.k] [Vertex.y, .k, .z, .k, .h]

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

theorem repairRecords : repairResult.overlay.records =
    [(none, [Vertex.y]), (none, [Vertex.a]), (none, [Vertex.z]), (some Vertex.k, [Vertex.y, Vertex.z])] := by decide

theorem repairDemotions : repairResult.demotions = [] := by decide

theorem hSeedless : ∀ key, repairSeedsFuel currentInputs oldHeaders repairResult.overlay .h key = false := by decide

def committed : MaintainedState Vertex :=
  commitOverlay repairResult.overlay repairResult.demotions (fun v => currentEdge v v) oldState

theorem h_candidate : Vertex.h ∈ candidates := by
  rw [candidateValues]
  decide

theorem old_header_a : oldState.headers .a = some .k := by decide

theorem repair_header_a : committed.headers .a = some .h := by decide

theorem current_header_a : currentOracle.headers .a = none := by decide

theorem repair_h_member_a : TransitiveMembers committed.headers .h .a :=
  TransitiveMembers.direct repair_header_a

theorem current_h_not_member_a : ¬ TransitiveMembers currentOracle.headers .h .a := by
  intro member
  cases member with
  | direct edge => simp only [HeaderEdge, current_header_a, reduceCtorEq] at edge
  | inner _ edge => simp only [HeaderEdge, current_header_a, reduceCtorEq] at edge

theorem currentHU : HUreducible (collapseGraph currentInputs) none := by
  apply Classical.byContradiction
  intro nonHU
  have rejected := (collapse_rejection_iff_not_hu currentInputs currentValid currentRegistered currentUnique).mpr nonHU
  rw [currentCollapse] at rejected
  contradiction

/-- Repair-only commit is not the current offline forest, despite an exact
old R1--R3 state and a valid single-tree-edge deletion and reattachment. -/
theorem repair_not_forest_exact : ¬ ForestExact currentInputs committed := by
  rintro ⟨oracle, success, headers, _⟩
  have same : oracle = currentOracle := Option.some.inj (success.symm.trans currentCollapse)
  subst oracle
  have atVertex := congrFun headers Vertex.a
  rw [repair_header_a, current_header_a] at atVertex
  contradiction

/-- The processed candidate h retains a member absent from the full oracle.
The caller's subsequent edge-contribution work is therefore essential even
at a candidate header; repair-only candidate exactness is false. -/
theorem candidate_exactness_fails : Vertex.h ∈ candidates ∧
    ¬ (∀ v, TransitiveMembers committed.headers .h v ↔
      TransitiveMembers currentOracle.headers .h v) := by
  refine ⟨h_candidate, ?_⟩
  intro exactFamilies
  exact current_h_not_member_a ((exactFamilies .a).mp repair_h_member_a)

/-- The generic deletion contribution theorem applies to the concrete
kernel witness and certifies its old-real return through precisely a-y. -/
theorem extra_deleted_edge_certificate :
    Reach (inside (fun source target => oldInputs.edge source target = true) (currentJungle.Anc .h)) .a .a ∧
      inside (fun source target => oldInputs.edge source target = true) (currentJungle.Anc .h) .a .y ∧
      Reach (inside (fun source target => oldInputs.edge source target = true) (currentJungle.Anc .h)) .y .h :=
  deletion_rehangRepair_extra_uses_deleted_edge oldInputs currentInputs oldValid currentValid oldRegistered oldUnique
    currentRegistered currentUnique oldState oldForest moved inputRegion inputParents .a .y single_edge_deletion repairSuccess
    (fun v => currentEdge v v) currentCollapse repair_h_member_a current_h_not_member_a

/-- The actual review repair does satisfy whole current R2 and current
oracle type/count meaning, even though its inherited extra falsifies R1. -/
theorem repair_r2_r3 : DominanceNested currentInputs committed ∧
    TypesCountsExact currentInputs committed currentOracle.bodies := by
  have oldInvariant : MaintainedInvariant oldInputs oldState :=
    initializeMaintained_invariant oldInputs oldInitialized
  obtain ⟨result, success, r2, oracle, oracleRun, r3⟩ :=
    deletion_rehangRepair_r2_r3 oldInputs currentInputs oldValid currentValid oldRegistered oldUnique
      currentRegistered rfl oldState oldInvariant moved inputRegion inputParents .a .y
      (by decide) (by decide) single_edge_deletion currentHU
  have sameResult : result = repairResult := Option.some.inj (success.symm.trans repairSuccess)
  subst result
  have sameOracle : oracle = currentOracle := Option.some.inj (oracleRun.symm.trans currentCollapse)
  subst oracle
  exact ⟨r2, r3⟩

/-- The kernel counterexample pinpoints failed forest equality while both
other repair-stage invariants hold against the actual current input/oracle. -/
theorem repair_r2_r3_not_r1 : DominanceNested currentInputs committed ∧
    TypesCountsExact currentInputs committed currentOracle.bodies ∧ ¬ ForestExact currentInputs committed :=
  ⟨repair_r2_r3.1, repair_r2_r3.2, repair_not_forest_exact⟩

/-- The actual counterexample loses no current oracle member. Its failed
R1 is therefore a retained-extra mismatch, checked by the generic theorem. -/
theorem repair_no_missing (head v : Vertex) (member : TransitiveMembers currentOracle.headers head v) :
    TransitiveMembers committed.headers head v :=
  deletion_rehangRepair_no_missing oldInputs currentInputs oldValid currentValid oldRegistered oldUnique
    currentRegistered currentUnique oldState oldForest moved inputRegion inputParents
    (single_deletion_edge_subset oldInputs currentInputs .a .y single_edge_deletion)
    repairSuccess (fun v => currentEdge v v) currentCollapse member

/-- The actual witness also has complete real entry closure and captures
all current back sources, despite the retained old-return extra at a. -/
theorem repair_complete_entries : FamilyEntries currentInputs committed.headers ∧
    SaturatedBackMembers currentInputs committed.headers := by
  have bounds := deletion_rehangRepair_entries_back oldInputs currentInputs oldValid currentValid oldRegistered oldUnique
    currentRegistered oldState oldForest moved inputRegion inputParents
    (single_deletion_edge_subset oldInputs currentInputs .a .y single_edge_deletion) repairSuccess
  have same := rehangRepair_commit_headers oldInputs currentInputs oldRegistered oldUnique currentRegistered oldState oldForest
    moved inputRegion inputParents repairSuccess (fun v => currentEdge v v)
  unfold committed
  rw [same]
  exact bounds


/-- The generic last-use boundary puts h on y's actual current header chain,
even though a's retained membership at h is absent from that same oracle. -/
theorem extra_on_target_chain : TransitiveMembers currentOracle.headers .h .y ∧
    TransitiveMembers committed.headers .h .y := by
  have chain := deletion_rehangRepair_extra_target_chain oldInputs currentInputs oldValid currentValid oldRegistered oldUnique
    currentRegistered currentUnique oldState oldForest moved inputRegion inputParents .a .y single_edge_deletion repairSuccess
    (fun v => currentEdge v v) currentCollapse repair_h_member_a current_h_not_member_a
  rcases chain with impossible | members
  · contradiction
  · exact members


/-- The source a's own family is already exact, unlike its membership at h. -/
theorem source_family_exact (v : Vertex) : TransitiveMembers committed.headers .a v ↔
    TransitiveMembers currentOracle.headers .a v := by
  constructor
  · intro member
    exact natural_members_captured currentInputs currentRegistered currentUnique currentCollapse
      (deletion_rehangRepair_source_member_natural oldInputs currentInputs oldValid currentValid oldRegistered oldUnique currentRegistered
        oldState oldForest moved inputRegion inputParents .a .y single_edge_deletion repairSuccess (fun v => currentEdge v v) member)
  · exact repair_no_missing .a v

end LNF.RepairStageReview
