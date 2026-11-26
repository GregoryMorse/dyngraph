module

public import LNF.Reducible.DeletionRepairedTreeDriver
import LNF.Reducible.DeletionNonTreeDriver

public section

/-! Complete corrected deletion action at the paper's D1--D3 interface.
D1 is supplied by the two ValidInput proofs. D2 supplies the actual optional
report of the OLD target subtree and unchanged outside parents; D3 supplies
an unchanged jungle, including timestamps, for every non-tree deletion.
The registry and graph predicates specify exactly one ordinary edge removal.
The action computes all repair, cached-class, guard and continuation outcomes.
It does not refine the physical DFS/cache/container/transaction implementation
or prove work bounds. Authoritative sources and verified failures are retained. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Deletion's primitive backend report: stable vertices, exact single-edge
removal, no report precisely on the non-tree/fixed-jungle path, and the full
pre-deletion target subtree on the reported TREE path. No current loop array,
accepted repair, header selection or successful caller output is supplied. -/
@[expose] def DeletionReportContract (old current : CollapseInputs V) (source target : V)
    (moved : Option (List V)) : Prop :=
  current.vertices = old.vertices ∧
    (∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b) ∧
    (moved = none → ¬ old.jungle.realTreeEdge source target ∧ current.jungle = old.jungle) ∧
    (∀ nodes, moved = some nodes → old.jungle.realTreeEdge source target ∧
      (∀ v, v ∈ nodes ↔ old.jungle.Anc target v) ∧
      (∀ v, v ∉ nodes → old.jungle.parent v = current.jungle.parent v))

/-- D3 and the literal edge/registry equations identify the complete current
non-tree input, including jungle timestamps, with the fixed-jungle update. -/
theorem deletionReport_nonTree_current_eq (old current : CollapseInputs V)
    (source target : V) (moved : Option (List V))
    (contract : DeletionReportContract old current source target moved) (report : moved = none) :
    current = withBackEdge old source target false := by
  have vertices := contract.1
  have edges : current.edge = (withBackEdge old source target false).edge :=
    funext (fun a => funext (fun b => contract.2.1 a b))
  have jungle := (contract.2.2.1 report).2
  cases old
  cases current
  dsimp only [withBackEdge] at vertices edges jungle ⊢
  cases vertices
  cases edges
  cases jungle
  rfl

/-- The existing total self/forward/back/cross caller has full current
R1--R3 after transport through D3; its current output forest is a conclusion. -/
theorem deletionReport_nonTree_correct (old current : CollapseInputs V)
    (oldValid : ValidInput old)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (source target : V) (edge : old.edge source target = true)
    (moved : Option (List V)) (contract : DeletionReportContract old current source target moved)
    (report : moved = none) :
    let final := executeSourceDeletionMaintainedNonTree old oldValid oldRegistered oldUnique state oldInvariant
      source target edge (contract.2.2.1 report).1
    MaintainedInvariant current final ∧ DominanceNested current final ∧
      ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers ∧
        TypesCountsExact current final oracle.bodies := by
  have correct := executeSourceDeletionMaintainedNonTree_correct old oldValid oldRegistered oldUnique state oldInvariant
    source target edge (contract.2.2.1 report).1
  dsimp only at correct ⊢
  rw [← deletionReport_nonTree_current_eq old current source target moved contract report] at correct
  exact correct

/-- D1--D3 and the old invariant derive current HU acceptance on every
non-tree deletion. Thus no irreducibility outcome is assumed for this path. -/
theorem deletionReport_nonTree_hu_accepts (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (source target : V) (edge : old.edge source target = true)
    (moved : Option (List V)) (contract : DeletionReportContract old current source target moved)
    (report : moved = none) : HUreducible (collapseGraph current) none := by
  have registered : ∀ v, v ∈ current.vertices := by
    intro v
    rw [contract.1]
    exact oldRegistered v
  have unique : current.vertices.Nodup := by rw [contract.1]; exact oldUnique
  obtain ⟨oracle, executed, _, _⟩ :=
    (deletionReport_nonTree_correct old current oldValid oldRegistered oldUnique state oldInvariant source target edge moved contract report).2.2
  exact collapse_success_augmented_hu current valid registered unique executed

/-- Whole corrected deletion action, dispatched by the actual backend report.
NONE runs the actual total non-tree caller; SOME derives the entire TREE
interface from the old subtree report and runs actual repair/commit/caller. -/
@[expose] def executeSourceDeletionReported (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (source target : V) (edge : old.edge source target = true)
    (moved : Option (List V)) (contract : DeletionReportContract old current source target moved) : Option (MaintainedState V) :=
  have registered : ∀ v, v ∈ current.vertices := by
    intro v
    rw [contract.1]
    exact oldRegistered v
  if report : moved = none then
    some (executeSourceDeletionMaintainedNonTree old oldValid oldRegistered oldUnique state oldInvariant
      source target edge (contract.2.2.1 report).1)
  else
    let nodes := moved.getD []
    have reported : moved = some nodes := by
      cases moved with
      | none => exact False.elim (report rfl)
      | some _ => rfl
    have info := contract.2.2.2 nodes reported
    have region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ nodes) :=
      Or.inl ⟨target, info.2.1⟩
    have targetMoved : target ∈ nodes := (info.2.1 target).mpr (ancestor_refl old.jungle target)
    have oldSubtree : ∀ v, v ∈ nodes → old.jungle.Anc target v :=
      fun v member => (info.2.1 v).mp member
    executeSourceDeletionRepairedTree old current oldValid valid oldRegistered oldUnique registered contract.1 state oldInvariant nodes region info.2.2 source target info.1 targetMoved oldSubtree contract.2.1

/-- Complete rejection equivalence at the actual D1--D3 report interface,
covering self, forward, back, cross and every repaired TREE geometry. -/
theorem executeSourceDeletionReported_none_iff (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (source target : V) (edge : old.edge source target = true)
    (moved : Option (List V)) (contract : DeletionReportContract old current source target moved) :
    executeSourceDeletionReported old current oldValid valid oldRegistered oldUnique state oldInvariant source target edge moved contract = none ↔ ¬ HUreducible (collapseGraph current) none := by
  have registered : ∀ v, v ∈ current.vertices := by
    intro v
    rw [contract.1]
    exact oldRegistered v
  unfold executeSourceDeletionReported
  dsimp only
  split
  · rename_i report
    have reducible := deletionReport_nonTree_hu_accepts old current oldValid valid oldRegistered oldUnique state oldInvariant source target edge moved contract report
    constructor
    · intro impossible
      contradiction
    · intro irreducible
      exact False.elim (irreducible reducible)
  · rename_i notNone
    let nodes := moved.getD []
    have report : moved = some nodes := by
      cases moved with
      | none => exact False.elim (notNone rfl)
      | some _ => rfl
    have info := contract.2.2.2 nodes report
    have region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ nodes) :=
      Or.inl ⟨target, info.2.1⟩
    have targetMoved : target ∈ nodes := (info.2.1 target).mpr (ancestor_refl old.jungle target)
    have oldSubtree : ∀ v, v ∈ nodes → old.jungle.Anc target v :=
      fun v member => (info.2.1 v).mp member
    exact executeSourceDeletionRepairedTree_none_iff old current oldValid valid oldRegistered oldUnique registered contract.1 state oldInvariant nodes region info.2.2 source target info.1 targetMoved oldSubtree contract.2.1

/-- Every actual accepted whole deletion has the full maintained invariant,
R2 dominance/nesting, entire oracle header equality and exact semantic
loop types/counters. No accepted current collapse or wanted forest is input. -/
theorem executeSourceDeletionReported_some_r1_r2_r3 (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (source target : V) (edge : old.edge source target = true)
    (moved : Option (List V)) (contract : DeletionReportContract old current source target moved)
    {final : MaintainedState V}
    (returned : executeSourceDeletionReported old current oldValid valid oldRegistered oldUnique state oldInvariant source target edge moved contract = some final) :
    MaintainedInvariant current final ∧ DominanceNested current final ∧
      ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers ∧
        TypesCountsExact current final oracle.bodies := by
  have registered : ∀ v, v ∈ current.vertices := by
    intro v
    rw [contract.1]
    exact oldRegistered v
  unfold executeSourceDeletionReported at returned
  dsimp only at returned
  split at returned
  · rename_i report
    have same := Option.some.inj returned
    rw [← same]
    exact deletionReport_nonTree_correct old current oldValid oldRegistered oldUnique state oldInvariant source target edge moved contract report
  · rename_i notNone
    let nodes := moved.getD []
    have report : moved = some nodes := by
      cases moved with
      | none => exact False.elim (notNone rfl)
      | some _ => rfl
    have info := contract.2.2.2 nodes report
    have region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ nodes) :=
      Or.inl ⟨target, info.2.1⟩
    have targetMoved : target ∈ nodes := (info.2.1 target).mpr (ancestor_refl old.jungle target)
    have oldSubtree : ∀ v, v ∈ nodes → old.jungle.Anc target v :=
      fun v member => (info.2.1 v).mp member
    exact executeSourceDeletionRepairedTree_some_r1_r2_r3 old current oldValid valid oldRegistered oldUnique registered contract.1 state oldInvariant nodes region info.2.2 source target info.1 targetMoved oldSubtree contract.2.1 returned

/-- Current reducibility gives an actual accepted whole deletion and its
invariant under primitive D1--D3/single-removal/old-invariant hypotheses. -/
theorem executeSourceDeletionReported_hu_accepts (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (source target : V) (edge : old.edge source target = true)
    (moved : Option (List V)) (contract : DeletionReportContract old current source target moved)
    (reducible : HUreducible (collapseGraph current) none) :
    ∃ final, executeSourceDeletionReported old current oldValid valid oldRegistered oldUnique state oldInvariant source target edge moved contract = some final ∧ MaintainedInvariant current final := by
  cases returned : executeSourceDeletionReported old current oldValid valid oldRegistered oldUnique state oldInvariant source target edge moved contract with
  | none =>
    exact False.elim ((executeSourceDeletionReported_none_iff old current oldValid valid oldRegistered oldUnique state oldInvariant source target edge moved contract).mp returned reducible)
  | some final =>
    exact ⟨final, rfl, (executeSourceDeletionReported_some_r1_r2_r3 old current oldValid valid oldRegistered oldUnique state oldInvariant source target edge moved contract returned).1⟩

/-- Actual rejection can occur only on the reported old TREE path, derived
from the completed action rather than supplied as an error-class premise. -/
theorem executeSourceDeletionReported_none_reported_tree (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (source target : V) (edge : old.edge source target = true)
    (moved : Option (List V)) (contract : DeletionReportContract old current source target moved)
    (rejected : executeSourceDeletionReported old current oldValid valid oldRegistered oldUnique state oldInvariant source target edge moved contract = none) :
    ∃ nodes, moved = some nodes ∧ old.jungle.realTreeEdge source target := by
  have irreducible := (executeSourceDeletionReported_none_iff old current oldValid valid oldRegistered oldUnique state oldInvariant source target edge moved contract).mp rejected
  cases report : moved with
  | none => exact False.elim (irreducible (deletionReport_nonTree_hu_accepts old current oldValid valid oldRegistered oldUnique state oldInvariant source target edge moved contract report))
  | some nodes => exact ⟨nodes, rfl, (contract.2.2.2 nodes report).1⟩

/-- Publication wrapper for the complete formal configuration. Its actual
accepted action publishes current graph/jungle/loop arrays together; its
actual rejection returns the literal complete old snapshot. Physical backend
mutation/rollback refinement remains a separate obligation. -/
@[expose] def removeReportedClient (before : ConfigurationState V) (current : CollapseInputs V)
    (oldValid : ValidInput before.input) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (oldInvariant : MaintainedInvariant before.input before.loops)
    (source target : V) (edge : before.input.edge source target = true)
    (moved : Option (List V)) (contract : DeletionReportContract before.input current source target moved) : OperationResult V :=
  match executeSourceDeletionReported before.input current oldValid valid oldRegistered oldUnique before.loops oldInvariant source target edge moved contract with
  | none => { accepted := false, snapshot := before }
  | some final => { accepted := true, snapshot := { input := current, loops := final } }

/-- The formal client's Boolean acceptance is exactly current HU reducibility. -/
theorem removeReportedClient_accepted_iff (before : ConfigurationState V) (current : CollapseInputs V)
    (oldValid : ValidInput before.input) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (oldInvariant : MaintainedInvariant before.input before.loops)
    (source target : V) (edge : before.input.edge source target = true)
    (moved : Option (List V)) (contract : DeletionReportContract before.input current source target moved) :
    (removeReportedClient before current oldValid valid oldRegistered oldUnique oldInvariant source target edge moved contract).accepted = true ↔ HUreducible (collapseGraph current) none := by
  constructor
  · intro accepted
    apply Classical.byContradiction
    intro irreducible
    have rejected := (executeSourceDeletionReported_none_iff before.input current oldValid valid oldRegistered oldUnique before.loops oldInvariant source target edge moved contract).mpr irreducible
    simp only [removeReportedClient, rejected] at accepted
    contradiction
  · intro reducible
    obtain ⟨final, returned, _⟩ := executeSourceDeletionReported_hu_accepts before.input current oldValid valid oldRegistered oldUnique before.loops oldInvariant source target edge moved contract reducible
    simp only [removeReportedClient, returned]

/-- Every actual client rejection preserves the entire formal old snapshot:
input graph, jungle/timestamps, headers, semantic type array and counters. -/
theorem removeReportedClient_rejected_snapshot (before : ConfigurationState V) (current : CollapseInputs V)
    (oldValid : ValidInput before.input) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (oldInvariant : MaintainedInvariant before.input before.loops)
    (source target : V) (edge : before.input.edge source target = true)
    (moved : Option (List V)) (contract : DeletionReportContract before.input current source target moved)
    (rejected : (removeReportedClient before current oldValid valid oldRegistered oldUnique oldInvariant source target edge moved contract).accepted = false) :
    (removeReportedClient before current oldValid valid oldRegistered oldUnique oldInvariant source target edge moved contract).snapshot = before := by
  cases returned : executeSourceDeletionReported before.input current oldValid valid oldRegistered oldUnique before.loops oldInvariant source target edge moved contract with
  | none => simp only [removeReportedClient, returned]
  | some final =>
    simp only [removeReportedClient, returned] at rejected
    contradiction

/-- Every actual client acceptance publishes the current input and the
complete computed R1--R3 state, including an accepted oracle and whole header
map equality. This concerns the formal publication wrapper, not a physical
Python transaction, source statement correction or operation work charge. -/
theorem removeReportedClient_accepted_snapshot (before : ConfigurationState V) (current : CollapseInputs V)
    (oldValid : ValidInput before.input) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (oldInvariant : MaintainedInvariant before.input before.loops)
    (source target : V) (edge : before.input.edge source target = true)
    (moved : Option (List V)) (contract : DeletionReportContract before.input current source target moved)
    (accepted : (removeReportedClient before current oldValid valid oldRegistered oldUnique oldInvariant source target edge moved contract).accepted = true) :
    let result := removeReportedClient before current oldValid valid oldRegistered oldUnique oldInvariant source target edge moved contract
    result.snapshot.input = current ∧ MaintainedInvariant current result.snapshot.loops ∧
      DominanceNested current result.snapshot.loops ∧
      ∃ oracle, collapse current = some oracle ∧ result.snapshot.loops.headers = oracle.headers ∧
        TypesCountsExact current result.snapshot.loops oracle.bodies := by
  dsimp only
  cases returned : executeSourceDeletionReported before.input current oldValid valid oldRegistered oldUnique before.loops oldInvariant source target edge moved contract with
  | none =>
    simp only [removeReportedClient, returned] at accepted
    contradiction
  | some final =>
    have correct := executeSourceDeletionReported_some_r1_r2_r3 before.input current oldValid valid oldRegistered oldUnique before.loops oldInvariant source target edge moved contract returned
    simpa only [removeReportedClient, returned] using And.intro (Eq.refl current) correct

end LNF.Reducible
