module

public import LNF.Reducible.DeletionSourceEndpoint
import LNF.Reducible.DeletionReadyContinuation

public section

/-! Complete successful repaired TREE-deletion caller when the current DFS
source remains above the target. Actual bypass derives the exact current
repair forest; old R1 excludes an unheaded inclusive-source selector key.
The literal loop-free early return and every optional selector outcome are
executed, with both first-shortcut outcomes in the normal continuation. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Primitive old TREE and current surviving forward ancestry derive all
self/wasForward/back-cross flags preceding repaired header selection. -/
theorem deletion_tree_forward_flags (old current : CollapseInputs V) (valid : ValidInput current)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target)
    (forward : current.jungle.Anc source target)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b) :
    source ≠ target ∧ decide (classify old.jungle source target = .forward) = false ∧
      sourceDeletionCross current.jungle source target = false := by
  have different : source ≠ target := by
    intro same
    rw [← same] at oldTree
    exact real_tree_irreflexive old.jungle source oldTree
  have absent : current.edge source target = false := by rw [single]; simp
  have notTree : ¬ current.jungle.realTreeEdge source target := by
    intro tree
    have present := valid.realTree source target tree
    rw [absent] at present
    cases present
  have oldClass := (classify_tree_iff old.jungle source target).mpr oldTree
  have newClass := (classify_forward_ancestry current.jungle source target).mpr ⟨different, forward, notTree⟩
  exact ⟨different, by simp [oldClass], by simp [sourceDeletionCross, newClass]⟩

/-- Every ACTUAL selected list is nonempty and immediately headed at the
selected header. The source endpoint is excluded using old R1, not an
assumed guard or final current forest. -/
theorem deletion_rehangRepair_forward_selection_guard (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (forward : current.jungle.Anc source target)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (head : V) (remaining : List V)
    (selected : chooseDeletionHeader current.jungle
      (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target
      (sourceDeletionCross current.jungle source target) = some (head, remaining)) :
    remaining ≠ [] ∧ ∀ key, key ∈ remaining →
      (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers key = some head := by
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have flags := deletion_tree_forward_flags old current valid source target oldTree forward single
  have notSource : committed.headers source ≠ some target := by
    intro link
    exact flags.1 (ancestor_antisymm forward (geometry.1 source target link).1)
  rw [flags.2.2] at selected
  change chooseDeletionHeader current.jungle committed.headers geometry.2 source target false = some (head, remaining) at selected
  by_cases direct : committed.headers target = some source
  · have chosen := (chooseDeletionHeader_target_parent current.jungle committed.headers geometry.2 source target notSource direct).1
    have shape := Prod.mk.inj (Option.some.inj (chosen.symm.trans selected))
    rw [← shape.1, ← shape.2]
    refine ⟨by simp, ?_⟩
    intro key included
    have same := List.mem_singleton.mp included
    subst key
    exact direct
  · rw [chooseDeletionHeader_common current.jungle committed.headers geometry.2 source target notSource direct] at selected
    cases found : nearestCommonHeader current.jungle committed.headers geometry.2 source target with
    | none => simp [found] at selected
    | some common =>
      have notSame : common ≠ source := by
        intro same
        subst common
        exact direct (deletion_rehangRepair_source_endpoint_link old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree single success found)
      have guard := (nearestCommonHeader_pending_guard current.jungle committed.headers geometry.2 source target common found).resolve_left notSame
      have mapped : some (common, [findLoopHead current.jungle committed.headers geometry.2 source common]) = some (head, remaining) := by
        simpa only [found, Option.map_some] using selected
      have shape := Prod.mk.inj (Option.some.inj mapped)
      rw [← shape.1, ← shape.2]
      refine ⟨by simp, ?_⟩
      intro key included
      have same := List.mem_singleton.mp included
      subst key
      exact guard

/-- The actual repair supplies full entry/back closure; its derived current
forest makes every selected guarded key current-natural. -/
theorem deletion_rehangRepair_forward_selected_ready (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (forward : current.jungle.Anc source target)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result)
    (head : V) (remaining : List V)
    (selected : chooseDeletionHeader current.jungle
      (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state).headers
      (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
        moved region parents success (fun h => current.edge h h)).2 source target
      (sourceDeletionCross current.jungle source target) = some (head, remaining)) :
    let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
    FamilyEntries current committed.headers ∧ SaturatedBackMembers current committed.headers ∧
      ∀ key, key ∈ remaining → NaturalMembers current head key := by
  dsimp only
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  have guarded := (deletion_rehangRepair_forward_selection_guard old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree forward single success head remaining selected).2
  have boundary := deletion_rehangRepair_entries_back old current oldValid valid oldRegistered oldUnique registered state oldInvariant.1
    moved region parents (single_deletion_edge_subset old current source target single) success
  have headers := rehangRepair_commit_headers old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  have entries : FamilyEntries current committed.headers := by rw [headers]; exact boundary.1
  have backs : SaturatedBackMembers current committed.headers := by rw [headers]; exact boundary.2
  have flags := deletion_tree_forward_flags old current valid source target oldTree forward single
  have invariant := deletion_rehangRepair_forward_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant moved region parents source target flags.1 targetMoved forward single success
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  obtain ⟨oracle, run, sameHeaders, _⟩ := invariant.1
  refine ⟨entries, backs, ?_⟩
  intro key included
  have link : oracle.headers key = some head := by rw [← sameHeaders]; exact guarded key included
  exact collapse_members_return current valid registered unique run (TransitiveMembers.direct link)

/-- Literal post-repair source-header early return and optional header
selection; SOME executes the shared-scan total normal continuation. The
computed cross bit, pending list and guards are used internally. -/
@[expose] def executeSourceDeletionRepairedForward (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (forward : current.jungle.Anc source target)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result) : MaintainedState V :=
  let committed := commitOverlay result.overlay result.demotions (fun h => current.edge h h) state
  let geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
    moved region parents success (fun h => current.edge h h)
  if committed.headers source = none ∧ (committed.types source = .nonheader ∨ committed.types source = .self) then committed
  else match selected : chooseDeletionHeader current.jungle committed.headers geometry.2 source target
      (sourceDeletionCross current.jungle source target) with
    | none => committed
    | some (head, remaining) => executeSourceDeletionMaintainedFixedNormal current valid registered head committed remaining geometry.1
        (deletion_rehangRepair_forward_selection_guard old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree forward single success head remaining selected).2

/-- Every actual early-return/NONE/SOME branch, and both shortcut outcomes,
returns the whole already exact committed repair state. -/
theorem executeSourceDeletionRepairedForward_eq (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (forward : current.jungle.Anc source target)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result) :
    executeSourceDeletionRepairedForward old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree forward single success =
      commitOverlay result.overlay result.demotions (fun h => current.edge h h) state := by
  unfold executeSourceDeletionRepairedForward
  dsimp only
  split
  · rfl
  · split
    · rfl
    · rename_i head remaining selected
      have guard := deletion_rehangRepair_forward_selection_guard old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree forward single success head remaining selected
      have ready := deletion_rehangRepair_forward_selected_ready old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree forward single success head remaining selected
      exact executeSourceDeletionMaintainedFixedNormal_current_pending_eq current valid registered head
        (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) remaining
        (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state oldInvariant.1
          moved region parents success (fun h => current.edge h h)).1 guard.2 guard.1 ready.1 ready.2.1 ready.2.2

/-- Complete current R1--R3 for the repaired-forward source caller, with no
current acceptance, final map, selected head or shortcut outcome supplied. -/
theorem executeSourceDeletionRepairedForward_correct (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (oldInvariant : MaintainedInvariant old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (source target : V) (oldTree : old.jungle.realTreeEdge source target) (targetMoved : target ∈ moved)
    (oldSubtree : ∀ v, v ∈ moved → old.jungle.Anc target v)
    (forward : current.jungle.Anc source target)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then false else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state oldInvariant.1 moved region parents = some result) :
    let final := executeSourceDeletionRepairedForward old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree forward single success
    MaintainedInvariant current final ∧ DominanceNested current final ∧
      ∃ oracle, collapse current = some oracle ∧ final.headers = oracle.headers ∧ TypesCountsExact current final oracle.bodies := by
  dsimp only
  rw [executeSourceDeletionRepairedForward_eq old current oldValid valid oldRegistered oldUnique registered sameRegistry state oldInvariant moved region parents source target oldTree targetMoved oldSubtree forward single success]
  have flags := deletion_tree_forward_flags old current valid source target oldTree forward single
  have invariant := deletion_rehangRepair_forward_invariant old current oldValid valid oldRegistered oldUnique registered sameRegistry
    state oldInvariant moved region parents source target flags.1 targetMoved forward single success
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  exact ⟨invariant, forest_exact_dominance_nested current registered unique _ invariant.1,
    maintained_types_counts_exact current registered unique _ invariant⟩

end LNF.Reducible
