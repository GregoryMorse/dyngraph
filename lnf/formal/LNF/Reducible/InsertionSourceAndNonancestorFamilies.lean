module

public import LNF.Reducible.InsertionSourceAndNonancestorEntries
import LNF.Reducible.InsertionCompleteFamilyFrames
import LNF.Reducible.InsertionEnclosingCommit
import LNF.Reducible.InsertionEnclosingValidation
import LNF.Reducible.InsertionRepairTypes
import LNF.Reducible.InsertionReturns

public section

/-!
FULL current entry closure and EXACT natural families at source and EVERY
header outside its STRICT ancestor chain, after the ACTUAL whole repair
and after BOTH complete adopting-insertion forest phases and ordered commit.
Primitive old R1/D1, current D1/D2/TREE/single insertion and whole success
derive all before/intermediate certificates. Current HU is not assumed.
Entries and families at STRICT source ancestors remain open.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Actual computed clearing has FULL source/nonancestor entries. The
inserted pair is excluded by the source-header exception or by the real
TREE parent's geometry and actual natural before returns. All other entries
come from old R1/D1, exact insertion and computed clearing, without HU. -/
theorem insertion_clearing_source_nonancestor_entries (old current : CollapseInputs V) (oldValid : ValidInput old)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    SourceAndNonancestorEntries current (effectiveHeaders state.headers initial.heads) source := by
  dsimp only
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  have entries := insertion_clearing_nonback_entries_except old current oldValid oldRegistered oldUnique state forest
    moved region parents source target single
  have returned := insertion_clearing_current_return_links old current oldValid oldRegistered oldUnique state forest
    moved region parents (single_insertion_edge_superset old current source target single)
  dsimp only at entries returned
  intro outer allowedHead
  rcases allowedHead with same | safe
  · subst outer
    exact nonbackEntriesExcept_source_at current (effectiveHeaders state.headers initial.heads) source target entries
  · intro a b edge nonback different member
    by_cases updated : a = source ∧ b = target
    · rcases updated with ⟨rfl, rfl⟩
      have natural := transitive_members_natural_of_links current (effectiveHeaders state.headers initial.heads) returned member
      exact False.elim (safe (real_tree_proper_ancestor_parent current.jungle adopted natural.2.1 (Ne.symm natural.1)))
    · have erased : (withBackEdge current source target false).edge a b = true := by
        change (if a = source ∧ b = target then false else current.edge a b) = true
        rw [if_neg updated]
        exact edge
      exact entries outer a b erased nonback different member

/-- ACTUAL whole first-repair success derives FULL current entries and
retention of EVERY clearing member at source and every nonancestor header,
in EVERY adopting TREE case. The entire actual candidate run is used;
no phase ordering, HU, supplied before map or entry/back certificate occurs. -/
theorem insertion_rehangRepair_source_nonancestor_entries (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    SourceAndNonancestorEntries current (effectiveHeaders state.headers result.overlay.heads) source ∧
      ∀ outer, (outer = source ∨ ¬ current.jungle.Anc outer source) → ∀ v,
        TransitiveMembers (effectiveHeaders state.headers initial.heads) outer v →
          TransitiveMembers (effectiveHeaders state.headers result.overlay.heads) outer v := by
  dsimp only
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  have initialEntries := insertion_clearing_source_nonancestor_entries old current oldValid oldRegistered oldUnique state forest
    moved source target adopted subtree parents single
  dsimp only at initialEntries
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered state forest
    moved region parents success
  rw [same]
  exact repairStages_source_nonancestor_entries current valid registered state.headers candidates initial proper source initialEntries executed

/-- One family's full nonback boundary and global actual back membership
close ALL its real predecessors. Other families' entry boundaries are not
premises, so this applies to the derived source/nonancestor certificate. -/
theorem nonback_back_family_entries_at (I : CollapseInputs V) (headers : V → Option V) (head : V)
    (entries : NonbackEntriesAt I headers head) (backMembers : SaturatedBackMembers I headers) :
    ∀ source target, I.edge source target = true → source ≠ head →
      TransitiveMembers headers head target → TransitiveMembers headers head source := by
  intro source target edge different member
  by_cases back : staticBack I source target = true
  · exact transitive_members_compose headers member (backMembers source target edge back)
  · exact entries source target edge (Bool.eq_false_iff.mpr back) different member

/-- ONE family's complete real entries and its OWN back sources suffice
for EVERY natural member. This local lower bound does not assume current
HU, an accepted oracle or entry closure at any other header. -/
theorem entries_natural_members_lower_at (I : CollapseInputs V) (headers : V → Option V) (head : V)
    (entries : ∀ source target, I.edge source target = true → source ≠ head →
      TransitiveMembers headers head target → TransitiveMembers headers head source)
    (backMembers : ∀ source, I.edge source head = true → staticBack I source head = true →
      TransitiveMembers headers head source) {v : V}
    (natural : NaturalMembers I head v) : TransitiveMembers headers head v := by
  have propagate : ∀ {a b}, Reach (inside (fun x y => I.edge x y = true) (I.jungle.Anc head)) a b →
      (b = head ∨ TransitiveMembers headers head b) → (a = head ∨ TransitiveMembers headers head a) := by
    intro a b walk
    induction walk with
    | refl => exact fun member => member
    | @tail source target _ step ih =>
      intro finished
      by_cases atHead : source = head
      · exact ih (Or.inl atHead)
      · rcases finished with same | member
        · subst target
          have back := (staticBack_iff I source head).mpr ⟨atHead, step.1⟩
          exact ih (Or.inr (backMembers source step.2.2 back))
        · exact ih (Or.inr (entries source target step.2.2 atHead member))
  exact (propagate natural.2.2 (Or.inl rfl)).elim (fun same => False.elim (natural.1 same)) id

/-- Source's OWN family and EVERY family outside its STRICT ancestor chain
are EXACTLY current-natural after the ACTUAL whole first repair, in ALL
adopting TREE cases WITHOUT current HU or any source-loop case restriction.
Actual full local entries and global back saturation derive ALL lower
bounds; actual validated return links give upper bounds. Strict ancestors
and the containing-header value AT source are not asserted complete. -/
theorem insertion_rehangRepair_source_nonancestor_members_exact (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) :
    ∀ head, (head = source ∨ ¬ current.jungle.Anc head source) → ∀ v,
      TransitiveMembers (effectiveHeaders state.headers result.overlay.heads) head v ↔ NaturalMembers current head v := by
  have localEntries := (insertion_rehangRepair_source_nonancestor_entries old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single success).1
  have backs := insertion_rehangRepair_back_members old current oldValid valid oldRegistered oldUnique registered state forest
    moved source target adopted subtree parents single success
  have returned := insertion_rehangRepair_current_return_links old current oldValid valid oldRegistered oldUnique registered
    state forest moved (Or.inr ⟨target, subtree⟩) parents (single_insertion_edge_superset old current source target single) success
  intro head allowedHead v
  constructor
  · intro member
    exact transitive_members_natural_of_links current (effectiveHeaders state.headers result.overlay.heads) returned member
  · intro natural
    exact entries_natural_members_lower_at current (effectiveHeaders state.headers result.overlay.heads) head
      (nonback_back_family_entries_at current _ head (localEntries head allowedHead) backs)
      (fun a edge back => backs a head edge back) natural

/-- The ACTUAL ordered commit after BOTH complete adopting forest phases
has exact current natural families at source and EVERY nonancestor header.
Actual whole success internally derives both component runs and the target
entry; literal enclosing complete-family frames preserve every established
family at every rank. NO current HU, oracle, component success, completed
current family or source-loop case is supplied. Strict source ancestors
and full global R1/Some-implies-HU remain separate. -/
theorem adoptingInsertionForestStages_source_nonancestor_members_exact (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents source target = some final) (selfEdge : V → Bool) :
    ∀ head, (head = source ∨ ¬ current.jungle.Anc head source) → ∀ v,
      TransitiveMembers (commitOverlay final.overlay final.demotions selfEdge state).headers head v ↔
        NaturalMembers current head v := by
  obtain ⟨repaired, repairRun, after, enclosingRun, same⟩ := adoptingInsertionForestStages_result old current oldRegistered
    oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents source target success
  have proper := rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents repairRun
  have beforeFamilies := insertion_rehangRepair_source_nonancestor_members_exact old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single repairRun
  have targetEntry := insertion_rehangRepair_target_entry_of_success old current oldValid valid oldRegistered oldUnique registered
    state forest moved source target adopted subtree parents single repairRun
  have realization := adoptingInsertionForestStages_commit_headers old current oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents source target success selfEdge
  intro head allowedHead v
  rw [realization, same]
  exact insertionEnclosingStages_complete_family_frame current valid registered state.headers repaired.overlay proper source target head
    targetEntry (beforeFamilies head allowedHead) enclosingRun v

end LNF.Reducible
