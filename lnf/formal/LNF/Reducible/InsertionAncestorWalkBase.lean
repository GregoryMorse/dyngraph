module

public import LNF.Reducible.InsertionLocalQueryCompleteness
import LNF.Reducible.InsertionAdoptedWalk

public section

/-!
The actual ancestor induction starts from the actual recompute output,
then the actual source singleton. Whole first-repair success supplies all
intermediate runs. Outside-chain and later-family frames rewind the proved
final restricted invariant to these literal states, without current HU.
Entries at each strict ancestor on arrival remain a separate obligation.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- EVERY nonancestor family's full current entries and exact natural
members already hold at the ACTUAL recomputation output, BEFORE the source
restart. Whole success supplies the literal component runs and proper map.
No current HU, selected intermediate map or entry/back certificate is input. -/
theorem insertion_rehangRepair_walk_base_nonenclosing (old current : CollapseInputs V)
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
    let recompute := recomputeCandidates current.jungle old.vertices moved affected
    let walks := reattachmentCandidates current.jungle old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered (Or.inr ⟨target, subtree⟩) parents
    ∃ prepared, ∃ preparedProper : ProperEffective current.jungle state.headers prepared,
      repairStages current registered state.headers recompute initial proper = some prepared ∧
      repairStages current registered state.headers walks prepared preparedProper = some result.overlay ∧
      ∀ head, ¬ current.jungle.Anc head source →
        NonbackEntriesAt current (effectiveHeaders state.headers prepared.heads) head ∧
          ∀ v, TransitiveMembers (effectiveHeaders state.headers prepared.heads) head v ↔ NaturalMembers current head v := by
  dsimp only
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let recompute := recomputeCandidates current.jungle old.vertices moved affected
  let walks := reattachmentCandidates current.jungle old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered state forest moved
    region parents success
  have totalRun : repairStages current registered state.headers (recompute ++ walks) initial proper = some overlay := executed
  obtain ⟨prepared, preparedProper, recomputed, walked⟩ := repairStages_split_success current registered state.headers
    recompute walks initial proper totalRun
  have finalFamilies := insertion_rehangRepair_source_nonancestor_members_exact old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single success
  have finalEntries := (insertion_rehangRepair_source_nonancestor_entries old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single success).1
  rw [same] at finalFamilies finalEntries
  refine ⟨prepared, preparedProper, recomputed, ?_, ?_⟩
  · rw [same]
    exact walked
  · intro head safe
    have nonenclosing : ∀ h, h ∈ walks → ¬ current.jungle.Anc head h := by
      intro h member above
      have hSource := (insertion_reattachment_candidates_iff_ancestor current.jungle old.vertices moved oldRegistered oldUnique
        source target adopted subtree h).mp member
      exact safe (ancestor_trans above hSource)
    have frame := repairStages_nonenclosing_family_frame current valid registered state.headers head walks prepared preparedProper
      nonenclosing walked
    exact ⟨nonbackEntriesAt_family_frame current _ _ head (finalEntries head (Or.inr safe)) (fun v => (frame v).symm),
      fun v => (frame v).trans (finalFamilies head (Or.inr safe) v)⟩

/-- Immediately AFTER the ACTUAL source singleton and BEFORE its strict
ancestor continuation, source's OWN family and EVERY nonancestor family
have full current entries and exact natural members in ALL cases. Literal
recompute/source/rest runs, source-first order and proper intermediate maps
are derived from whole success. The remaining strict ancestors' arriving
entry boundaries are NOT supplied or asserted by this induction base. -/
theorem insertion_rehangRepair_walk_base_after_source (old current : CollapseInputs V)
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
    let recompute := recomputeCandidates current.jungle old.vertices moved affected
    let rest := freshAncestors current.jungle (current.jungle.parent source) [source]
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered (Or.inr ⟨target, subtree⟩) parents
    ∃ prepared, ∃ preparedProper : ProperEffective current.jungle state.headers prepared,
      ∃ middle, ∃ middleProper : ProperEffective current.jungle state.headers middle,
        repairStages current registered state.headers recompute initial proper = some prepared ∧
        repairStages current registered state.headers [source] prepared preparedProper = some middle ∧
        repairStages current registered state.headers rest middle middleProper = some result.overlay ∧
        SourceAndNonancestorEntries current (effectiveHeaders state.headers middle.heads) source ∧
        ∀ head, (head = source ∨ ¬ current.jungle.Anc head source) → ∀ v,
          TransitiveMembers (effectiveHeaders state.headers middle.heads) head v ↔ NaturalMembers current head v := by
  dsimp only
  let region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let recompute := recomputeCandidates current.jungle old.vertices moved affected
  let walks := reattachmentCandidates current.jungle old.vertices moved
  let rest := freshAncestors current.jungle (current.jungle.parent source) [source]
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered state forest moved
    region parents success
  have totalRun : repairStages current registered state.headers (recompute ++ walks) initial proper = some overlay := executed
  obtain ⟨prepared, preparedProper, recomputed, walked⟩ := repairStages_split_success current registered state.headers
    recompute walks initial proper totalRun
  have walksEq : walks = source :: rest := by
    change reattachmentCandidates current.jungle old.vertices moved = source :: rest
    rw [reattachmentCandidates, insertion_reattachment_parents_single current.jungle old.vertices moved oldRegistered oldUnique
      source target adopted subtree]
    simp only [sharedAncestorWalks, List.append_nil]
    exact freshAncestors_step current.jungle source [] (by simp)
  have sourceRun : repairStages current registered state.headers ([source] ++ rest) prepared preparedProper = some overlay := by
    simpa only [walksEq, List.singleton_append] using walked
  obtain ⟨middle, middleProper, sourced, continued⟩ := repairStages_split_success current registered state.headers
    [source] rest prepared preparedProper sourceRun
  have ordering := insertion_reattachment_candidates_pre_decreasing current.jungle old.vertices moved oldRegistered oldUnique
    source target adopted subtree
  change walks.Pairwise (fun a b => current.jungle.pre (some b) < current.jungle.pre (some a)) at ordering
  rw [walksEq] at ordering
  have earlier := (List.pairwise_cons.mp ordering).1
  have sourceFrame := repairStages_later_family_frame current registered state.headers source rest middle middleProper earlier continued
  have finalFamilies := insertion_rehangRepair_source_nonancestor_members_exact old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single success
  have finalEntries := (insertion_rehangRepair_source_nonancestor_entries old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single success).1
  rw [same] at finalFamilies finalEntries
  have frames : ∀ head, (head = source ∨ ¬ current.jungle.Anc head source) → ∀ v,
      TransitiveMembers (effectiveHeaders state.headers middle.heads) head v ↔
        TransitiveMembers (effectiveHeaders state.headers overlay.heads) head v := by
    intro head allowedHead
    rcases allowedHead with atSource | safe
    · subst head
      exact sourceFrame
    · have nonenclosing : ∀ h, h ∈ rest → ¬ current.jungle.Anc head h := by
        intro h member above
        have inWalk : h ∈ walks := by rw [walksEq]; exact List.mem_cons_of_mem source member
        have hSource := (insertion_reattachment_candidates_iff_ancestor current.jungle old.vertices moved oldRegistered oldUnique
          source target adopted subtree h).mp inWalk
        exact safe (ancestor_trans above hSource)
      exact repairStages_nonenclosing_family_frame current valid registered state.headers head rest middle middleProper nonenclosing continued
  refine ⟨prepared, preparedProper, middle, middleProper, recomputed, sourced, ?_, ?_, ?_⟩
  · rw [same]
    exact continued
  · intro head allowedHead
    exact nonbackEntriesAt_family_frame current _ _ head (finalEntries head allowedHead) (fun v => (frames head allowedHead v).symm)
  · intro head allowedHead v
    exact (frames head allowedHead v).trans (finalFamilies head allowedHead v)

end LNF.Reducible
