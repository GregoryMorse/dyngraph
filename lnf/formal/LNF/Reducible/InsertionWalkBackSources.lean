module

public import LNF.Reducible.InsertionCertifiedComposition
import LNF.Reducible.CaptureFamilies
import LNF.Reducible.InsertionAdoptedWalk

public section

/-!
Every back source at a computed insertion-repair candidate is present after
BOTH actual phases, without current HU or any entry/back boundary premise.
Strict decreasing order is derived separately for recomputation and the
literal adopted-subtree ancestor walk. These phases are NOT globally ordered.
Outside-chain families are framed through the actual walk at every rank.
Global omitted-candidate back coverage is discharged separately in
InsertionGlobalBackSources. Unchanged-entry closure remains an obligation;
this file does not assert the whole repair boundary.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Every literal fresh parent walk is strictly decreasing in real preorder,
including early seen-set stops. No sorted replacement walk is supplied. -/
theorem freshAncestors_pre_decreasing (J : Jungle V) (current : Option V) (seen : List V) :
    (freshAncestors J current seen).Pairwise (fun a b => J.pre (some b) < J.pre (some a)) := by
  cases current with
  | none =>
    rw [freshAncestors_none]
    exact List.Pairwise.nil
  | some v =>
    by_cases visited : v ∈ seen
    · rw [freshAncestors_seen J v seen visited]
      exact List.Pairwise.nil
    · rw [freshAncestors_step J v seen visited]
      apply List.pairwise_cons.mpr
      refine ⟨?_, freshAncestors_pre_decreasing J (J.parent v) (v :: seen)⟩
      intro head included
      obtain ⟨parent, link, above, _⟩ := freshAncestors_sound J (J.parent v) (v :: seen) head included
      have weak := ((ancestor_iff_interval J head parent).mp above).1
      have smaller := J.parent_strict v
      rw [link] at smaller
      omega
termination_by J.pre current
decreasing_by exact J.parent_strict v

/-- The actual adopted-subtree shared walk, INCLUDING its source restart,
is strictly decreasing. No ordering of the concatenated two phases follows. -/
theorem insertion_reattachment_candidates_pre_decreasing (J : Jungle V) (vertices moved : List V)
    (registered : ∀ v, v ∈ vertices) (unique : vertices.Nodup) (source target : V)
    (adopted : J.realTreeEdge source target) (subtree : ∀ v, v ∈ moved ↔ J.Anc target v) :
    (reattachmentCandidates J vertices moved).Pairwise (fun a b => J.pre (some b) < J.pre (some a)) := by
  rw [reattachmentCandidates, insertion_reattachment_parents_single J vertices moved registered unique source target adopted subtree,
    sharedAncestorWalks]
  simp only [sharedAncestorWalks, List.append_nil]
  exact freshAncestors_pre_decreasing J (some source) []

/-- Membership in the LITERAL adopted-subtree walk is exactly ancestry of
source. The actual boundary parent and empty initial seen set are derived. -/
theorem insertion_reattachment_candidates_iff_ancestor (J : Jungle V) (vertices moved : List V)
    (registered : ∀ v, v ∈ vertices) (unique : vertices.Nodup) (source target : V)
    (adopted : J.realTreeEdge source target) (subtree : ∀ v, v ∈ moved ↔ J.Anc target v) (head : V) :
    head ∈ reattachmentCandidates J vertices moved ↔ J.Anc head source := by
  have closed : SeenClosed J [] := by
    intro v absent
    exact False.elim (List.not_mem_nil absent)
  rw [reattachmentCandidates, insertion_reattachment_parents_single J vertices moved registered unique source target adopted subtree,
    sharedAncestorWalks]
  simp only [sharedAncestorWalks, List.append_nil]
  rw [freshAncestors_exact J source head [] closed]
  simp only [List.not_mem_nil, not_false_eq_true, true_and]

/-- Every processed current back source survives an ENTIRE strictly
decreasing ACTUAL repair sequence. Later-family frames alone retain each
created membership: entry closure, capture anchors, HU and natural-family
completeness are NOT premises. Empty seeds use their real back certificate. -/
theorem repairStages_decreasing_back_members (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay)
    (ordered : candidates.Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)))
    {result : Overlay V} (success : repairStages I registered headers candidates overlay proper = some result) :
    ∀ head source, head ∈ candidates → I.edge source head = true → staticBack I source head = true →
      TransitiveMembers (effectiveHeaders headers result.heads) head source := by
  induction candidates generalizing overlay with
  | nil =>
    intro head source absent
    exact False.elim (List.not_mem_nil absent)
  | cons head rest ih =>
    have lower := (List.pairwise_cons.mp ordered).1
    have tailOrder := (List.pairwise_cons.mp ordered).2
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairStages_rejected I registered headers head rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
        have continued : repairStages I registered headers rest (writeBody overlay head body) nextProper = some result := by
          rwa [repairStages_collected I registered headers head rest overlay proper seeded body collected] at success
        have frame := repairStages_later_family_frame I registered headers head rest (writeBody overlay head body) nextProper lower continued
        intro outer source included edge back
        rcases List.mem_cons.mp included with same | later
        · subst outer
          exact (frame source).mp (repair_collect_back_members I registered headers overlay proper head collected source edge back)
        · exact ih _ nextProper tailOrder continued outer source later edge back
    · have continued : repairStages I registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      have frame := repairStages_later_family_frame I registered headers head rest overlay proper lower continued
      intro outer source included edge back
      rcases List.mem_cons.mp included with same | later
      · subst outer
        exact (frame source).mp (repair_empty_seeds_back_members I registered headers overlay proper head seeded source edge back)
      · exact ih overlay proper tailOrder continued outer source later edge back

/-- ANY actual repair capture preserves the ENTIRE family at a header
that is not its ancestor, at EVERY relative rank. Later-family fixed-key
frames handle one rank direction; passed validation and actual proper
before ancestry prove all captured keys are outside in the other direction.
No complete family, HU, entry certificate or before natural return is needed. -/
theorem repair_collected_nonenclosing_family_frame (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (head outer : V)
    (nonenclosing : ¬ I.jungle.Anc outer head) {body : List V}
    (collected : collectValidate (repairCollection I headers overlay proper head) = some body) (v : V) :
    TransitiveMembers (effectiveHeaders headers overlay.heads) outer v ↔
      TransitiveMembers (effectiveHeaders headers (writeBody overlay head body).heads) outer v := by
  by_cases earlier : I.jungle.pre (some head) < I.jungle.pre (some outer)
  · exact dynamic_collect_later_members_frame I registered headers overlay proper head outer collected earlier v
  · have different : head ≠ outer := by
      intro same
      subst outer
      exact nonenclosing (ancestor_refl I.jungle head)
    have memberAncestor : ∀ key, TransitiveMembers (effectiveHeaders headers overlay.heads) outer key →
        I.jungle.Anc outer key := by
      intro key member
      induction member with
      | @direct target edge => exact (proper target outer edge).1
      | @inner parent target previous edge ih => exact ancestor_trans ih (proper target parent edge).1
    have notNested : ¬ TransitiveMembers (effectiveHeaders headers overlay.heads) outer head := by
      intro member
      exact nonenclosing (memberAncestor head member)
    have outsideKeys : ∀ key, key ∈ body → ¬ TransitiveMembers (effectiveHeaders headers overlay.heads) outer key := by
      intro key included member
      have natural := repair_collected_natural I valid registered headers overlay proper head collected included
      rcases ancestor_comparable I.jungle (memberAncestor key member) natural.2.1 with below | above
      · exact nonenclosing below
      · have reverse := proper_ancestor_pre_lt above different
        omega
    exact (body_write_outside_family_frame _ _ outer head body (writeBody_effective_headers headers overlay head body)
      different notNested outsideKeys v).symm

/-- An ENTIRE actual sequence whose heads are not enclosed by outer
preserves outer's ENTIRE family, including arbitrary orders/repetitions.
All before/after collection facts are derived from the real successful run. -/
theorem repairStages_nonenclosing_family_frame (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (headers : V → Option V) (outer : V) (candidates : List V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (nonenclosing : ∀ head, head ∈ candidates → ¬ I.jungle.Anc outer head) {result : Overlay V}
    (success : repairStages I registered headers candidates overlay proper = some result) :
    ∀ v, TransitiveMembers (effectiveHeaders headers overlay.heads) outer v ↔
      TransitiveMembers (effectiveHeaders headers result.heads) outer v := by
  induction candidates generalizing overlay with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    exact fun _ => Iff.rfl
  | cons head rest ih =>
    have currentNonenclosing := nonenclosing head (List.mem_cons_self ..)
    have tailNonenclosing : ∀ h, h ∈ rest → ¬ I.jungle.Anc outer h :=
      fun h included => nonenclosing h (List.mem_cons_of_mem head included)
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper head) with
      | none =>
        rw [repairStages_rejected I registered headers head rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have nextProper := dynamic_collect_preserves_proper I registered headers overlay proper head collected
        have continued : repairStages I registered headers rest (writeBody overlay head body) nextProper = some result := by
          rwa [repairStages_collected I registered headers head rest overlay proper seeded body collected] at success
        intro v
        exact (repair_collected_nonenclosing_family_frame I valid registered headers overlay proper head outer currentNonenclosing
          collected v).trans (ih _ nextProper tailNonenclosing continued v)
    · have continued : repairStages I registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      exact ih overlay proper tailNonenclosing continued

/-- EVERY current back source at EVERY COMPUTED K candidate belongs to
the ACTUAL final repair family after BOTH phases, in EVERY adopted TREE
case, WITHOUT current HU or any supplied component execution or entry/back
certificate. Both phase orders and the source restart are derived. Shared
walk candidates are saturated by their actual decreasing run; all other
recompute candidates retain their processed memberships through the
rank-independent outside-chain frame. OMITTED K coverage is discharged
separately in InsertionGlobalBackSources. -/
theorem insertion_rehangRepair_candidate_back_members (old current : CollapseInputs V) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    ∀ head a, head ∈ repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved →
      current.edge a head = true → staticBack current a head = true →
      TransitiveMembers (effectiveHeaders state.headers result.overlay.heads) head a := by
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
  rw [same]
  have totalRun : repairStages current registered state.headers (recompute ++ walks) initial proper = some overlay := executed
  obtain ⟨prepared, preparedProper, recomputed, walked⟩ := repairStages_split_success current registered state.headers
    recompute walks initial proper totalRun
  have recomputeBack := repairStages_decreasing_back_members current registered state.headers recompute initial proper
    (recomputeCandidates_order current.jungle old.vertices moved affected oldUnique) recomputed
  have walkOrder := insertion_reattachment_candidates_pre_decreasing current.jungle old.vertices moved oldRegistered oldUnique
    source target adopted subtree
  have walkBack := repairStages_decreasing_back_members current registered state.headers walks prepared preparedProper walkOrder walked
  intro head a included edge back
  by_cases visited : head ∈ walks
  · exact walkBack head a visited edge back
  · have before : head ∈ recompute := by
      change head ∈ recompute ++ walks at included
      exact (List.mem_append.mp included).elim id (fun later => False.elim (visited later))
    have outsideSource : ¬ current.jungle.Anc head source := by
      intro ancestor
      exact visited ((insertion_reattachment_candidates_iff_ancestor current.jungle old.vertices moved oldRegistered oldUnique
        source target adopted subtree head).mpr ancestor)
    have nonenclosing : ∀ h, h ∈ walks → ¬ current.jungle.Anc head h := by
      intro h member above
      have hSource := (insertion_reattachment_candidates_iff_ancestor current.jungle old.vertices moved oldRegistered oldUnique
        source target adopted subtree h).mp member
      exact outsideSource (ancestor_trans above hSource)
    have frame := repairStages_nonenclosing_family_frame current valid registered state.headers head walks prepared preparedProper
      nonenclosing walked
    exact (frame a).mp (recomputeBack head a before edge back)

end LNF.Reducible
