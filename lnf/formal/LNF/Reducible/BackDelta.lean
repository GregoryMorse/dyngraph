module

public import LNF.Reducible.BackUpdate
public import LNF.Reducible.ResidualCollect
import LNF.Reducible.CollectFrames
import LNF.Reducible.Self

public section

/-! Exact back-insertion body delta for the actual dynamic collector.
The two oracle bodies and the common pre-header state are derived from real
static executions. Old direct members form a predecessor-closed absorbed
set. Frozen header queries compute the updated stage owners below the head;
validated full-body reads then transport the executable residual collector. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u} [DecidableEq V]

theorem back_old_headers_proper (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (oldFinal : CollapseState V) (oldRun : collapse I = some oldFinal)
    (source head : V) : ProperEffective (withBackEdge I source head true).jungle oldFinal.headers emptyOverlay := by
  intro v p link
  change oldFinal.headers v = some p at link
  exact (collapse_stage_invariant I registered unique oldRun).links v p link

@[expose] def backCollection (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (oldFinal : CollapseState V) (oldRun : collapse I = some oldFinal)
    (source head : V) : CollectInputs V :=
  let current := withBackEdge I source head true
  let proper := back_old_headers_proper I registered unique oldFinal oldRun source head
  dynamicCollection current oldFinal.headers emptyOverlay proper head
    (repairSeeds current oldFinal.headers emptyOverlay proper head)

theorem back_collection_delta_boundary (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (source head : V) (back : staticBack I source head = true)
    (oldFinal newFinal before : CollapseState V) (oldRun : collapse I = some oldFinal)
    (newRun : collapse (withBackEdge I source head true) = some newFinal) (history rest : List V)
    (split : reversePreorder I = history ++ head :: rest)
    (oldPrefix : collapseStages I history initialState = some before)
    (newPrefix : collapseStages (withBackEdge I source head true) history initialState = some before) :
    ∃ body, collectValidate (backCollection I registered unique oldFinal oldRun source head) = some body ∧
      (∀ v, v ∈ body ↔ v ∈ newFinal.bodies head ∧ v ∉ oldFinal.bodies head) ∧
      body.Nodup ∧ body.length ≤ I.vertices.length := by
  let current := withBackEdge I source head true
  let proper := back_old_headers_proper I registered unique oldFinal oldRun source head
  let D := backCollection I registered unique oldFinal oldRun source head
  let C := staticCollection current before head
  let absorbed := fun v => decide (v ∈ oldFinal.bodies head)
  let R := suppressAbsorbed C absorbed
  have beforeInv := collapse_boundary_invariants I registered unique before head history rest split oldPrefix
  have oldMembers := collapse_member_invariant I registered unique oldRun
  have oldCollected := collapse_boundary_collected_body I registered unique oldFinal before head history rest oldRun split oldPrefix
  have newCollected := collapse_boundary_collected_body current registered unique newFinal before head history rest newRun split newPrefix
  have queryOwner : ∀ w, I.jungle.Anc head w → D.lift w = before.owner w := by
    intro w below
    change findLoopHead I.jungle oldFinal.headers (collapse_strict_headers I registered unique oldRun) w head = before.owner w
    exact collapse_final_query_boundary I registered unique oldFinal before head history rest oldRun split oldPrefix w below
  have headed : ∀ key, D.eff key = some head ↔ key ∈ oldFinal.bodies head := by
    intro key
    exact (oldMembers.bodies head key).symm
  have closed : ∀ w v, absorbed v = true → expand C w v = true → absorbed w = true := by
    intro w v included edge
    have inOld : v ∈ oldFinal.bodies head := of_decide_eq_true included
    have oldEdge : expand (staticCollection I before head) w v = true := by
      rw [static_expand_back_equal I source head true back before head]
      exact edge
    have previous := (collected_body_exact _ registered oldCollected v).mp inOld
    exact decide_eq_true ((collected_body_exact _ registered oldCollected w).mpr (PredClosure.pred oldEdge previous))
  obtain ⟨body, reducedCollected, difference, once, bound⟩ := collect_suppressAbsorbed C registered absorbed closed newCollected
  have fresh := stage_header_unprocessed I.jungle history.reverse head beforeInv.2.2
  have freshOwner := stage_fresh_owner I.jungle history.reverse before beforeInv.1 head fresh
  have sameSeeds : D.seeds = R.seeds := by
    funext key
    apply Bool.eq_iff_iff.mpr
    change repairSeeds current oldFinal.headers emptyOverlay proper head key = true ↔
      (staticSeeds current before head key && decide (absorbed key = false)) = true
    rw [Bool.and_eq_true, decide_eq_true_eq, repairSeeds_iff]
    constructor
    · rintro ⟨z, inRegistry, edge, isBack, query, different, unabsorbed⟩
      have below := ((staticBack_iff current z head).mp isBack).2
      have owner : before.owner z = key := (queryOwner z below).symm.trans query
      have seed := (staticSeeds_iff current before head key).mpr
        ⟨z, inRegistry, edge, ((staticBack_iff current z head).mp isBack).1, below, owner⟩
      refine ⟨seed, ?_⟩
      apply Bool.eq_false_iff.mpr
      intro already
      have member : key ∈ oldFinal.bodies head := of_decide_eq_true already
      exact unabsorbed ((headed key).mpr member)
    · rintro ⟨seed, outside⟩
      obtain ⟨z, inRegistry, edge, different, below, owner⟩ := (staticSeeds_iff current before head key).mp seed
      have isBack := (staticBack_iff current z head).mpr ⟨different, below⟩
      have query : D.lift z = key := (queryOwner z below).trans owner
      have notHead : key ≠ head := by
        intro same
        exact different (freshOwner z (owner.trans same))
      have unabsorbed : D.eff key ≠ some head := by
        intro link
        have inside : absorbed key = true := decide_eq_true ((headed key).mp link)
        rw [outside] at inside
        contradiction
      exact ⟨z, inRegistry, edge, isBack, query, notHead, unabsorbed⟩
  have guards : ∀ key, decide (R.eff key ≠ some head) = decide (D.eff key ≠ some head) := by
    intro key
    by_cases member : key ∈ oldFinal.bodies head
    · have link := (headed key).mpr member
      simp [R, suppressAbsorbed, absorbed, C, staticCollection, member, link]
    · have notHead : D.eff key ≠ some head := fun link => member ((headed key).mp link)
      simp [R, suppressAbsorbed, absorbed, C, staticCollection, member, notHead]
  have fullSpec := (collect_success C registered (newFinal.bodies head)).mp newCollected
  have readBelow : ∀ v, v ∈ body → ∀ w, rawCandidate C w v = true → I.jungle.Anc head w := by
    intro v included w candidate
    have valid := fullSpec.2.2 v ((difference v).mp included).1 w candidate
    have ownerBelow : I.jungle.Anc head (before.owner w) := by
      apply (ancestor_iff_interval I.jungle head (before.owner w)).mpr
      exact of_decide_eq_true valid
    exact ancestor_trans ownerBelow (beforeInv.1.subtree w)
  have edges : ∀ v, v ∈ body → ∀ key, expand R key v = expand D key v := by
    intro v included key
    have reads : liftedRead R key v = liftedRead D key v := by
      change (current.vertices.any (fun w => rawCandidate C w v && decide (before.owner w = key))) =
        (current.vertices.any (fun w => rawCandidate C w v && decide (D.lift w = key)))
      apply congrArg (fun test => current.vertices.any test)
      funext w
      by_cases candidate : rawCandidate C w v = true
      · rw [queryOwner w (readBelow v included w candidate)]
      · have absent := Bool.eq_false_iff.mpr candidate
        simp only [absent, Bool.false_and]
    change (liftedRead R key v && decide (key ≠ head) && decide (R.eff key ≠ some head)) =
      (liftedRead D key v && decide (key ≠ head) && decide (D.eff key ≠ some head))
    rw [reads, guards key]
  have reducedSpec := (collect_success R registered body).mp reducedCollected
  have checks : ∀ v, v ∈ body → checkAt R v = checkAt D v := by
    intro v included
    have oldCheck : checkAt R v = true := by
      apply (allImplies_true R.vertices registered _ _).mpr
      exact reducedSpec.2.2 v included
    have newCheck : checkAt D v = true := by
      apply (allImplies_true D.vertices registered _ _).mpr
      intro w candidate
      exact (repair_allowed_lift_iff current oldFinal.headers emptyOverlay proper head w).mpr
        (readBelow v included w candidate)
    exact oldCheck.trans newCheck.symm
  have accepted := collect_success_read_frame R D registered rfl sameSeeds.symm rfl reducedCollected edges checks
  refine ⟨body, accepted, ?_, once, bound⟩
  intro v
  simpa [absorbed] using difference v

/-- Actual runs supply every boundary and body witness; no oracle body is an input field. -/
theorem back_collect_delta_exact (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (source head : V) (back : staticBack I source head = true)
    (oldFinal newFinal : CollapseState V) (oldRun : collapse I = some oldFinal)
    (newRun : collapse (withBackEdge I source head true) = some newFinal) :
    ∃ body, collectValidate (backCollection I registered unique oldFinal oldRun source head) = some body ∧
      (∀ v, v ∈ body ↔ v ∈ newFinal.bodies head ∧ v ∉ oldFinal.bodies head) ∧
      body.Nodup ∧ body.length ≤ I.vertices.length := by
  obtain ⟨history, rest, before, split, oldPrefix, newPrefix, _, _⟩ :=
    back_update_actual_boundary I registered unique source head true back oldFinal oldRun
  exact back_collection_delta_boundary I registered unique source head back oldFinal newFinal before oldRun newRun
    history rest split oldPrefix newPrefix

/-- Exactly one previously unabsorbed inserted source can supply a live seed. -/
theorem backCollection_source_seed (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (source head : V) (back : staticBack I source head = true)
    (oldFinal : CollapseState V) (oldRun : collapse I = some oldFinal) (key : V) :
    let D := backCollection I registered unique oldFinal oldRun source head
    D.seeds key = true ↔ D.lift source = key ∧ D.eff key ≠ some head := by
  dsimp only
  let current := withBackEdge I source head true
  let proper := back_old_headers_proper I registered unique oldFinal oldRun source head
  let D := backCollection I registered unique oldFinal oldRun source head
  obtain ⟨history, rest, before, split, oldPrefix, _, _, _⟩ :=
    back_update_actual_boundary I registered unique source head true back oldFinal oldRun
  have beforeInv := collapse_boundary_invariants I registered unique before head history rest split oldPrefix
  have oldCollected := collapse_boundary_collected_body I registered unique oldFinal before head history rest oldRun split oldPrefix
  have queryOwner : ∀ w, I.jungle.Anc head w → D.lift w = before.owner w := by
    intro w below
    change findLoopHead I.jungle oldFinal.headers (collapse_strict_headers I registered unique oldRun) w head = before.owner w
    exact collapse_final_query_boundary I registered unique oldFinal before head history rest oldRun split oldPrefix w below
  have oldMembers := collapse_member_invariant I registered unique oldRun
  have oldHeaded : ∀ v, v ∈ oldFinal.bodies head → D.eff v = some head :=
    fun v included => (oldMembers.bodies head v).mp included
  have sourceBack := (staticBack_iff I source head).mp back
  have sourceQuery := queryOwner source sourceBack.2
  have fresh := stage_header_unprocessed I.jungle history.reverse head beforeInv.2.2
  have freshOwner := stage_fresh_owner I.jungle history.reverse before beforeInv.1 head fresh
  change repairSeeds current oldFinal.headers emptyOverlay proper head key = true ↔ _
  rw [repairSeeds_iff]
  constructor
  · rintro ⟨z, inRegistry, edge, isBack, query, _, unabsorbed⟩
    have classified := (staticBack_iff current z head).mp isBack
    have owner : before.owner z = key := (queryOwner z classified.2).symm.trans query
    have seed := (staticSeeds_iff current before head key).mpr ⟨z, inRegistry, edge, classified.1, classified.2, owner⟩
    rw [staticSeeds_insert_back I source head (registered source) back before key] at seed
    simp only [Bool.or_eq_true, decide_eq_true_eq] at seed
    rcases seed with oldSeed | inserted
    · have included := (collected_body_exact _ registered oldCollected key).mpr (PredClosure.seed oldSeed)
      exact False.elim (unabsorbed (oldHeaded key included))
    · exact ⟨sourceQuery.trans inserted, unabsorbed⟩
  · rintro ⟨sourceEqual, unabsorbed⟩
    have different : key ≠ head := by
      intro same
      have owner : before.owner source = head := sourceQuery.symm.trans (sourceEqual.trans same)
      exact sourceBack.1 (freshOwner source owner)
    exact ⟨source, registered source, by simp [current, withBackEdge], back, sourceEqual, different, unabsorbed⟩

/-- The exact singleton seed passed to the source's collapse helper. -/
@[expose] def backSourceCollection (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (oldFinal : CollapseState V) (oldRun : collapse I = some oldFinal)
    (source head : V) : CollectInputs V :=
  let D := backCollection I registered unique oldFinal oldRun source head
  { D with seeds := fun key => decide (D.lift source = key) }

/-- The source insertion branch: absorb the singleton query, or skip an old direct member. -/
@[expose] def backInsertionBody (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (oldFinal : CollapseState V) (oldRun : collapse I = some oldFinal)
    (source head : V) : Option (List V) :=
  let D := backCollection I registered unique oldFinal oldRun source head
  if D.eff (D.lift source) = some head then some []
  else collectValidate (backSourceCollection I registered unique oldFinal oldRun source head)

/-- Singleton insertion and scanning all surviving back sources are the same computation. -/
theorem backInsertionBody_eq_collection (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (source head : V) (back : staticBack I source head = true)
    (oldFinal : CollapseState V) (oldRun : collapse I = some oldFinal) :
    backInsertionBody I registered unique oldFinal oldRun source head =
      collectValidate (backCollection I registered unique oldFinal oldRun source head) := by
  let D := backCollection I registered unique oldFinal oldRun source head
  change (if D.eff (D.lift source) = some head then some []
    else collectValidate { D with seeds := fun key => decide (D.lift source = key) }) = collectValidate D
  by_cases already : D.eff (D.lift source) = some head
  · rw [if_pos already]
    have empty : D.vertices.any D.seeds = false := by
      apply List.any_eq_false.mpr
      intro key _ seed
      obtain ⟨same, unabsorbed⟩ := (backCollection_source_seed I registered unique source head back oldFinal oldRun key).mp seed
      apply unabsorbed
      rw [← same]
      exact already
    exact (collect_seedless D registered empty).symm
  · rw [if_neg already]
    have seeds : D.seeds = fun key => decide (D.lift source = key) := by
      funext key
      apply Bool.eq_iff_iff.mpr
      have formula : D.seeds key = true ↔ D.lift source = key ∧ D.eff key ≠ some head :=
        backCollection_source_seed I registered unique source head back oldFinal oldRun key
      rw [formula, decide_eq_true_eq]
      exact ⟨And.left, fun same => ⟨same, by rw [← same]; exact already⟩⟩
    exact (collect_query_ext D { D with seeds := fun key => decide (D.lift source = key) }
      rfl rfl rfl rfl rfl seeds rfl).symm

/-- Adding a back edge keeps the chosen DFS jungle a valid configuration. -/
theorem withBackEdge_insert_valid (I : CollapseInputs V) (valid : ValidInput I) (source head : V)
    (back : staticBack I source head = true) : ValidInput (withBackEdge I source head true) := by
  refine ⟨?_, ?_⟩
  · intro a b tree
    exact withBackEdge_insert_mono I source head a b (valid.realTree a b tree)
  · intro a b edge
    rcases edge with ⟨w, v, sourceEq, targetEq, real⟩ | virtual
    · cases sourceEq
      cases targetEq
      by_cases changed : w = source ∧ v = head
      · rcases changed with ⟨sameSource, sameTarget⟩
        subst w
        subst v
        exact Or.inr (Or.inl (real_tree_lift ((staticBack_iff I source head).mp back).2))
      · have old : I.edge w v = true := by simpa [withBackEdge, changed] using real
        exact valid.dfs _ _ (Or.inl ⟨w, v, rfl, rfl, old⟩)
    · exact valid.dfs a b (Or.inr virtual)

/-- The paper's termination/body-identity lemma, with reducibility discharged
through the proved HU/static equivalence and the actual singleton branch. -/
theorem collect_delta_exact (I : CollapseInputs V) (valid : ValidInput I) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (source head : V) (back : staticBack I source head = true)
    (oldFinal : CollapseState V) (oldRun : collapse I = some oldFinal)
    (reducible : ReducibleFlow.Formal.HUreducible (collapseGraph (withBackEdge I source head true)) none) :
    ∃ newFinal body, collapse (withBackEdge I source head true) = some newFinal ∧
      backInsertionBody I registered unique oldFinal oldRun source head = some body ∧
      (∀ v, v ∈ body ↔ v ∈ newFinal.bodies head ∧ v ∉ oldFinal.bodies head) ∧
      body.Nodup ∧ body.length ≤ I.vertices.length := by
  have currentValid := withBackEdge_insert_valid I valid source head back
  have accepted := (j_reducible_iff_augmented_hu (withBackEdge I source head true) currentValid registered unique).mpr reducible
  obtain ⟨newFinal, newRun⟩ := accepted
  obtain ⟨body, collected, difference, once, bound⟩ :=
    back_collect_delta_exact I registered unique source head back oldFinal newFinal oldRun newRun
  exact ⟨newFinal, body, newRun,
    (backInsertionBody_eq_collection I registered unique source head back oldFinal oldRun).trans collected,
    difference, once, bound⟩

/-- Every legal pop order in the actual singleton branch computes the same
body delta, terminates with no duplicate pops, and validates all its reads. -/
theorem collect_delta_any_pop (I : CollapseInputs V) (valid : ValidInput I) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (source head : V) (back : staticBack I source head = true)
    (oldFinal : CollapseState V) (oldRun : collapse I = some oldFinal)
    (reducible : ReducibleFlow.Formal.HUreducible (collapseGraph (withBackEdge I source head true)) none)
    (unabsorbed : (backCollection I registered unique oldFinal oldRun source head).eff
      ((backCollection I registered unique oldFinal oldRun source head).lift source) ≠ some head)
    (body : List V)
    (run : WorklistRun (expand (backSourceCollection I registered unique oldFinal oldRun source head)) I.vertices
      (backSourceCollection I registered unique oldFinal oldRun source head).seeds body) :
    ∃ newFinal, collapse (withBackEdge I source head true) = some newFinal ∧
      (∀ v, v ∈ body ↔ v ∈ newFinal.bodies head ∧ v ∉ oldFinal.bodies head) ∧
      body.Nodup ∧ body.length ≤ I.vertices.length ∧
      ∀ v, v ∈ body → ∀ w,
        rawCandidate (backSourceCollection I registered unique oldFinal oldRun source head) w v = true →
        (backSourceCollection I registered unique oldFinal oldRun source head).allowed
          ((backSourceCollection I registered unique oldFinal oldRun source head).lift w) = true := by
  let D := backCollection I registered unique oldFinal oldRun source head
  let S := backSourceCollection I registered unique oldFinal oldRun source head
  obtain ⟨newFinal, canonical, newRun, canonicalRun, difference, _, _⟩ :=
    collect_delta_exact I valid registered unique source head back oldFinal oldRun reducible
  have collected : collectValidate S = some canonical := by
    change (if D.eff (D.lift source) = some head then some [] else collectValidate S) = some canonical at canonicalRun
    have notHead : D.eff (D.lift source) ≠ some head := unabsorbed
    rw [if_neg notHead] at canonicalRun
    exact canonicalRun
  have same : ∀ v, v ∈ body ↔ v ∈ canonical := by
    intro v
    exact (worklist_run_exact_registered registered run v).trans
      (collected_body_exact S registered collected v).symm
  have finite := worklist_run_spec run
  have checked := (collect_success S registered canonical).mp collected
  refine ⟨newFinal, newRun, fun v => (same v).trans (difference v), finite.once, finite.pops, ?_⟩
  intro v included w candidate
  exact checked.2.2 v ((same v).mp included) w candidate

end LNF.Reducible
