module

public import LNF.Reducible.DeletionOffChainFamilies

public section

/-! Complete final-family semantics at the original common header and at
every header off its strict enclosing chain. Remaining missing members of
actual selected normal deletion are confined to that chain AND the old h
family. No current oracle or desired output forest is supplied. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- ALL surviving h-members, including inherited inner groups, remain in
the final normal forest after non-root ascent/release. Combined with global
soundness this is complete R1 family equality at h, not just a first sweep. -/
theorem executeSourceDeletionNormal_common_family_exact (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target head : V)
    (found : nearestCommonHeader I.jungle state.headers strict source target = some head)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (remaining : List V) (pending : remaining = [findLoopHead I.jungle state.headers strict source head])
    (guarded : ∀ key, key ∈ remaining → state.headers key = some head)
    (notStop : ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers [] remaining)) :
    let current := withBackEdge I source target false
    let proper := (collapse_stage_invariant I registered unique success).links
    let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
    ∀ vertex, TransitiveMembers final.headers head vertex ↔ NaturalMembers current head vertex := by
  dsimp only
  let current := withBackEdge I source target false
  let proper := (collapse_stage_invariant I registered unique success).links
  let query := fun v => findLoopHead I.jungle state.headers strict v head
  let initial := initializeDeletionSweep current query head head state.headers [] remaining
  have shape : DeletionAscentShape current.jungle head head initial :=
    initializeDeletionAscent_shape current query head state.headers remaining proper guarded
  obtain ⟨iterations, pops, trace, run, release, empty, bound, coverage, links, families⟩ :=
    executeSourceDeletionNormal_common_sound I valid registered unique success strict source target head found outside notTree remaining pending guarded notStop
  obtain ⟨first, n, firstRun, firstEmpty, retained⟩ :=
    deletionAscentReleaseRun_first_sweep_retained_headers (I := current) shape rfl notStop run release
  intro vertex
  constructor
  · exact families head vertex
  · intro natural
    obtain ⟨key, captured, inherited⟩ :=
      (common_header_initial_sweep_run_groups_exact I valid registered unique success strict source target head found notTree remaining firstRun firstEmpty vertex).mpr natural
    have firstHeaded := deletionSweepRun_new_body_headed firstRun key captured (by simp [initial, initializeDeletionSweep])
    have oldHeaded : state.headers key = some head :=
      (deletionSweepRun_same_head_headers (I := current) shape.sweep firstRun key).symm.trans firstHeaded
    have finalHeaded := retained key captured
    rcases inherited with same | inner
    · subst vertex
      exact TransitiveMembers.direct finalHeaded
    · have different : key ≠ head := Ne.symm (proper key head oldHeaded).2
      have notEnclosed : ¬ TransitiveMembers state.headers key head := by
        intro member
        have backward := transitive_members_strict I.jungle state.headers (fun p v link => strict v p link) member
        have forward := strict key head oldHeaded
        omega
      have unchanged := deletionAscentReleaseRun_off_chain_members (I := current) shape run release key different notEnclosed vertex
      exact transitive_members_compose _ (TransitiveMembers.direct finalHeaded) (unchanged.mpr inner)

/-- The ACTUAL accepted-edge selector derives every computed head/pending
condition. Complete family equality holds at h AND every header not strictly
containing h; global missing completeness remains only on enclosing heads. -/
theorem executeSelectedDeletionNormal_family_exact_except_enclosing (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target : V) (backCross : Bool)
    (edge : I.edge source target = true) (crossGeometry : backCross = true → ¬ I.jungle.Anc target source)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (head : V) (remaining : List V)
    (selected : chooseDeletionHeader I.jungle state.headers strict source target backCross = some (head, remaining))
    (notStop : ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers [] remaining)) :
    let current := withBackEdge I source target false
    let proper := (collapse_stage_invariant I registered unique success).links
    let guarded := chooseDeletionHeader_pending_guard_of_outside I valid registered unique success strict source target backCross
      edge crossGeometry outside head remaining selected
    let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
    ∀ outer, ¬ TransitiveMembers state.headers outer head →
      ∀ vertex, TransitiveMembers final.headers outer vertex ↔ NaturalMembers current outer vertex := by
  dsimp only
  have heads := chooseDeletionHeader_head_common I valid registered unique success strict source target backCross edge crossGeometry
  have found : nearestCommonHeader I.jungle state.headers strict source target = some head := by
    rw [selected] at heads
    exact heads.symm
  have proper := (collapse_stage_invariant I registered unique success).links
  have pending := chooseDeletionHeader_pending_eq_source_rep I.jungle state.headers strict
    (fun key parent link => (proper key parent link).1) source target backCross outside head remaining selected
  have guarded := chooseDeletionHeader_pending_guard_of_outside I valid registered unique success strict source target backCross
    edge crossGeometry outside head remaining selected
  have atHead := executeSourceDeletionNormal_common_family_exact I valid registered unique success strict source target head found outside notTree remaining pending guarded notStop
  have away := executeSourceDeletionNormal_off_chain_families_exact I valid registered unique success strict source target head found remaining guarded notStop
  intro outer notEnclosed vertex
  by_cases same : outer = head
  · subst outer
    exact atHead vertex
  · exact away outer same notEnclosed vertex

/-- BOTH dimensions of remaining missing-member work are localized: the
header strictly contains original h, and the vertex belongs to old M(h).
This is derived for the complete selected executable, not a desired affected
set or correct final forest assumed in a premise. -/
theorem executeSelectedDeletionNormal_missing_localized (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    {state : CollapseState V} (success : collapse I = some state)
    (strict : StrictHeaders I.jungle state.headers) (source target : V) (backCross : Bool)
    (edge : I.edge source target = true) (crossGeometry : backCross = true → ¬ I.jungle.Anc target source)
    (outside : ¬ I.jungle.Anc source target) (notTree : ¬ I.jungle.realTreeEdge source target)
    (head : V) (remaining : List V)
    (selected : chooseDeletionHeader I.jungle state.headers strict source target backCross = some (head, remaining))
    (notStop : ¬ DeletionSweepShortcut I.jungle (initializeDeletionSweep (withBackEdge I source target false)
      (fun v => findLoopHead I.jungle state.headers strict v head) head head state.headers [] remaining)) :
    let current := withBackEdge I source target false
    let proper := (collapse_stage_invariant I registered unique success).links
    let guarded := chooseDeletionHeader_pending_guard_of_outside I valid registered unique success strict source target backCross
      edge crossGeometry outside head remaining selected
    let final := executeSourceDeletionNormal current registered head state.headers remaining proper guarded notStop
    ∀ outer vertex, NaturalMembers current outer vertex → ¬ TransitiveMembers final.headers outer vertex →
      TransitiveMembers state.headers outer head ∧ TransitiveMembers state.headers head vertex := by
  dsimp only
  have heads := chooseDeletionHeader_head_common I valid registered unique success strict source target backCross edge crossGeometry
  have found : nearestCommonHeader I.jungle state.headers strict source target = some head := by
    rw [selected] at heads
    exact heads.symm
  have guarded := chooseDeletionHeader_pending_guard_of_outside I valid registered unique success strict source target backCross
    edge crossGeometry outside head remaining selected
  have offChain := executeSelectedDeletionNormal_family_exact_except_enclosing I valid registered unique success strict source target backCross
    edge crossGeometry outside notTree head remaining selected notStop
  have offGroup := executeSourceDeletionNormal_outside_families_exact I valid registered unique success strict source target head found outside notTree remaining guarded notStop
  intro outer vertex natural missing
  constructor
  · by_cases containing : TransitiveMembers state.headers outer head
    · exact containing
    · exact False.elim (missing ((offChain outer containing vertex).mpr natural))
  · by_cases member : TransitiveMembers state.headers head vertex
    · exact member
    · exact False.elim (missing ((offGroup vertex member outer).mpr natural))

end LNF.Reducible
