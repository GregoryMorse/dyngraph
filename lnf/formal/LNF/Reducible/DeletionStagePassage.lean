module

public import LNF.Reducible.DeletionAscentStages

public section

/-! Passage through actual source-reachable enclosing stages. The witness
retains its stage certificate, so operational freshness and literal seeds
can be derived when proving surviving natural-return capture. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

def DeletionStageSweepWitness (I : CollapseInputs V) (query : V → V) (head : V)
    (base : DeletionSweepState V) (ascent : DeletionAscentResult V) (level : V) : Prop :=
  ∃ initial swept n, DeletionAscentStage I query head base level initial ∧
    DeletionSweepRun I query head level initial swept n ∧ swept.queue = [] ∧
    (∀ vertex, vertex ∈ swept.body → vertex ∈ ascent.state.body) ∧
    (∀ vertex, vertex ∈ swept.body → ascent.state.headers vertex = swept.headers vertex)

theorem deletionAscentRun_first_stage_sweep {I : CollapseInputs V} {query : V → V} {head level : V}
    {base initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    (initialShape : DeletionAscentShape I.jungle head head base) (emptyBody : base.body = [])
    (initialSeeds : base.queue = deletionSweepSeeds I query head head base.headers base.body)
    (stage : DeletionAscentStage I query head base level initial)
    (run : DeletionAscentRun I query head level initial ascent iterations pops)
    (notStop : ¬ DeletionSweepShortcut I.jungle initial) :
    DeletionStageSweepWitness I query head base ascent level := by
  have shape := (deletionAscentStage_invariants initialShape emptyBody initialSeeds stage).1
  cases run with
  | shortcut level state stop => exact False.elim (notStop stop)
  | finish_none notStop sweep empty next =>
      exact ⟨_, _, _, stage, sweep, empty, fun _ visited => visited, fun _ _ => rfl⟩
  | finish_empty notStop sweep empty next pendingEmpty =>
      exact ⟨_, _, _, stage, sweep, empty, fun _ visited => visited, fun _ _ => rfl⟩
  | ascend notStop sweep empty next pendingNonempty tail =>
      have nextShape := deletionAscentShape_parent (query := query) (deletionAscentShape_after_sweep shape sweep) next
      exact ⟨_, _, _, stage, sweep, empty,
        fun vertex visited => deletionAscentRun_body_mono tail vertex visited,
        fun vertex visited => deletionAscentRun_initial_body_header_frame nextShape tail vertex visited⟩

theorem deletionAscentRun_stage_passage {I : CollapseInputs V} {query : V → V} {head level : V}
    {base initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    (initialShape : DeletionAscentShape I.jungle head head base) (emptyBody : base.body = [])
    (initialSeeds : base.queue = deletionSweepSeeds I query head head base.headers base.body)
    (stage : DeletionAscentStage I query head base level initial)
    (run : DeletionAscentRun I query head level initial ascent iterations pops)
    {outer : V} (above : outer = level ∨ TransitiveMembers initial.headers outer level) :
    (∃ destination, ascent.destination = some destination ∧
      (outer = destination ∨ TransitiveMembers ascent.state.headers outer destination)) ∨
    DeletionStageSweepWitness I query head base ascent outer := by
  revert stage above
  induction run with
  | shortcut level state stop =>
      intro stage above
      exact Or.inl ⟨level, rfl, above⟩
  | @finish_none level initial swept n notStop sweep empty next =>
      intro stage above
      have shape := (deletionAscentStage_invariants initialShape emptyBody initialSeeds stage).1
      rcases above with same | member
      · subst outer
        exact Or.inr (deletionAscentRun_first_stage_sweep initialShape emptyBody initialSeeds stage
          (DeletionAscentRun.finish_none notStop sweep empty next) notStop)
      · have oldNone : initial.headers level = none :=
          (deletionSweepRun_level_frame (deletionAscentShape_enclosing shape) shape.sweep sweep).symm.trans next
        cases member with
        | direct headed => change initial.headers level = some outer at headed; rw [oldNone] at headed; cases headed
        | @inner middle level prior headed => change initial.headers level = some middle at headed; rw [oldNone] at headed; cases headed
  | @finish_empty level parent initial swept n notStop sweep empty next pendingEmpty =>
      intro stage above
      have shape := (deletionAscentStage_invariants initialShape emptyBody initialSeeds stage).1
      rcases above with same | member
      · subst outer
        exact Or.inr (deletionAscentRun_first_stage_sweep initialShape emptyBody initialSeeds stage
          (DeletionAscentRun.finish_empty notStop sweep empty next pendingEmpty) notStop)
      · have levelBound : I.jungle.pre (some level) ≤ I.jungle.pre (some head) := by
          rcases shape.chain with same | nested
          · subst level; exact Nat.le_refl _
          · exact Nat.le_of_lt (transitive_members_strict I.jungle initial.headers
              (fun p v link => deletionSweepShape_strict shape.sweep v p link) nested)
        have preserved := transitive_members_rank_prefix_mono I.jungle initial.headers swept.headers
          (deletionSweepShape_strict shape.sweep) (I.jungle.pre (some head))
          (fun vertex below => (deletionSweepRun_outer_header_frame (deletionAscentShape_enclosing shape) shape.sweep sweep vertex below).symm)
          member levelBound
        exact Or.inl ⟨parent, rfl, header_member_parent_of_link swept.headers preserved next⟩
  | @ascend level parent initial swept n iterations pops result notStop sweep empty next pendingNonempty tail ih =>
      intro stage above
      have shape := (deletionAscentStage_invariants initialShape emptyBody initialSeeds stage).1
      rcases above with same | member
      · subst outer
        exact Or.inr (deletionAscentRun_first_stage_sweep initialShape emptyBody initialSeeds stage
          (DeletionAscentRun.ascend notStop sweep empty next pendingNonempty tail) notStop)
      · have levelBound : I.jungle.pre (some level) ≤ I.jungle.pre (some head) := by
          rcases shape.chain with same | nested
          · subst level; exact Nat.le_refl _
          · exact Nat.le_of_lt (transitive_members_strict I.jungle initial.headers
              (fun p v link => deletionSweepShape_strict shape.sweep v p link) nested)
        have preserved := transitive_members_rank_prefix_mono I.jungle initial.headers swept.headers
          (deletionSweepShape_strict shape.sweep) (I.jungle.pre (some head))
          (fun vertex below => (deletionSweepRun_outer_header_frame (deletionAscentShape_enclosing shape) shape.sweep sweep vertex below).symm)
          member levelBound
        exact ih (DeletionAscentStage.parent stage notStop sweep empty next pendingNonempty)
          (header_member_parent_of_link swept.headers preserved next)

theorem deletionStageSweepWitness_captures_natural (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (head level key : V) (base : DeletionSweepState V)
    (strict : StrictHeaders I.jungle base.headers)
    (proper : ∀ v p, base.headers v = some p → I.jungle.Anc p v)
    (entries : FamilyEntries I base.headers) (backs : SaturatedBackMembers I base.headers)
    (initialShape : DeletionAscentShape I.jungle head head base) (emptyBody : base.body = [])
    (initialSeeds : base.queue = deletionSweepSeeds I (fun v => findLoopHead I.jungle base.headers strict v head)
      head head base.headers base.body)
    {ascent : DeletionAscentResult V}
    (witness : DeletionStageSweepWitness I (fun v => findLoopHead I.jungle base.headers strict v head) head base ascent level)
    (different : level ≠ head) (headed : base.headers key = some level)
    (placement : (I.jungle.Anc head key ∧ head ≠ key) ∨ I.jungle.post (some key) < I.jungle.pre (some head))
    (natural : NaturalMembers I level key) :
    key ∈ ascent.state.body ∧ ascent.state.headers key = some level := by
  obtain ⟨initial, swept, n, stage, run, empty, included, retained⟩ := witness
  have captured := deletionAscentStage_sweep_captures_natural I valid registered head level key base initial strict proper entries backs
    initialShape emptyBody initialSeeds stage different headed placement run empty natural
  have fresh := deletionAscentStage_original_level_fresh initialShape emptyBody initialSeeds stage different headed
  have assigned := deletionSweepRun_new_body_headed run key captured fresh
  exact ⟨included key captured, (retained key captured).trans assigned⟩

theorem deletionAscentRun_enclosing_natural_passage (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (head level key : V) (base : DeletionSweepState V)
    (strict : StrictHeaders I.jungle base.headers)
    (proper : ∀ v p, base.headers v = some p → I.jungle.Anc p v)
    (entries : FamilyEntries I base.headers) (backs : SaturatedBackMembers I base.headers)
    (initialShape : DeletionAscentShape I.jungle head head base) (emptyBody : base.body = [])
    (initialSeeds : base.queue = deletionSweepSeeds I (fun v => findLoopHead I.jungle base.headers strict v head)
      head head base.headers base.body)
    {ascent : DeletionAscentResult V} {iterations pops : Nat}
    (run : DeletionAscentRun I (fun v => findLoopHead I.jungle base.headers strict v head) head head base ascent iterations pops)
    (above : TransitiveMembers base.headers level head) (different : level ≠ head)
    (headed : base.headers key = some level)
    (placement : (I.jungle.Anc head key ∧ head ≠ key) ∨ I.jungle.post (some key) < I.jungle.pre (some head))
    (natural : NaturalMembers I level key) :
    (∃ destination, ascent.destination = some destination ∧
      (level = destination ∨ TransitiveMembers ascent.state.headers level destination)) ∨
    (key ∈ ascent.state.body ∧ ascent.state.headers key = some level) := by
  rcases deletionAscentRun_stage_passage initialShape emptyBody initialSeeds DeletionAscentStage.initial run (Or.inr above) with stopped | witness
  · exact Or.inl stopped
  · exact Or.inr (deletionStageSweepWitness_captures_natural I valid registered head level key base strict proper entries backs
      initialShape emptyBody initialSeeds witness different headed placement natural)

end LNF.Reducible
