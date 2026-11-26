module

public import LNF.Reducible.DeletionAffectedEntries

public section

/-! An actual ascent cannot jump over an old enclosing header. It either
stops at or below that header, or produces a completed sweep there with
literal seeds, frozen original reads and retained body assignments. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

omit [DecidableEq V] in
theorem header_member_parent_of_link (headers : V → Option V) {outer vertex parent : V}
    (member : TransitiveMembers headers outer vertex) (link : headers vertex = some parent) :
    outer = parent ∨ TransitiveMembers headers outer parent := by
  cases member with
  | direct headed => exact Or.inl (Option.some.inj (headed.symm.trans link))
  | @inner middle vertex prior headed =>
      have same : middle = parent := Option.some.inj (headed.symm.trans link)
      subst middle
      exact Or.inr prior

@[expose] def DeletionAscentSweepWitness (I : CollapseInputs V) (query : V → V) (head : V)
    (original : V → Option V) (ascent : DeletionAscentResult V) (level : V) : Prop :=
  ∃ initial swept n, DeletionAscentShape I.jungle head level initial ∧
    initial.queue = deletionSweepSeeds I query head level initial.headers initial.body ∧
    (∀ vertex, vertex ∉ initial.body → initial.headers vertex = original vertex) ∧
    DeletionSweepRun I query head level initial swept n ∧ swept.queue = [] ∧
    (∀ vertex, I.jungle.pre (some vertex) ≤ I.jungle.pre (some head) → swept.headers vertex = original vertex) ∧
    DeletionBodyParentChain I.jungle head level swept ∧
    (∀ vertex, vertex ∈ swept.body → vertex ∈ ascent.state.body) ∧
    (∀ vertex, vertex ∈ swept.body → ascent.state.headers vertex = swept.headers vertex)

theorem deletionAscentRun_first_sweep_witness {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    (original : V → Option V) (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial ascent iterations pops)
    (notStop : ¬ DeletionSweepShortcut I.jungle initial)
    (seeded : initial.queue = deletionSweepSeeds I query head level initial.headers initial.body)
    (frame : ∀ vertex, vertex ∉ initial.body → initial.headers vertex = original vertex)
    (outerFrame : ∀ vertex, I.jungle.pre (some vertex) ≤ I.jungle.pre (some head) → initial.headers vertex = original vertex)
    (chain : DeletionBodyParentChain I.jungle head level initial) :
    DeletionAscentSweepWitness I query head original ascent level := by
  revert shape notStop seeded frame outerFrame chain
  induction run with
  | shortcut level state stop => intro shape notStop; exact False.elim (notStop stop)
  | finish_none notStop sweep empty next =>
      intro shape ignored seeded frame outerFrame chain
      refine ⟨_, _, _, shape, seeded, frame, sweep, empty, ?_, deletionSweepRun_body_parent_chain shape sweep chain,
        fun _ visited => visited, fun _ _ => rfl⟩
      intro vertex below
      exact (deletionSweepRun_outer_header_frame (deletionAscentShape_enclosing shape) shape.sweep sweep vertex below).trans
        (outerFrame vertex below)
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro shape ignored seeded frame outerFrame chain
      refine ⟨_, _, _, shape, seeded, frame, sweep, empty, ?_, deletionSweepRun_body_parent_chain shape sweep chain,
        fun _ visited => visited, fun _ _ => rfl⟩
      intro vertex below
      exact (deletionSweepRun_outer_header_frame (deletionAscentShape_enclosing shape) shape.sweep sweep vertex below).trans
        (outerFrame vertex below)
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      intro shape ignored seeded frame outerFrame chain
      have nextShape := deletionAscentShape_parent (query := query) (deletionAscentShape_after_sweep shape sweep) next
      refine ⟨_, _, _, shape, seeded, frame, sweep, empty, ?_, deletionSweepRun_body_parent_chain shape sweep chain,
        fun vertex visited => deletionAscentRun_body_mono tail vertex visited,
        fun vertex visited => deletionAscentRun_initial_body_header_frame nextShape tail vertex visited⟩
      intro vertex below
      exact (deletionSweepRun_outer_header_frame (deletionAscentShape_enclosing shape) shape.sweep sweep vertex below).trans
        (outerFrame vertex below)

theorem deletionAscentRun_enclosing_passage {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    (original : V → Option V) (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial ascent iterations pops)
    (seeded : initial.queue = deletionSweepSeeds I query head level initial.headers initial.body)
    (frame : ∀ vertex, vertex ∉ initial.body → initial.headers vertex = original vertex)
    (outerFrame : ∀ vertex, I.jungle.pre (some vertex) ≤ I.jungle.pre (some head) → initial.headers vertex = original vertex)
    (chain : DeletionBodyParentChain I.jungle head level initial)
    {outer : V} (above : outer = level ∨ TransitiveMembers initial.headers outer level) :
    (∃ destination, ascent.destination = some destination ∧
      (outer = destination ∨ TransitiveMembers ascent.state.headers outer destination)) ∨
    DeletionAscentSweepWitness I query head original ascent outer := by
  revert shape seeded frame outerFrame chain above
  induction run with
  | shortcut level state stop =>
      intro shape seeded frame outerFrame chain above
      exact Or.inl ⟨level, rfl, above⟩
  | @finish_none level initial swept n notStop sweep empty next =>
      intro shape seeded frame outerFrame chain above
      rcases above with same | member
      · subst outer
        exact Or.inr (deletionAscentRun_first_sweep_witness original shape
          (DeletionAscentRun.finish_none notStop sweep empty next) notStop seeded frame outerFrame chain)
      · have oldNone : initial.headers level = none :=
          (deletionSweepRun_level_frame (deletionAscentShape_enclosing shape) shape.sweep sweep).symm.trans next
        cases member with
        | direct headed => change initial.headers level = some outer at headed; rw [oldNone] at headed; cases headed
        | @inner middle level prior headed => change initial.headers level = some middle at headed; rw [oldNone] at headed; cases headed
  | @finish_empty level parent initial swept n notStop sweep empty next pendingEmpty =>
      intro shape seeded frame outerFrame chain above
      rcases above with same | member
      · subst outer
        exact Or.inr (deletionAscentRun_first_sweep_witness original shape
          (DeletionAscentRun.finish_empty notStop sweep empty next pendingEmpty) notStop seeded frame outerFrame chain)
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
      intro shape seeded frame outerFrame chain above
      rcases above with same | member
      · subst outer
        exact Or.inr (deletionAscentRun_first_sweep_witness original shape
          (DeletionAscentRun.ascend notStop sweep empty next pendingNonempty tail) notStop seeded frame outerFrame chain)
      · have sweptShape := deletionAscentShape_after_sweep shape sweep
        have nextShape := deletionAscentShape_parent (query := query) sweptShape next
        have levelBound : I.jungle.pre (some level) ≤ I.jungle.pre (some head) := by
          rcases shape.chain with same | nested
          · subst level; exact Nat.le_refl _
          · exact Nat.le_of_lt (transitive_members_strict I.jungle initial.headers
              (fun p v link => deletionSweepShape_strict shape.sweep v p link) nested)
        have preserved := transitive_members_rank_prefix_mono I.jungle initial.headers swept.headers
          (deletionSweepShape_strict shape.sweep) (I.jungle.pre (some head))
          (fun vertex below => (deletionSweepRun_outer_header_frame (deletionAscentShape_enclosing shape) shape.sweep sweep vertex below).symm)
          member levelBound
        have nextAbove := header_member_parent_of_link swept.headers preserved next
        have nextFrame : ∀ vertex, vertex ∉ swept.body → swept.headers vertex = original vertex := by
          intro vertex outside
          have prior : vertex ∉ initial.body := fun visited => outside (deletionSweepRun_initial_body sweep vertex visited)
          exact (deletionSweepRun_header_frame sweep vertex outside).trans (frame vertex prior)
        have nextOuterFrame : ∀ vertex, I.jungle.pre (some vertex) ≤ I.jungle.pre (some head) → swept.headers vertex = original vertex := by
          intro vertex below
          exact (deletionSweepRun_outer_header_frame (deletionAscentShape_enclosing shape) shape.sweep sweep vertex below).trans
            (outerFrame vertex below)
        exact ih nextShape rfl nextFrame nextOuterFrame
          (deletionBodyParentChain_reseed (deletionSweepRun_body_parent_chain shape sweep chain) next) nextAbove

end LNF.Reducible
