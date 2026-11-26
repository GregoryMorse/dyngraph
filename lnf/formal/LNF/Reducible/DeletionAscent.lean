module

public import LNF.Reducible.DeletionReleaseClosure

public section

/-! The literal source outer loop: all/any ancestry shortcut, completed
inner sweep, actual parent read, NONE/pending-empty stop, and surviving-back
reseed with the shared visited body. Initial type demotion is separate.
No empty-seed stopping rule or correct surviving destination is supplied. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Executable DFS-interval form of the source all/any shortcut. -/
@[expose] def deletionAscentShortcut (J : Jungle V) (state : DeletionSweepState V) : Bool :=
  state.remaining.all (fun key => state.queue.any (fun seed =>
    decide (J.pre (some key) ≤ J.pre (some seed) ∧ J.post (some seed) ≤ J.post (some key))))

omit [DecidableEq V] in
theorem deletionAscentShortcut_iff (J : Jungle V) (state : DeletionSweepState V) :
    deletionAscentShortcut J state = true ↔ DeletionSweepShortcut J state := by
  unfold deletionAscentShortcut
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · intro accepted key pending
    obtain ⟨seed, queued, interval⟩ := accepted key pending
    exact ⟨seed, queued, (ancestor_iff_interval J key seed).mpr interval⟩
  · intro accepted key pending
    obtain ⟨seed, queued, ancestor⟩ := accepted key pending
    exact ⟨seed, queued, (ancestor_iff_interval J key seed).mp ancestor⟩

structure DeletionAscentShape (J : Jungle V) (head level : V) (state : DeletionSweepState V) : Prop where
  sweep : DeletionSweepShape J head level state
  pendingFresh : ∀ key, key ∈ state.remaining → key ∉ state.body
  pendingGuarded : ∀ key, key ∈ state.remaining → state.headers key = some head
  chain : level = head ∨ TransitiveMembers state.headers level head

omit [DecidableEq V] in
theorem deletionAscentShape_enclosing {J : Jungle V} {head level : V} {state : DeletionSweepState V}
    (shape : DeletionAscentShape J head level state) : J.Anc level head := by
  rcases shape.chain with same | member
  · subst level
    exact ancestor_refl J head
  · exact reach_simulate (fun a b link => (shape.sweep.proper b a link).1) (transitive_members_reach member)

omit [DecidableEq V] in
theorem deletionAscentShape_release {J : Jungle V} {head level : V} {state : DeletionSweepState V}
    (shape : DeletionAscentShape J head level state) :
    DeletionReleaseShape J head state.body (deletionReleaseStateOfSweep state) :=
  ⟨shape.sweep.proper, shape.pendingGuarded, shape.pendingFresh⟩

omit [DecidableEq V] in
theorem deletionAscentShape_release_chain {J : Jungle V} {head level : V} {state : DeletionSweepState V}
    (shape : DeletionAscentShape J head level state) :
    DeletionReleaseHeaderChain state.headers head (some level) := by
  refine Or.inr ⟨level, rfl, ?_⟩
  rcases shape.chain with same | member
  · subst level
    exact Reach.refl
  · exact transitive_members_reach member

/-- Residual original-h guards, body freshness and the actual enclosing
header path survive every legal inner sweep prefix. -/
theorem deletionAscentShape_after_sweep {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat}
    (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionSweepRun I query head level initial final n) :
    DeletionAscentShape I.jungle head level final := by
  have enclosing := deletionAscentShape_enclosing shape
  refine ⟨deletionSweepRun_shape enclosing shape.sweep run, ?_, ?_, ?_⟩
  · intro key pending
    exact ((deletionSweepRun_remaining_exact shape.pendingFresh run key).mp pending).2
  · intro key pending
    have kept := (deletionSweepRun_remaining_exact shape.pendingFresh run key).mp pending
    exact (deletionSweepRun_header_frame run key kept.2).trans (shape.pendingGuarded key kept.1)
  · rcases shape.chain with same | member
    · exact Or.inl same
    · exact Or.inr (deletionSweepRun_enclosing_members enclosing shape.sweep run member)

omit [DecidableEq V] in
theorem deletionAscentShape_parent_chain {J : Jungle V} {head level parent : V} {state : DeletionSweepState V}
    (shape : DeletionAscentShape J head level state) (link : state.headers level = some parent) :
    TransitiveMembers state.headers parent head := by
  rcases shape.chain with same | member
  · subst level
    exact TransitiveMembers.direct link
  · exact transitive_members_compose state.headers (TransitiveMembers.direct link) member

omit [DecidableEq V] in
theorem deletionAscentShape_parent_rank {J : Jungle V} {head level parent : V} {state : DeletionSweepState V}
    (shape : DeletionAscentShape J head level state) (link : state.headers level = some parent) :
    J.pre (some parent) < J.pre (some level) :=
  proper_ancestor_pre_lt (shape.sweep.proper level parent link).1 (shape.sweep.proper level parent link).2

/-- Literal surviving-back reseed: preserve headers, body and pending set,
replace only the seed worklist. The query stays tied to original h. -/
@[expose] def deletionAscentReseed (I : CollapseInputs V) (query : V → V) (head level : V)
    (state : DeletionSweepState V) : DeletionSweepState V :=
  initializeDeletionSweep I query head level state.headers state.body state.remaining

theorem deletionAscentShape_parent {I : CollapseInputs V} {query : V → V} {head level parent : V}
    {state : DeletionSweepState V} (shape : DeletionAscentShape I.jungle head level state)
    (link : state.headers level = some parent) :
    DeletionAscentShape I.jungle head parent (deletionAscentReseed I query head parent state) :=
  ⟨initializeDeletionSweep_shape I query head parent state.headers state.body state.remaining shape.sweep.proper shape.sweep.bodyNodup,
    shape.pendingFresh, shape.pendingGuarded, Or.inr (deletionAscentShape_parent_chain (state := state) shape link)⟩

theorem deletionAscentShape_execute_sweep (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head level : V) (state : DeletionSweepState V)
    (shape : DeletionAscentShape I.jungle head level state) :
    DeletionAscentShape I.jungle head level
      (executeDeletionSweep I registered query head level (deletionAscentShape_enclosing shape) state shape.sweep) := by
  obtain ⟨n, run, _⟩ := executeDeletionSweep_run I registered query head level (deletionAscentShape_enclosing shape) state shape.sweep
  exact deletionAscentShape_after_sweep shape run

structure DeletionAscentResult (V : Type u) where
  destination : Option V
  state : DeletionSweepState V

/-- Count actual outer iterations (including the stopping shortcut) and
actual inner pops. Every non-shortcut iteration performs one parent read. -/
inductive DeletionAscentRun (I : CollapseInputs V) (query : V → V) (head : V) :
    V → DeletionSweepState V → DeletionAscentResult V → Nat → Nat → Prop where
  | shortcut (level : V) (state : DeletionSweepState V) (stop : DeletionSweepShortcut I.jungle state) :
      DeletionAscentRun I query head level state ⟨some level, state⟩ 1 0
  | finish_none {level : V} {initial swept : DeletionSweepState V} {n : Nat}
      (notStop : ¬ DeletionSweepShortcut I.jungle initial)
      (sweep : DeletionSweepRun I query head level initial swept n) (empty : swept.queue = [])
      (next : swept.headers level = none) :
      DeletionAscentRun I query head level initial ⟨none, swept⟩ 1 n
  | finish_empty {level parent : V} {initial swept : DeletionSweepState V} {n : Nat}
      (notStop : ¬ DeletionSweepShortcut I.jungle initial)
      (sweep : DeletionSweepRun I query head level initial swept n) (empty : swept.queue = [])
      (next : swept.headers level = some parent) (pendingEmpty : swept.remaining = []) :
      DeletionAscentRun I query head level initial ⟨some parent, swept⟩ 1 n
  | ascend {level parent : V} {initial swept : DeletionSweepState V} {n iterations pops : Nat}
      {result : DeletionAscentResult V}
      (notStop : ¬ DeletionSweepShortcut I.jungle initial)
      (sweep : DeletionSweepRun I query head level initial swept n) (empty : swept.queue = [])
      (next : swept.headers level = some parent) (pendingNonempty : swept.remaining ≠ [])
      (tail : DeletionAscentRun I query head parent (deletionAscentReseed I query head parent swept) result iterations pops) :
      DeletionAscentRun I query head level initial result (1 + iterations) (n + pops)

/-- Total execution of the source outer loop. Continued parent reads have
strictly smaller DFS preorder, even when the inner seed worklist is empty. -/
@[expose] def executeDeletionAscent (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head level : V) (state : DeletionSweepState V)
    (shape : DeletionAscentShape I.jungle head level state) : DeletionAscentResult V :=
  if deletionAscentShortcut I.jungle state = true then
    ⟨some level, state⟩
  else
    let swept := executeDeletionSweep I registered query head level (deletionAscentShape_enclosing shape) state shape.sweep
    let sweptShape := deletionAscentShape_execute_sweep I registered query head level state shape
    match next : swept.headers level with
    | none => ⟨none, swept⟩
    | some parent =>
        if swept.remaining = [] then
          ⟨some parent, swept⟩
        else
          executeDeletionAscent I registered query head parent (deletionAscentReseed I query head parent swept)
            (deletionAscentShape_parent sweptShape next)
termination_by I.jungle.pre (some level)
decreasing_by
  exact deletionAscentShape_parent_rank sweptShape next


/-- The total function refines the literal source relation without a fuel
cap or a promised completed worklist. -/
theorem executeDeletionAscent_run (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (query : V → V) (head level : V) (state : DeletionSweepState V)
    (shape : DeletionAscentShape I.jungle head level state) :
    ∃ iterations pops, DeletionAscentRun I query head level state
      (executeDeletionAscent I registered query head level state shape) iterations pops := by
  rw [executeDeletionAscent]
  split
  · rename_i stop
    exact ⟨1, 0, DeletionAscentRun.shortcut level state ((deletionAscentShortcut_iff I.jungle state).mp stop)⟩
  · rename_i notStop
    have noShortcut : ¬ DeletionSweepShortcut I.jungle state :=
      fun accepted => notStop ((deletionAscentShortcut_iff I.jungle state).mpr accepted)
    dsimp only
    obtain ⟨n, sweep, empty⟩ := executeDeletionSweep_run I registered query head level (deletionAscentShape_enclosing shape) state shape.sweep
    split
    · rename_i next
      exact ⟨1, n, DeletionAscentRun.finish_none noShortcut sweep empty next⟩
    · rename_i parent next
      split
      · rename_i pendingEmpty
        exact ⟨1, n, DeletionAscentRun.finish_empty noShortcut sweep empty next pendingEmpty⟩
      · rename_i pendingNonempty
        obtain ⟨iterations, pops, tail⟩ := executeDeletionAscent_run I registered query head parent _
          (deletionAscentShape_parent (deletionAscentShape_execute_sweep I registered query head level state shape) next)
        exact ⟨1 + iterations, n + pops,
          DeletionAscentRun.ascend noShortcut sweep empty next pendingNonempty tail⟩
termination_by I.jungle.pre (some level)
decreasing_by
  exact deletionAscentShape_parent_rank (deletionAscentShape_execute_sweep I registered query head level state shape) (by assumption)

/-- All completed actual orders preserve the residual release guard and
freshness, and have a visited body with no repeats. -/
theorem deletionAscentRun_residual {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    DeletionReleaseShape I.jungle head result.state.body (deletionReleaseStateOfSweep result.state) ∧ result.state.body.Nodup := by
  revert shape
  induction run with
  | shortcut level state stop =>
      intro shape
      exact ⟨deletionAscentShape_release shape, shape.sweep.bodyNodup⟩
  | finish_none notStop sweep empty next =>
      intro shape
      have sweptShape := deletionAscentShape_after_sweep shape sweep
      exact ⟨deletionAscentShape_release sweptShape, sweptShape.sweep.bodyNodup⟩
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro shape
      have sweptShape := deletionAscentShape_after_sweep shape sweep
      exact ⟨deletionAscentShape_release sweptShape, sweptShape.sweep.bodyNodup⟩
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      intro shape
      exact ih (deletionAscentShape_parent (deletionAscentShape_after_sweep shape sweep) next)

/-- The final destination is on the ACTUAL final enclosing-header chain;
it is computed by the program, not supplied as a correct-target contract. -/
theorem deletionAscentRun_release_chain {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    DeletionReleaseHeaderChain result.state.headers head result.destination := by
  revert shape
  induction run with
  | shortcut level state stop =>
      intro shape
      exact deletionAscentShape_release_chain shape
  | finish_none notStop sweep empty next =>
      intro shape
      exact Or.inl rfl
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro shape
      exact Or.inr ⟨_, rfl, transitive_members_reach
        (deletionAscentShape_parent_chain (deletionAscentShape_after_sweep shape sweep) next)⟩
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      intro shape
      exact ih (deletionAscentShape_parent (deletionAscentShape_after_sweep shape sweep) next)

/-- Relative to its starting level, any nonempty returned destination is
an ancestor; continued levels move strictly upward. -/
theorem deletionAscentRun_destination_enclosing {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    DeletionReleaseDestination I.jungle level result.destination := by
  revert shape
  induction run with
  | shortcut level state stop =>
      intro shape
      exact Or.inr ⟨level, rfl, ancestor_refl I.jungle level⟩
  | finish_none notStop sweep empty next =>
      intro shape
      exact Or.inl rfl
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro shape
      exact Or.inr ⟨_, rfl, ((deletionAscentShape_after_sweep shape sweep).sweep.proper _ _ next).1⟩
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      intro shape
      have sweptShape := deletionAscentShape_after_sweep shape sweep
      rcases ih (deletionAscentShape_parent sweptShape next) with absent | ⟨parent, destination, above⟩
      · exact Or.inl absent
      · exact Or.inr ⟨parent, destination, ancestor_trans above (sweptShape.sweep.proper _ _ next).1⟩

/-- The finite outer-iteration bound applies to every actual pop order,
including levels whose seed scans produce an empty list. -/
theorem deletionAscentRun_iterations_bound {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    iterations ≤ I.jungle.pre (some level) + 1 := by
  revert shape
  induction run with
  | shortcut level state stop => intro shape; omega
  | finish_none notStop sweep empty next => intro shape; omega
  | finish_empty notStop sweep empty next pendingEmpty => intro shape; omega
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      intro shape
      have sweptShape := deletionAscentShape_after_sweep shape sweep
      have rank := deletionAscentShape_parent_rank sweptShape next
      have bound := ih (deletionAscentShape_parent sweptShape next)
      omega

theorem deletionAscent_sweep_body_mono {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial final : DeletionSweepState V} {n : Nat} (run : DeletionSweepRun I query head level initial final n) (key : V) :
    key ∈ initial.body → key ∈ final.body := by
  intro present
  induction run with
  | refl => exact present
  | pop history popped queued ih => exact List.mem_cons_of_mem popped ih

/-- The body is shared across every completed level, never reset by reseeding. -/
theorem deletionAscentRun_body_mono {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (run : DeletionAscentRun I query head level initial result iterations pops) (key : V) :
    key ∈ initial.body → key ∈ result.state.body := by
  induction run with
  | shortcut level state stop => exact id
  | finish_none notStop sweep empty next => exact deletionAscent_sweep_body_mono sweep key
  | finish_empty notStop sweep empty next pendingEmpty => exact deletionAscent_sweep_body_mono sweep key
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      exact fun present => ih (deletionAscent_sweep_body_mono sweep key present)

theorem deletionAscentRun_body_length {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    result.state.body.length = initial.body.length + pops := by
  induction run with
  | shortcut level state stop => simp
  | finish_none notStop sweep empty next => exact deletionSweepRun_body_length sweep
  | finish_empty notStop sweep empty next pendingEmpty => exact deletionSweepRun_body_length sweep
  | @ascend level parent initial swept n iterations pops result notStop sweep empty next pendingNonempty tail ih =>
      have step := deletionSweepRun_body_length sweep
      change result.state.body.length = swept.body.length + pops at ih
      omega

/-- The actual residual pending set is exactly the original set minus the
shared visited body, through every reseed and stopping branch. -/
theorem deletionAscentRun_remaining_exact {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (fresh : ∀ key, key ∈ initial.remaining → key ∉ initial.body)
    (run : DeletionAscentRun I query head level initial result iterations pops) (key : V) :
    key ∈ result.state.remaining ↔ key ∈ initial.remaining ∧ key ∉ result.state.body := by
  revert fresh
  induction run with
  | shortcut level state stop =>
      intro fresh
      exact ⟨fun present => ⟨present, fresh key present⟩, And.left⟩
  | finish_none notStop sweep empty next =>
      intro fresh
      exact deletionSweepRun_remaining_exact fresh sweep key
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro fresh
      exact deletionSweepRun_remaining_exact fresh sweep key
  | @ascend level parent initial swept n iterations pops result notStop sweep empty next pendingNonempty tail ih =>
      intro fresh
      have first := deletionSweepRun_remaining_exact fresh sweep key
      have residualFresh : ∀ key, key ∈ swept.remaining → key ∉ swept.body :=
        fun key pending => ((deletionSweepRun_remaining_exact fresh sweep key).mp pending).2
      have rest := ih residualFresh
      constructor
      · intro pending
        have kept := rest.mp pending
        exact ⟨(first.mp kept.1).1, kept.2⟩
      · intro kept
        have outside : key ∉ swept.body :=
          fun present => kept.2 (deletionAscentRun_body_mono tail key present)
        exact rest.mpr ⟨first.mpr ⟨kept.1, outside⟩, kept.2⟩

/-- All original-h enclosing header reads are invariant across the entire
actual outer driver, not just a single inner sweep. -/
theorem deletionAscentRun_outer_header_frame {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops)
    (key : V) (earlier : I.jungle.pre (some key) ≤ I.jungle.pre (some head)) :
    result.state.headers key = initial.headers key := by
  revert shape
  induction run with
  | shortcut level state stop => intro shape; rfl
  | finish_none notStop sweep empty next =>
      intro shape
      exact deletionSweepRun_outer_header_frame (deletionAscentShape_enclosing shape) shape.sweep sweep key earlier
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro shape
      exact deletionSweepRun_outer_header_frame (deletionAscentShape_enclosing shape) shape.sweep sweep key earlier
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      intro shape
      exact (ih (deletionAscentShape_parent (deletionAscentShape_after_sweep shape sweep) next)).trans
        (deletionSweepRun_outer_header_frame (deletionAscentShape_enclosing shape) shape.sweep sweep key earlier)


/-- Count all actual inner pops across all levels against one shared body. -/
theorem deletionAscentRun_pops_bound (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    {query : V → V} {head level : V} {initial : DeletionSweepState V}
    {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    initial.body.length + pops ≤ I.vertices.length := by
  have unique := (deletionAscentRun_residual shape run).2
  have bound : result.state.body.length ≤ I.vertices.length :=
    unique.length_le_of_subset (fun key present => registered key)
  have length := deletionAscentRun_body_length run
  omega

/-- The actual full ascent preserves the frozen original-h query map. -/
theorem deletionAscentRun_frozen {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    FrozenQueryUpdate I.jungle initial.headers result.state.headers head := by
  revert shape
  induction run with
  | shortcut level state stop => intro shape; exact frozenQueryUpdate_refl I.jungle state.headers head
  | finish_none notStop sweep empty next =>
      intro shape
      exact deletionSweepRun_frozen (deletionAscentShape_enclosing shape) shape.sweep sweep
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro shape
      exact deletionSweepRun_frozen (deletionAscentShape_enclosing shape) shape.sweep sweep
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      intro shape
      exact frozenQueryUpdate_trans
        (deletionSweepRun_frozen (deletionAscentShape_enclosing shape) shape.sweep sweep)
        (ih (deletionAscentShape_parent (deletionAscentShape_after_sweep shape sweep) next))

/-- No actual outer stage introduces a transitive family membership. -/
theorem deletionAscentRun_members_old {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    ∀ outer key, TransitiveMembers result.state.headers outer key → TransitiveMembers initial.headers outer key := by
  revert shape
  induction run with
  | shortcut level state stop => intro shape outer key member; exact member
  | finish_none notStop sweep empty next =>
      intro shape
      exact deletionSweepRun_members_old (deletionAscentShape_enclosing shape) shape.sweep shape.chain sweep
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro shape
      exact deletionSweepRun_members_old (deletionAscentShape_enclosing shape) shape.sweep shape.chain sweep
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      intro shape outer key member
      exact deletionSweepRun_members_old (deletionAscentShape_enclosing shape) shape.sweep shape.chain sweep outer key
        (ih (deletionAscentShape_parent (deletionAscentShape_after_sweep shape sweep) next) outer key member)

/-- Full current R2 survives the actual outer driver; this is separate
from the remaining all-and-only R1 and initial demotion/count obligations. -/
theorem deletionAscentRun_dominance_nested (I : CollapseInputs V) (query : V → V) (head level : V)
    (initial : DeletionSweepState V) (result : DeletionAscentResult V) (iterations pops : Nat)
    (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops)
    (maintained : MaintainedState V) (headers : maintained.headers = initial.headers)
    (r2 : DominanceNested I maintained) :
    DominanceNested I { maintained with headers := result.state.headers } := by
  have upper := deletionAscentRun_members_old shape run
  have residual := (deletionAscentRun_residual shape run).1
  refine ⟨?_, ?_, ?_⟩
  · intro h v member
    apply r2.dominance h v
    rw [headers]
    exact upper h v member
  · intro v p link
    exact (residual.proper v p link).1
  · intro h v member
    apply r2.intervals h v
    rw [headers]
    exact upper h v member

/-- A passed literal shortcut stops immediately, before any inner pop or
parent read, for every source run. -/
theorem deletionAscentRun_shortcut_result {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (stop : DeletionSweepShortcut I.jungle initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    result = ⟨some level, initial⟩ ∧ iterations = 1 ∧ pops = 0 := by
  cases run with
  | shortcut level state accepted => exact ⟨rfl, rfl, rfl⟩
  | finish_none notStop sweep empty next => exact False.elim (notStop stop)
  | finish_empty notStop sweep empty next pendingEmpty => exact False.elim (notStop stop)
  | ascend notStop sweep empty next pendingNonempty tail => exact False.elim (notStop stop)

/-- If the initial shortcut fails, a nonempty returned destination has
strictly smaller preorder than the starting level. -/
theorem deletionAscentRun_destination_strict {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentShape I.jungle head level initial)
    (notStop : ¬ DeletionSweepShortcut I.jungle initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    result.destination = none ∨ ∃ parent, result.destination = some parent ∧
      I.jungle.pre (some parent) < I.jungle.pre (some level) := by
  cases run with
  | shortcut level state accepted => exact False.elim (notStop accepted)
  | finish_none failed sweep empty next => exact Or.inl rfl
  | finish_empty failed sweep empty next pendingEmpty =>
      exact Or.inr ⟨_, rfl, deletionAscentShape_parent_rank (deletionAscentShape_after_sweep shape sweep) next⟩
  | ascend failed sweep empty next pendingNonempty tail =>
      have sweptShape := deletionAscentShape_after_sweep shape sweep
      have rank := deletionAscentShape_parent_rank sweptShape next
      rcases deletionAscentRun_destination_enclosing (deletionAscentShape_parent sweptShape next) tail with
        absent | ⟨parent, present, above⟩
      · exact Or.inl absent
      · exact Or.inr ⟨parent, present, Nat.lt_of_le_of_lt ((ancestor_iff_interval I.jungle _ _).mp above).1 rank⟩

/-- Release to the original head occurs exactly on the FIRST literal
shortcut, not after a completed sweep or later ascent. -/
theorem deletionAscentRun_same_head_iff {I : CollapseInputs V} {query : V → V} {head : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentShape I.jungle head head initial)
    (run : DeletionAscentRun I query head head initial result iterations pops) :
    result.destination = some head ↔ DeletionSweepShortcut I.jungle initial := by
  constructor
  · intro same
    by_cases stop : DeletionSweepShortcut I.jungle initial
    · exact stop
    · rcases deletionAscentRun_destination_strict shape stop run with absent | ⟨parent, present, rank⟩
      · have impossible : (none : Option V) = some head := absent.symm.trans same
        contradiction
      · have equal : parent = head := Option.some.inj (present.symm.trans same)
        subst parent
        exact False.elim (Nat.lt_irrefl _ rank)
  · intro stop
    exact congrArg DeletionAscentResult.destination (deletionAscentRun_shortcut_result stop run).1

/-- The same-head exit leaves the complete outer-loop state unchanged.
Actual same-head release prefixes also preserve headers, but their finite
completion and operation charges still require separate proofs. -/
theorem deletionAscentRun_same_head_state {I : CollapseInputs V} {query : V → V} {head : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentShape I.jungle head head initial)
    (run : DeletionAscentRun I query head head initial result iterations pops)
    (same : result.destination = some head) : result.state = initial :=
  congrArg DeletionAscentResult.state
    (deletionAscentRun_shortcut_result ((deletionAscentRun_same_head_iff shape run).mp same) run).1


/-- A proof trace of actual visited levels has no repeats. It adds no
source state field and also bounds iterations when preorder labels are
not dense or bounded by the registry size. -/
theorem deletionAscentRun_levels {I : CollapseInputs V} {query : V → V} {head level : V}
    {initial : DeletionSweepState V} {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) :
    ∃ levels : List V, levels.length = iterations ∧ levels.Nodup ∧
      ∀ key, key ∈ levels → I.jungle.pre (some key) ≤ I.jungle.pre (some level) := by
  revert shape
  induction run with
  | shortcut level state stop =>
      intro shape
      refine ⟨[level], rfl, by simp, ?_⟩
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact Nat.le_refl _
  | @finish_none level initial swept n notStop sweep empty next =>
      intro shape
      refine ⟨[level], rfl, by simp, ?_⟩
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact Nat.le_refl _
  | @finish_empty level parent initial swept n notStop sweep empty next pendingEmpty =>
      intro shape
      refine ⟨[level], rfl, by simp, ?_⟩
      intro key present
      have same := List.mem_singleton.mp present
      subst key
      exact Nat.le_refl _
  | @ascend level parent initial swept n iterations pops result notStop sweep empty next pendingNonempty tail ih =>
      intro shape
      have sweptShape := deletionAscentShape_after_sweep shape sweep
      have rank := deletionAscentShape_parent_rank sweptShape next
      obtain ⟨levels, length, unique, ranks⟩ := ih (deletionAscentShape_parent sweptShape next)
      have absent : level ∉ levels := by
        intro present
        have before := ranks level present
        omega
      refine ⟨level :: levels, by simp only [List.length_cons]; omega, List.nodup_cons.mpr ⟨absent, unique⟩, ?_⟩
      intro key present
      rcases List.mem_cons.mp present with same | earlier
      · subst key
        exact Nat.le_refl _
      · exact Nat.le_trans (ranks key earlier) (Nat.le_of_lt rank)

theorem deletionAscentRun_iterations_registry_bound (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    {query : V → V} {head level : V} {initial : DeletionSweepState V}
    {result : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial result iterations pops) : iterations ≤ I.vertices.length := by
  obtain ⟨levels, length, unique, ranks⟩ := deletionAscentRun_levels shape run
  have bound : levels.length ≤ I.vertices.length := unique.length_le_of_subset (fun key present => registered key)
  omega

end LNF.Reducible
