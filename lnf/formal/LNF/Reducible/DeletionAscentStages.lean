module

public import LNF.Reducible.DeletionEnclosingCapture

public section

/-! Operational source-stage invariants for the literal enclosing ascent.
Every reseed starts with earlier body parents strictly below its new level,
and only original-h children can change headers. These facts discharge the
freshness/frame premises of enclosing collection without a desired body. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

inductive DeletionAscentStage (I : CollapseInputs V) (query : V → V) (head : V) (base : DeletionSweepState V) :
    V → DeletionSweepState V → Prop where
  | initial : DeletionAscentStage I query head base head base
  | parent {level parent : V} {initial swept : DeletionSweepState V} {n : Nat}
      (prior : DeletionAscentStage I query head base level initial)
      (notStop : ¬ DeletionSweepShortcut I.jungle initial)
      (sweep : DeletionSweepRun I query head level initial swept n) (empty : swept.queue = [])
      (next : swept.headers level = some parent) (pending : swept.remaining ≠ []) :
      DeletionAscentStage I query head base parent (deletionAscentReseed I query head parent swept)

theorem deletionAscentStage_invariants {I : CollapseInputs V} {query : V → V} {head level : V}
    {base state : DeletionSweepState V}
    (initialShape : DeletionAscentShape I.jungle head head base) (emptyBody : base.body = [])
    (initialSeeds : base.queue = deletionSweepSeeds I query head head base.headers base.body)
    (stage : DeletionAscentStage I query head base level state) :
    DeletionAscentShape I.jungle head level state ∧ DeletionBodyParentChain I.jungle head level state ∧
      (∀ vertex, vertex ∈ state.body → ∀ parent, state.headers vertex = some parent →
        I.jungle.pre (some level) < I.jungle.pre (some parent)) ∧
      (∀ vertex, base.headers vertex ≠ some head → state.headers vertex = base.headers vertex) ∧
      (∀ vertex, I.jungle.pre (some vertex) ≤ I.jungle.pre (some head) → state.headers vertex = base.headers vertex) ∧
      state.queue = deletionSweepSeeds I query head level state.headers state.body := by
  induction stage with
  | initial =>
      refine ⟨initialShape, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl, initialSeeds⟩
      · intro vertex visited
        exact False.elim (List.not_mem_nil (emptyBody ▸ visited))
      · intro vertex visited
        exact False.elim (List.not_mem_nil (emptyBody ▸ visited))
  | @parent level parent initial swept n prior notStop sweep empty next pending ih =>
      obtain ⟨shape, chain, earlierBody, nonheadFrame, rankFrame, seeds⟩ := ih
      have enclosing := deletionAscentShape_enclosing shape
      have sweptShape := deletionAscentShape_after_sweep shape sweep
      have nextShape := deletionAscentShape_parent (query := query) sweptShape next
      have sweptChain := deletionSweepRun_body_parent_chain shape sweep chain
      refine ⟨nextShape, deletionBodyParentChain_reseed sweptChain next, ?_, ?_, ?_, rfl⟩
      · intro vertex visited owner headed
        obtain ⟨parentOfVertex, link, _, path⟩ := sweptChain vertex visited
        have same : parentOfVertex = owner := Option.some.inj (link.symm.trans headed)
        subst owner
        have below := header_reach_pre I.jungle swept.headers
          (fun p v link => deletionSweepShape_strict sweptShape.sweep v p link) path
        have rank := deletionAscentShape_parent_rank sweptShape next
        omega
      · intro vertex originalNotHead
        have untouched := nonheadFrame vertex originalNotHead
        have notHead : initial.headers vertex ≠ some head := fun headed => originalNotHead (untouched.symm.trans headed)
        exact (deletionSweepRun_nonhead_header_frame enclosing shape.sweep sweep vertex notHead).trans untouched
      · intro vertex below
        exact (deletionSweepRun_outer_header_frame enclosing shape.sweep sweep vertex below).trans (rankFrame vertex below)

theorem deletionAscentStage_original_level_fresh {I : CollapseInputs V} {query : V → V} {head level : V}
    {base state : DeletionSweepState V}
    (initialShape : DeletionAscentShape I.jungle head head base) (emptyBody : base.body = [])
    (initialSeeds : base.queue = deletionSweepSeeds I query head head base.headers base.body)
    (stage : DeletionAscentStage I query head base level state) (different : level ≠ head)
    {key : V} (headed : base.headers key = some level) : key ∉ state.body := by
  obtain ⟨_, _, earlierBody, nonheadFrame, _⟩ := deletionAscentStage_invariants initialShape emptyBody initialSeeds stage
  have notHead : base.headers key ≠ some head := fun link => different (Option.some.inj (headed.symm.trans link))
  have retained : state.headers key = some level := (nonheadFrame key notHead).trans headed
  intro visited
  exact Nat.lt_irrefl _ (earlierBody key visited level retained)

/-- Bind semantic enclosing collection to an actual source-reachable stage:
seed scans, ordered body and non-h frames are proved from the empty base. -/
theorem deletionAscentStage_sweep_captures_natural (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ v, v ∈ I.vertices) (head level key : V) (base state : DeletionSweepState V)
    (strict : StrictHeaders I.jungle base.headers)
    (proper : ∀ v p, base.headers v = some p → I.jungle.Anc p v)
    (entries : FamilyEntries I base.headers) (backs : SaturatedBackMembers I base.headers)
    (initialShape : DeletionAscentShape I.jungle head head base) (emptyBody : base.body = [])
    (initialSeeds : base.queue = deletionSweepSeeds I (fun v => findLoopHead I.jungle base.headers strict v head)
      head head base.headers base.body)
    (stage : DeletionAscentStage I (fun v => findLoopHead I.jungle base.headers strict v head) head base level state)
    (different : level ≠ head) (headed : base.headers key = some level)
    (placement : (I.jungle.Anc head key ∧ head ≠ key) ∨ I.jungle.post (some key) < I.jungle.pre (some head))
    {final : DeletionSweepState V} {n : Nat}
    (run : DeletionSweepRun I (fun v => findLoopHead I.jungle base.headers strict v head) head level state final n)
    (empty : final.queue = []) (natural : NaturalMembers I level key) : key ∈ final.body := by
  obtain ⟨shape, _, earlierBody, nonheadFrame, _, seeds⟩ :=
    deletionAscentStage_invariants initialShape emptyBody initialSeeds stage
  have initialized : state = initializeDeletionSweep I (fun v => findLoopHead I.jungle base.headers strict v head)
      head level state.headers state.body state.remaining := by
    cases state with
    | mk headers queue body remaining =>
        change queue = deletionSweepSeeds I (fun v => findLoopHead I.jungle base.headers strict v head) head level headers body at seeds
        cases seeds
        rfl
  have actualRun : DeletionSweepRun I (fun v => findLoopHead I.jungle base.headers strict v head) head level
      (initializeDeletionSweep I (fun v => findLoopHead I.jungle base.headers strict v head)
        head level state.headers state.body state.remaining) final n := by simpa only [← initialized] using run
  exact deletionEnclosingSweepRun_captures_natural I valid registered base.headers strict proper entries backs head level key
    (deletionAscentShape_enclosing shape) different headed placement state.headers state.body state.remaining nonheadFrame earlierBody actualRun empty natural

end LNF.Reducible
