module

public import LNF.Reducible.DeletionGlobalSoundness

public section

/-! The shared body retains its actual header assignments through later
ascent and release. A failed first shortcut yields a completed first sweep;
ALL of that sweep's captured entries remain headed at original h. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem deletionAscentRun_initial_body_header_frame {I : CollapseInputs V} {query : V → V}
    {head level : V} {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentShape I.jungle head level initial)
    (run : DeletionAscentRun I query head level initial ascent iterations pops)
    (vertex : V) (visited : vertex ∈ initial.body) :
    ascent.state.headers vertex = initial.headers vertex := by
  revert shape visited
  induction run with
  | shortcut level state stop => intro shape visited; rfl
  | finish_none notStop sweep empty next =>
      intro shape visited
      exact deletionSweepRun_initial_header_frame (deletionAscentShape_enclosing shape) shape.sweep sweep vertex visited
  | finish_empty notStop sweep empty next pendingEmpty =>
      intro shape visited
      exact deletionSweepRun_initial_header_frame (deletionAscentShape_enclosing shape) shape.sweep sweep vertex visited
  | ascend notStop sweep empty next pendingNonempty tail ih =>
      intro shape visited
      have nextShape := deletionAscentShape_parent (query := query) (deletionAscentShape_after_sweep shape sweep) next
      have included := deletionAscent_sweep_body_mono sweep vertex visited
      exact (ih nextShape included).trans
        (deletionSweepRun_initial_header_frame (deletionAscentShape_enclosing shape) shape.sweep sweep vertex visited)

theorem deletionAscentReleaseRun_initial_body_header_frame {I : CollapseInputs V} {query : V → V}
    {head : V} {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    {final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionAscentShape I.jungle head head initial)
    (run : DeletionAscentRun I query head head initial ascent iterations pops)
    (release : DeletionReleaseRun I query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace)
    (vertex : V) (visited : vertex ∈ initial.body) :
    final.headers vertex = initial.headers vertex := by
  have residual := (deletionAscentRun_residual shape run).1
  have enclosing := deletionReleaseHeaderChain_destination I.jungle head _ _ residual _ (deletionAscentRun_release_chain shape run)
  exact (deletionReleaseRun_body_header_frame residual enclosing release vertex (deletionAscentRun_body_mono run vertex visited)).trans
    (deletionAscentRun_initial_body_header_frame shape run vertex visited)

theorem deletionAscentReleaseRun_members_old {I : CollapseInputs V} {query : V → V}
    {head : V} {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    {final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionAscentShape I.jungle head head initial)
    (run : DeletionAscentRun I query head head initial ascent iterations pops)
    (release : DeletionReleaseRun I query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace) :
    ∀ outer vertex, TransitiveMembers final.headers outer vertex → TransitiveMembers initial.headers outer vertex := by
  have residual := (deletionAscentRun_residual shape run).1
  have chain := deletionAscentRun_release_chain shape run
  have enclosing := deletionReleaseHeaderChain_destination I.jungle head _ _ residual _ chain
  intro outer vertex member
  exact deletionAscentRun_members_old shape run outer vertex (deletionReleaseRun_members_old residual enclosing release chain outer vertex member)

/-- Extract the ACTUAL completed first sweep from a failed-first-shortcut
run and preserve every assignment in its body through the remaining ascent. -/
theorem deletionAscentRun_first_sweep_preserved {I : CollapseInputs V} {query : V → V}
    {head : V} {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    (shape : DeletionAscentShape I.jungle head head initial)
    (notStop : ¬ DeletionSweepShortcut I.jungle initial)
    (run : DeletionAscentRun I query head head initial ascent iterations pops) :
    ∃ first n, DeletionSweepRun I query head head initial first n ∧ first.queue = [] ∧
      (∀ vertex, vertex ∈ first.body → vertex ∈ ascent.state.body) ∧
      (∀ vertex, vertex ∈ first.body → ascent.state.headers vertex = first.headers vertex) := by
  cases run with
  | shortcut level state stop => exact False.elim (notStop stop)
  | finish_none notStop sweep empty next => exact ⟨_, _, sweep, empty, fun _ present => present, fun _ _ => rfl⟩
  | finish_empty notStop sweep empty next pendingEmpty => exact ⟨_, _, sweep, empty, fun _ present => present, fun _ _ => rfl⟩
  | ascend notStop sweep empty next pendingNonempty tail =>
      have nextShape := deletionAscentShape_parent (query := query) (deletionAscentShape_after_sweep shape sweep) next
      exact ⟨_, _, sweep, empty, fun vertex present => deletionAscentRun_body_mono tail vertex present,
        fun vertex present => deletionAscentRun_initial_body_header_frame nextShape tail vertex present⟩

/-- ALL actual first-sweep captures keep their h assignment after the whole
normal ascent/release, including non-root runs and later shortcut stops. -/
theorem deletionAscentReleaseRun_first_sweep_retained_headers {I : CollapseInputs V} {query : V → V}
    {head : V} {initial : DeletionSweepState V} {ascent : DeletionAscentResult V} {iterations pops : Nat}
    {final : DeletionReleaseState V} {trace : List V}
    (shape : DeletionAscentShape I.jungle head head initial) (emptyBody : initial.body = [])
    (notStop : ¬ DeletionSweepShortcut I.jungle initial)
    (run : DeletionAscentRun I query head head initial ascent iterations pops)
    (release : DeletionReleaseRun I query head ascent.destination ascent.state.body (deletionReleaseStateOfSweep ascent.state) final trace) :
    ∃ first n, DeletionSweepRun I query head head initial first n ∧ first.queue = [] ∧
      ∀ vertex, vertex ∈ first.body → final.headers vertex = some head := by
  obtain ⟨first, n, firstRun, empty, included, stable⟩ := deletionAscentRun_first_sweep_preserved shape notStop run
  have residual := (deletionAscentRun_residual shape run).1
  have enclosing := deletionReleaseHeaderChain_destination I.jungle head _ _ residual _ (deletionAscentRun_release_chain shape run)
  refine ⟨first, n, firstRun, empty, ?_⟩
  intro vertex visited
  have fresh : vertex ∉ initial.body := by rw [emptyBody]; simp
  exact (deletionReleaseRun_body_header_frame residual enclosing release vertex (included vertex visited)).trans
    ((stable vertex visited).trans (deletionSweepRun_new_body_headed firstRun vertex visited fresh))

end LNF.Reducible
