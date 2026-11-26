module
public import Completion

@[expose] public section

/-! Completion on an explicit ordered cell list. The executable loop does
not accept a history tree and does not reconstruct its fringe at each pivot.
The refinement below is exact, including tie order, stopping and fuel.
The list refinement and reachability test still scan; no runtime bound is
asserted for this intermediate functional program. -/
namespace DynamicLexBFS.CellCompletion
open History
variable {α : Type} [DecidableEq α]

def choose (cells : List (List α)) : Option α := cells.head?.bind List.head?

def step (E : α → α → Bool) (v : α) (cells : List (List α)) :=
  Partition.refine (E v) (Partition.trim (fun w => w != v) cells)

def finish (E : α → α → Bool) (r : α) : Nat → List α → List (List α) → List α
  | 0, _, _ => []
  | fuel+1, seen, cells => match choose cells with
    | none => []
    | some v => if Completion.reachTest E r seen v then
        v :: finish E r fuel (seen ++ [v]) (step E v cells) else []

theorem step_fringe (E : α → α → Bool) (v : α) (t : Nat) (h : Tree α)
    (hn : (vertices h).Nodup) :
    step E v (fringe h) = fringe (History.step E v t h) :=
  (Partition.step_fringe E v t h hn).symm

theorem finish_eq (E : α → α → Bool) (r : α) (fuel : Nat) (seen : List α)
    (t : Nat) (h : Tree α) (hn : (vertices h).Nodup) :
    finish E r fuel seen (fringe h) = Completion.finish E r fuel seen t h := by
  induction fuel generalizing seen t h with
  | zero => rfl
  | succ fuel ih =>
    have hc : choose (fringe h) = Completion.choose h := rfl
    simp only [finish, Completion.finish, hc]
    cases hv : Completion.choose h with
    | none => rfl
    | some v =>
      by_cases hr : Completion.reachTest E r seen v = true
      · simp only [ite_eq_left hr]
        rw [step_fringe E v t h hn]
        rw [ih (seen ++ [v]) (t+1) (History.step E v t h)
          ((step_vertices E v t h).symm.nodup hn)]
      · simp only [ite_eq_right hr]

theorem finish_correct (E : α → α → Bool) (r : α) (V seen : List α) (t fuel : Nat)
    (h : Tree α) (cells : List (List α))
    (hcells : cells = fringe h) (hc : Completion.Closed E V)
    (hr : Completion.Ready E r V seen h)
    (hfuel : (Completion.remaining V seen).length ≤ fuel) :
    let out := finish E r fuel seen cells
    Execution.Valid E r seen t out h ∧
    Completion.Ready E r V (seen ++ out) (run E t out h) ∧
    Completion.Terminal E r (seen ++ out) (run E t out h) ∧
    ∀ w, Completion.Reachable E r w ↔ w ∈ seen ++ out := by
  rw [hcells, finish_eq E r fuel seen t h hr.members]
  exact Completion.finish_correct E r V seen t fuel h hc hr hfuel

end DynamicLexBFS.CellCompletion
