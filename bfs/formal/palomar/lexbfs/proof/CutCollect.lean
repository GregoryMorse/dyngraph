module
public import NamedSeedContents

@[expose] public section

/-! Execute the cut collapses and retain the actual newly assigned slot
with each held member list. Those explicit rows can subsequently be edited
and seeded without assuming that their live slot numbers are consecutive. -/
namespace DynamicLexBFS.CutCollect
variable {α : Type} [DecidableEq α]

structure Output (α : Type) where
  state : CollapseView.State α
  rows : List (Nat × List α)
  charge : Nat

def execute : List (Nat × List α) → CollapseView.State α → Output α
  | [], state => ⟨state,[],0⟩
  | (target,C) :: rest, state =>
    let first := CollapseView.collapse state target
    let out := execute rest first.1
    ⟨out.state,(state.nextSlot,C) :: out.rows,first.2+out.charge+6⟩

theorem state_eq (groups : List (Nat × List α)) (state : CollapseView.State α) :
    (execute groups state).state = (CutLoop.execute groups state).1 := by
  induction groups generalizing state with
  | nil => rfl
  | cons _ _ ih => simp only [execute,CutLoop.execute,ih]

theorem rows_eq (groups : List (Nat × List α)) (state : CollapseView.State α) :
    (execute groups state).rows = CutContext.assign (groups.map Prod.snd) state.nextSlot := by
  induction groups generalizing state with
  | nil => rfl
  | cons row rest ih =>
    simp only [execute,ih,List.map_cons,CutContext.assign,CollapseView.collapse]

theorem rows_values (groups : List (Nat × List α)) (state : CollapseView.State α) :
    (execute groups state).rows.map Prod.snd = groups.map Prod.snd := by
  rw [rows_eq,CutContext.assign_values]

theorem rows_length (groups : List (Nat × List α)) (state : CollapseView.State α) :
    (execute groups state).rows.length = groups.length := by
  have h := congrArg List.length (rows_values groups state)
  simpa only [List.length_map] using h

theorem rows_positive (groups : List (Nat × List α)) (state : CollapseView.State α)
    (hp : 0 < state.nextSlot) : ∀ c ∈ (execute groups state).rows.map Prod.fst, 0 < c := by
  induction groups generalizing state with
  | nil => simp [execute]
  | cons row rest ih =>
    intro c hc
    simp only [execute,List.map_cons] at hc
    rcases List.mem_cons.mp hc with he | hc
    · simpa only [he] using hp
    · exact ih (CollapseView.collapse state row.1).1 (by change 0 < state.nextSlot+1; omega) c hc

theorem charge_eq (groups : List (Nat × List α)) (state : CollapseView.State α) :
    (execute groups state).charge = (CutLoop.execute groups state).2 + 5 * groups.length := by
  induction groups generalizing state with
  | nil => rfl
  | cons _ _ ih =>
    simp only [execute,CutLoop.execute,ih,List.length_cons]
    omega

end DynamicLexBFS.CutCollect
