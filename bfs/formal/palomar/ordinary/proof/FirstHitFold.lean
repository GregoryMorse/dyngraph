module
public import FirstHitGraph

@[expose] public section

/-! Adjacency-list first-parent assignment. Repeated neighbors are allowed;
the first exposed parent is preserved by every subsequent assignment. -/
namespace DynamicLexBFS.FirstHitFold
open FirstHitView
variable {α : Type} [DecidableEq α]

def run (r p : α) : List α → (α → Option α) → (α → Option α)
  | [], parents => parents
  | w :: ws, parents => run r p ws (fill r p w parents)

theorem value (r p : α) (neighbors : List α) (parents : α → Option α)
    (hr : parents r = none) (v : α) :
    run r p neighbors parents v =
      if v = r then none else match parents v with
        | some q => some q
        | none => if v ∈ neighbors then some p else none := by
  induction neighbors generalizing parents with
  | nil =>
    by_cases hv : v = r
    · simp [run,hv,hr]
    · cases hp : parents v <;> simp [run,hv,hp]
  | cons w ws ih =>
    rw [run,ih (fill r p w parents) (fill_root r p w parents hr)]
    by_cases hv : v = r
    · simp only [ite_eq_left hv]
    · by_cases he : v = w
      · subst v
        cases hp : parents w <;> simp [fill,hv,hp]
      · cases hp : parents v <;> simp [fill,hv,he,hp]

theorem adjacency (E : α → α → Bool) (r p : α) (neighbors : List α)
    (parents : α → Option α) (hr : parents r = none)
    (he : ∀ v, v ∈ neighbors ↔ E p v = true) :
    run r p neighbors parents = ParentState.hit E r p parents := by
  funext v
  rw [value r p neighbors parents hr v]
  by_cases hv : v = r
  · simp only [ParentState.hit,ite_eq_left hv]
  · simp only [ParentState.hit,ite_eq_right hv]
    cases parents v with
    | some q => rfl
    | none => simp only [he v]

theorem first (E : α → α → Bool) (r p : α) (pre neighbors : List α)
    (he : ∀ v, v ∈ neighbors ↔ E p v = true) :
    run r p neighbors (ParentState.first E r pre) = ParentState.first E r (pre ++ [p]) := by
  rw [adjacency E r p neighbors _ (by simp [ParentState.first]) he,ParentState.hit_correct]

end DynamicLexBFS.FirstHitFold
