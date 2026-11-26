module
public import LevelEndpointSpec

@[expose] public section

/-! The actual static boundary convention: start with the root boundary
at one and emit a closed non-root level when the next level starts. The
last open level is not emitted. This is distinct from all-level endpoints. -/
namespace DynamicLexBFS.BoundaryTrace
variable {α : Type} [DecidableEq α]

def changeLevel (r : α) (levels : α → Nat) (prev v : α) : Bool :=
  decide (v ≠ r ∧ prev ≠ r ∧ levels v ≠ levels prev)

def last (fallback : α) : List α → α
  | [] => fallback
  | v :: vs => last v vs

def events (r : α) (levels : α → Nat) : α → Nat → List α → List Nat
  | _, _, [] => []
  | prev, t, v :: vs =>
    (if changeLevel r levels prev v then [t-1] else []) ++ events r levels v (t+1) vs

def build (r : α) (levels : α → Nat) : List α → List Nat
  | [] => [1]
  | first :: rest => 1 :: events r levels first 2 rest

omit [DecidableEq α] in
theorem last_append (fallback : α) (xs ys : List α) : last fallback (xs ++ ys) = last (last fallback xs) ys := by
  induction xs generalizing fallback with
  | nil => rfl
  | cons v vs ih => exact ih v

omit [DecidableEq α] in
theorem last_singleton (fallback : α) (xs : List α) (v : α) : last fallback (xs ++ [v]) = v := by
  rw [last_append]
  rfl

theorem events_append (r : α) (levels : α → Nat) (prev : α) (t : Nat) (xs ys : List α) :
    events r levels prev t (xs ++ ys) =
      events r levels prev t xs ++ events r levels (last prev xs) (t+xs.length) ys := by
  induction xs generalizing prev t with
  | nil => simp only [List.nil_append,events,last,List.length_nil,Nat.add_zero]
  | cons v vs ih =>
    simp only [List.cons_append,events,ih,last,List.length_cons,List.append_assoc]
    rw [show t+1+vs.length = t+(vs.length+1) by omega]

theorem events_length (r : α) (levels : α → Nat) (prev : α) (t : Nat) (xs : List α) :
    (events r levels prev t xs).length ≤ xs.length := by
  induction xs generalizing prev t with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    have hh := ih v (t+1)
    simp only [events,List.length_append,List.length_cons]
    split <;> simp only [List.length_singleton,List.length_nil] <;> omega

theorem events_lower (r : α) (levels : α → Nat) (prev : α) (t : Nat) (xs : List α) :
    ∀ k ∈ events r levels prev t xs, t-1 ≤ k := by
  induction xs generalizing prev t with
  | nil => simp only [events,List.not_mem_nil,false_implies,implies_true]
  | cons v vs ih =>
    intro k hk
    rcases List.mem_append.mp hk with hfirst | hrest
    · split at hfirst
      · have hh := List.mem_singleton.mp hfirst
        omega
      · cases hfirst
    · have hh := ih v (t+1) k hrest
      omega

theorem events_upper (r : α) (levels : α → Nat) (prev : α) (t : Nat) (xs : List α) (ht : 0 < t) :
    ∀ k ∈ events r levels prev t xs, k < t+xs.length-1 := by
  induction xs generalizing prev t with
  | nil => simp only [events,List.not_mem_nil,false_implies,implies_true]
  | cons v vs ih =>
    intro k hk
    rcases List.mem_append.mp hk with hfirst | hrest
    · split at hfirst
      · have hh := List.mem_singleton.mp hfirst
        simp only [List.length_cons]
        omega
      · cases hfirst
    · have hh := ih v (t+1) (by omega) k hrest
      simp only [List.length_cons]
      omega

theorem events_strict (r : α) (levels : α → Nat) (prev : α) (t : Nat) (xs : List α) (ht : 0 < t) :
    (events r levels prev t xs).Pairwise (fun a b => a < b) := by
  induction xs generalizing prev t with
  | nil => exact .nil
  | cons v vs ih =>
    have hh := ih v (t+1) (by omega)
    simp only [events]
    split
    · simp only [List.singleton_append,List.pairwise_cons]
      refine ⟨?_,hh⟩
      intro k hk
      have hb := events_lower r levels v (t+1) vs k hk
      omega
    · exact hh

theorem events_congr (r : α) (levels levels' : α → Nat) (prev : α) (t : Nat) (xs : List α)
    (he : ∀ v ∈ prev :: xs, levels v = levels' v) :
    events r levels prev t xs = events r levels' prev t xs := by
  induction xs generalizing prev t with
  | nil => rfl
  | cons v vs ih =>
    have hp := he prev (by simp)
    have hv := he v (by simp)
    have ht : ∀ w ∈ v :: vs, levels w = levels' w := fun w hw => he w (by simp [hw])
    simp only [events,changeLevel,hp,hv,ih v (t+1) ht]
    rfl

theorem build_append (r : α) (levels : α → Nat) (pre tail : List α) (hp : pre ≠ []) :
    build r levels (pre ++ tail) = build r levels pre ++
      events r levels (last r pre) (pre.length+1) tail := by
  cases pre with
  | nil => exact False.elim (hp rfl)
  | cons v vs =>
    simp only [List.cons_append,build,events_append,last,List.length_cons]
    rw [show 2+vs.length = vs.length+1+1 by omega]

theorem build_congr (r : α) (levels levels' : α → Nat) (xs : List α)
    (he : ∀ v ∈ xs, levels v = levels' v) : build r levels xs = build r levels' xs := by
  cases xs with
  | nil => rfl
  | cons v vs => exact congrArg (List.cons 1) (events_congr r levels levels' v 2 vs he)

theorem build_nonempty (r : α) (levels : α → Nat) (xs : List α) : build r levels xs ≠ [] := by
  cases xs <;> simp [build]

theorem build_upper (r : α) (levels : α → Nat) (xs : List α) (hn : 1 < xs.length) :
    ∀ k ∈ build r levels xs, k < xs.length := by
  cases xs with
  | nil => simp only [List.length_nil] at hn; omega
  | cons v vs =>
    intro k hk
    rcases List.mem_cons.mp hk with hroot | hevent
    · simpa only [hroot] using hn
    · have hh := events_upper r levels v 2 vs (by omega) k hevent
      simp only [List.length_cons]
      omega

theorem root_events_lower (r : α) (levels : α → Nat) (xs : List α) :
    ∀ k ∈ events r levels r 2 xs, 2 ≤ k := by
  cases xs with
  | nil => simp only [events,List.not_mem_nil,false_implies,implies_true]
  | cons v vs =>
    simpa [events,changeLevel] using events_lower r levels v 3 vs

theorem build_strict (r : α) (levels : α → Nat) (xs : List α) (hr : xs.head? = some r) :
    (build r levels xs).Pairwise (fun a b => a < b) := by
  cases xs with
  | nil => cases hr
  | cons v vs =>
    have hv : v = r := Option.some.inj hr
    subst v
    refine List.pairwise_cons.mpr ⟨?_,events_strict r levels r 2 vs (by omega)⟩
    intro k hk
    have hh := root_events_lower r levels vs k hk
    omega

end DynamicLexBFS.BoundaryTrace
