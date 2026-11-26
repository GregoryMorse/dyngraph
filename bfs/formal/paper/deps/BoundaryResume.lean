module
public import BoundaryAdvance

@[expose] public section

/-! Boundary stitching along the computed suffix. The retained trace is
never scanned; one local array step is executed for each resumed vertex. -/
namespace DynamicLexBFS.BoundaryResume
open BoundaryTrace BoundaryArray
variable {α : Type} [DecidableEq α]

def run (r : α) (levels : α → Nat) : State → α → Nat → List α → State × Nat
  | state, _, _, [] => (state,0)
  | state, prev, t, v :: vs =>
    let changed := BoundaryAdvance.step r levels state prev t v
    let rest := run r levels changed.1 v (t+1) vs
    (rest.1,changed.2+rest.2+1)

theorem run_correct_cost (r : α) (levels : α → Nat) (pre suffix : List α) (state : State)
    (hr : pre.head? = some r) (hm : Model state (build r levels pre)) :
    Model (run r levels state (last r pre) (pre.length+1) suffix).1 (build r levels (pre ++ suffix)) ∧
      (run r levels state (last r pre) (pre.length+1) suffix).2 ≤ 13*suffix.length := by
  induction suffix generalizing pre state with
  | nil => simpa only [run,List.append_nil,List.length_nil,Nat.mul_zero,Nat.le_refl,and_true] using hm
  | cons v vs ih =>
    have hs := BoundaryAdvance.step_correct_cost r levels pre v state hr hm
    have ht := ih (pre ++ [v]) (BoundaryAdvance.step r levels state (last r pre) (pre.length+1) v).1
      (BoundaryPrefix.head_append r pre [v] hr) hs.1
    have htModel := ht.1
    have htCost := ht.2
    simp only [last_singleton,List.length_append,List.length_singleton] at htModel htCost
    constructor
    · simpa only [run,List.append_assoc,List.singleton_append] using htModel
    · have hstep := hs.2
      simp only [run,List.length_cons]
      omega

def create (r : α) (levels : α → Nat) (order : List α) : State × Nat :=
  let seeded := push empty 1
  match order with
  | [] => (seeded.1,seeded.2+4)
  | first :: rest =>
    let finished := run r levels seeded.1 first 2 rest
    (finished.1,seeded.2+finished.2+4)

theorem create_correct_cost (r : α) (levels : α → Nat) (order : List α) (hr : order.head? = some r) :
    Model (create r levels order).1 (build r levels order) ∧
      (create r levels order).2 ≤ 13*order.length+8 := by
  cases order with
  | nil => cases hr
  | cons first rest =>
    have hf : first = r := Option.some.inj hr
    subst first
    have hs := push_correct_cost empty [] 1 empty_model
    have ht := run_correct_cost r levels [r] rest (push empty 1).1 rfl hs.1
    constructor
    · simpa only [create,last,List.length_singleton,List.singleton_append] using ht.1
    · have hcost := ht.2
      change (run r levels (push empty 1).1 r 2 rest).2 ≤ 13*rest.length at hcost
      simp only [create,hs.2,List.length_cons]
      omega

end DynamicLexBFS.BoundaryResume
