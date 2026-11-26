module

public import LNF.Worklist

public section

/-! Exact deterministic worklist equality from reads on the actually reached
body. No edge equality outside the reachable closure is required. -/

set_option autoImplicit false

namespace LNF

universe u
variable {V : Type u} [DecidableEq V]

theorem worklist_congr_reached (old next : V → V → Bool) (remaining : List V)
    (pending more : V → Bool) (sameSeeds : ∀ v, v ∈ remaining → pending v = more v)
    (sameEdges : ∀ v, v ∈ worklist old remaining pending → ∀ w, old w v = next w v) :
    worklist old remaining pending = worklist next remaining more := by
  have sameFilter : remaining.filter pending = remaining.filter more := List.filter_congr sameSeeds
  match choice : remaining.filter pending with
  | [] =>
    rw [worklist_empty old remaining pending choice]
    exact (worklist_empty next remaining more (sameFilter.symm.trans choice)).symm
  | v :: rest =>
    have active : v ∈ remaining.filter pending := by rw [choice]; exact List.mem_cons_self
    have present := (List.mem_filter.mp active).1
    have oldRun := worklist_pop old remaining pending v rest choice
    have newRun := worklist_pop next remaining more v rest (sameFilter.symm.trans choice)
    have reached : v ∈ worklist old remaining pending := by rw [oldRun]; exact List.mem_cons_self
    rw [oldRun, newRun]
    congr 1
    apply worklist_congr_reached old next (without remaining v) (addPredecessors old pending v) (addPredecessors next more v)
    · intro w included
      have registered := ((mem_without remaining v w).mp included).1
      simp only [addPredecessors, sameSeeds w registered, sameEdges v reached w]
    · intro u included w
      exact sameEdges u (by rw [oldRun]; exact List.mem_cons_of_mem v included) w
termination_by remaining.length
decreasing_by exact without_length_lt remaining v present

end LNF