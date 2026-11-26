module

public import LNF.Reducible.Collect
import LNF.WorklistCongruence

public section

/-! Primitive read frames and empty-seed execution for the actual collector.
A successful reached-body frame transports the exact list, with all
validation still checked in the receiving program. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u} [DecidableEq V]

theorem collect_seedless (I : CollectInputs V) (registered : ∀ v, v ∈ I.vertices)
    (empty : I.vertices.any I.seeds = false) : collectValidate I = some [] := by
  have unselected := List.any_eq_false.mp empty
  have filterEmpty : I.vertices.filter I.seeds = [] := by
    cases choice : I.vertices.filter I.seeds with
    | nil => rfl
    | cons key rest =>
      have included : key ∈ I.vertices.filter I.seeds := by rw [choice]; exact List.mem_cons_self
      have selected := List.mem_filter.mp included
      exact False.elim (unselected key selected.1 selected.2)
  apply (collect_success I registered []).mpr
  refine ⟨?_, (worklist_empty _ _ _ filterEmpty).symm, ?_⟩
  · intro key seed
    exact False.elim (unselected key (registered key) seed)
  · intro key included
    exact False.elim (List.not_mem_nil included)

theorem collect_success_read_frame (old next : CollectInputs V)
    (registered : ∀ v, v ∈ old.vertices) (vertices : old.vertices = next.vertices)
    (seeds : old.seeds = next.seeds) (allowed : old.allowed = next.allowed)
    {body : List V} (success : collectValidate old = some body)
    (edges : ∀ v, v ∈ body → ∀ key, expand old key v = expand next key v)
    (checks : ∀ v, v ∈ body → checkAt old v = checkAt next v) : collectValidate next = some body := by
  have nextRegistered : ∀ v, v ∈ next.vertices := fun v => vertices ▸ registered v
  have oldSpec := (collect_success old registered body).mp success
  have sameWorklist := worklist_congr_reached (expand old) (expand next) old.vertices old.seeds next.seeds
    (fun key _ => congrFun seeds key)
    (fun v included key => edges v (oldSpec.2.1 ▸ included) key)
  apply (collect_success next nextRegistered body).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro key seed
    rw [← seeds] at seed
    rw [← allowed]
    exact oldSpec.1 key seed
  · rw [← vertices]
    exact oldSpec.2.1.trans sameWorklist
  · intro v included w candidate
    have oldCheck : checkAt old v = true := by
      apply (allImplies_true old.vertices registered _ _).mpr
      exact oldSpec.2.2 v included
    have nextCheck : checkAt next v = true := (checks v included).symm.trans oldCheck
    exact (allImplies_true next.vertices nextRegistered _ _).mp nextCheck w candidate


/-- The enqueue exclusion holds for the complete body when it holds for all seeds. -/
theorem collected_eff_excludes_head (I : CollectInputs V) (registered : ∀ v, v ∈ I.vertices)
    (seeds : ∀ key, I.seeds key = true → I.eff key ≠ some I.head)
    {body : List V} (success : collectValidate I = some body) {v : V} (included : v ∈ body) :
    I.eff v ≠ some I.head := by
  have closure := (collected_body_exact I registered success v).mp included
  induction closure with
  | seed selected => exact seeds _ selected
  | pred edge _ _ => exact ((expand_iff I _ _).mp edge).2.2

/-- Current raw graph reads only need to agree at the actually popped targets. -/
theorem collect_success_edge_frame (old next : CollectInputs V)
    (registered : ∀ v, v ∈ old.vertices) (vertices : old.vertices = next.vertices)
    (head : old.head = next.head) (back : old.back = next.back) (lift : old.lift = next.lift)
    (eff : old.eff = next.eff) (allowed : old.allowed = next.allowed) (seeds : old.seeds = next.seeds)
    {body : List V} (success : collectValidate old = some body)
    (edges : ∀ v, v ∈ body → ∀ w, old.edge w v = next.edge w v) : collectValidate next = some body := by
  have raw : ∀ v, v ∈ body → (fun w => rawCandidate old w v) = (fun w => rawCandidate next w v) := by
    intro v included
    funext w
    simp only [rawCandidate, edges v included w, back]
  have reads : ∀ v, v ∈ body → ∀ key, liftedRead old key v = liftedRead next key v := by
    intro v included key
    unfold liftedRead
    rw [vertices, lift]
    congr 1
    funext w
    rw [congrFun (raw v included) w]
  apply collect_success_read_frame old next registered vertices seeds allowed success
  · intro v included key
    simp only [expand, reads v included key, head, eff]
  · intro v included
    unfold checkAt
    rw [vertices, raw v included, allowed, lift]

end LNF.Reducible
