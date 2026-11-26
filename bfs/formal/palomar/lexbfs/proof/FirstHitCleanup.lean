module
public import FirstHitFrame

@[expose] public section

/-! Clear only old suffix vertices absent from the completed order.
The caller supplies them in reverse old order, matching the later child
removal traversal. Retained and newly reachable vertices are preserved. -/
namespace DynamicLexBFS.FirstHitCleanup
variable {α : Type} [DecidableEq α]

def run (visited : α → Bool) : List α → AuxFields.State α → AuxFields.State α × Nat
  | [], state => (state,0)
  | v :: vs, state =>
    if visited v then
      let rest := run visited vs state
      (rest.1,rest.2+1)
    else
      let rest := run visited vs (AuxFields.put state v none none)
      (rest.1,rest.2+4)

theorem charge (visited : α → Bool) (garbage : List α) (state : AuxFields.State α) :
    (run visited garbage state).2 ≤ 4*garbage.length := by
  induction garbage generalizing state with
  | nil => simp [run]
  | cons v vs ih =>
    cases hv : visited v with
    | true =>
      have hi := ih state
      simp only [run,hv,ite_true,List.length_cons]
      omega
    | false =>
      have hi := ih (AuxFields.put state v none none)
      simp only [run,hv,Bool.false_eq_true,ite_false,List.length_cons]
      omega

theorem values (visited : α → Bool) (garbage : List α) (state : AuxFields.State α) (v : α) :
    (run visited garbage state).1.parent v =
        (if v ∈ garbage ∧ visited v = false then none else state.parent v) ∧
      (run visited garbage state).1.level v =
        (if v ∈ garbage ∧ visited v = false then none else state.level v) := by
  induction garbage generalizing state with
  | nil => simp [run]
  | cons w ws ih =>
    cases hw : visited w with
    | true =>
      simp only [run,hw,ite_true]
      have hi := ih state
      rw [hi.1,hi.2]
      by_cases he : v = w
      · subst v
        simp only [hw,reduceCtorEq,and_false,ite_false,and_self]
      · simp [he]
    | false =>
      simp only [run,hw,Bool.false_eq_true,ite_false]
      have hi := ih (AuxFields.put state w none none)
      rw [hi.1,hi.2]
      by_cases he : v = w
      · subst v
        simp [AuxFields.put,hw]
      · simp [AuxFields.put,he]

theorem model (visited : α → Bool) (garbage order : List α) (state : AuxFields.State α)
    (parents : α → Option α) (d : α → Nat) (hv : IndexedReach.Seen visited order)
    (hselected : ∀ v ∈ order, state.parent v = parents v ∧ state.level v = some (d v))
    (houtside : ∀ v, v ∉ order → v ∉ garbage → state.parent v = none ∧ state.level v = none) :
    AuxFields.Model (run visited garbage state).1 order parents d := by
  have hvalues : ∀ v,
      (run visited garbage state).1.parent v = (if v ∈ order then parents v else none) ∧
      (run visited garbage state).1.level v = (if v ∈ order then some (d v) else none) := by
    intro v
    have hc := values visited garbage state v
    rw [hc.1,hc.2]
    by_cases hm : v ∈ order
    · have ht := (hv v).mpr hm
      simpa only [ht,reduceCtorEq,and_false,ite_false,ite_eq_left hm] using hselected v hm
    · have ht : visited v = false := by
        cases he : visited v with
        | false => rfl
        | true => exact False.elim (hm ((hv v).mp he))
      by_cases hg : v ∈ garbage
      · simp only [hg,ht,and_self,ite_true,ite_eq_right hm]
      · simpa only [hg,false_and,ite_false,ite_eq_right hm] using houtside v hm hg
  exact ⟨fun v => (hvalues v).1,fun v => (hvalues v).2⟩

end DynamicLexBFS.FirstHitCleanup
