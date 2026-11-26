module
public import CircularRelation

@[expose] public section

/-! The parent field agrees with the maintained child indices. This
invariant is separate from pointer representation, so intermediate
append-before-remove states can contain two occurrences of one value. -/
namespace DynamicLexBFS.CircularOwnership
open CircularIndex OwnedChildOwners
variable {α : Type} [DecidableEq α]

def Owns (index : α → α → Option Nat) (parents : α → Option α) : Prop :=
  ∀ p v, index p v ≠ none ↔ parents v = some p

omit [DecidableEq α] in
theorem empty_owns : Owns (fun _ _ : α => none) (fun _ => none) := by
  intro p v
  simp

omit [DecidableEq α] in
theorem none_at (index : α → α → Option Nat) (parents : α → Option α)
    (ho : Owns index parents) (p v : α) (hp : parents v ≠ some p) : index p v = none := by
  cases hi : index p v with
  | none => rfl
  | some h =>
    have hn : index p v ≠ none := by rw [hi]; simp
    exact False.elim (hp ((ho p v).mp hn))

theorem append_owns (index : α → α → Option Nat) (parents : α → Option α)
    (ho : Owns index parents) (p v : α) (h : Nat) (hv : parents v = none) :
    Owns (putIndex index p v (some h)) (writeParent parents v (some p)) := by
  intro q w
  by_cases hw : w = v
  · subst w
    by_cases hq : q = p
    · subst q
      simp [putIndex,put,writeParent]
    · have hn := none_at index parents ho q v (by rw [hv]; simp)
      simp [putIndex,put,writeParent,hq,hn,Ne.symm hq]
  · by_cases hq : q = p <;> simpa [putIndex,put,writeParent,hq,hw] using ho q w

theorem erase_owns (index : α → α → Option Nat) (parents : α → Option α)
    (ho : Owns index parents) (p v : α) (hp : parents v = some p) :
    Owns (putIndex index p v none) (writeParent parents v none) := by
  intro q w
  by_cases hw : w = v
  · subst w
    by_cases hq : q = p
    · subst q
      simp [putIndex,put,writeParent]
    · have hn := none_at index parents ho q v (by rw [hp]; simpa using Ne.symm hq)
      simp [putIndex,put,writeParent,hq,hn]
  · by_cases hq : q = p <;> simpa [putIndex,put,writeParent,hq,hw] using ho q w

theorem index_comm (index : α → α → Option Nat) (p q v : α) (a b : Option Nat) (hpq : p ≠ q) :
    putIndex (putIndex index p v a) q v b = putIndex (putIndex index q v b) p v a := by
  funext t w
  by_cases ht : t = p
  · subst t
    simp [putIndex,put,hpq]
  · by_cases hq : t = q <;> simp [putIndex,put,ht,hq,Ne.symm hpq]

theorem move_owns (index : α → α → Option Nat) (parents : α → Option α)
    (ho : Owns index parents) (p q v : α) (h : Nat) (hp : parents v = some p) :
    Owns (putIndex (putIndex index p v none) q v (some h)) (writeParent parents v (some q)) := by
  have he := erase_owns index parents ho p v hp
  have ha := append_owns (putIndex index p v none) (writeParent parents v none) he q v h
    (by simp [writeParent])
  simpa only [write_twice] using ha

theorem move_reversed_owns (index : α → α → Option Nat) (parents : α → Option α)
    (ho : Owns index parents) (p q v : α) (h : Nat) (hp : parents v = some p) (hpq : p ≠ q) :
    Owns (putIndex (putIndex index q v (some h)) p v none) (writeParent parents v (some q)) := by
  rw [index_comm index q p v (some h) none (Ne.symm hpq)]
  exact move_owns index parents ho p q v h hp

theorem append_correct (state : State α α) (rows : α → List Nat) (hm : Model state rows)
    (parents : α → Option α) (ho : Owns state.index parents) (p v : α) (hv : parents v = none) :
    Owns (CircularIndexAppend.append state p v).1.index (writeParent parents v (some p)) := by
  have hi := none_at state.index parents ho p v (by rw [hv]; simp)
  rw [CircularIndexAppend.append_run state rows hm p v hi]
  exact append_owns state.index parents ho p v state.nextId hv

theorem erase_correct (state : State α α) (parents : α → Option α)
    (ho : Owns state.index parents) (p v : α) (hp : parents v = some p) :
    Owns (CircularIndexErase.erase state p v).1.index (writeParent parents v none) := by
  have hn := (ho p v).mpr hp
  cases hi : state.index p v with
  | none => exact False.elim (hn hi)
  | some h =>
    rw [CircularIndexErase.erase_run state p v h hi]
    exact erase_owns state.index parents ho p v hp

theorem erase_append_correct (state : State α α) (rows : α → List Nat) (hm : Model state rows)
    (parents : α → Option α) (ho : Owns state.index parents) (p q v : α)
    (hp : parents v = some p) :
    Owns (CircularIndexTransfer.eraseAppend state p q v).1.index (writeParent parents v (some q)) := by
  have hn := (ho p v).mpr hp
  obtain ⟨h,pre,post,hi,hr,hmodel,_⟩ := CircularIndexErase.correct_cost state rows hm p v hn
  have he := erase_correct state parents ho p v hp
  have ha := append_correct (CircularIndexErase.erase state p v).1
    (CircularFamily.replace rows p (pre ++ post)) hmodel (writeParent parents v none) he q v
    (by simp [writeParent])
  simpa only [CircularIndexTransfer.eraseAppend,write_twice] using ha

theorem append_erase_correct (state : State α α) (rows : α → List Nat) (hm : Model state rows)
    (parents : α → Option α) (ho : Owns state.index parents) (p q v : α)
    (hp : parents v = some p) (hpq : p ≠ q) :
    Owns (CircularIndexTransfer.appendErase state p q v).1.index (writeParent parents v (some q)) := by
  have hq := none_at state.index parents ho q v (by rw [hp]; simpa using hpq)
  have hn := (ho p v).mpr hp
  cases hi : state.index p v with
  | none => exact False.elim (hn hi)
  | some h =>
    have ha : (CircularIndexAppend.append state q v).1.index p v = some h := by
      rw [CircularIndexAppend.append_run state rows hm q v hq]
      change putIndex state.index q v (some state.nextId) p v = some h
      rw [put_index_other_owner _ q p v v _ hpq]
      exact hi
    change Owns (CircularIndexErase.erase (CircularIndexAppend.append state q v).1 p v).1.index _
    rw [CircularIndexErase.erase_run _ p v h ha]
    change Owns (putIndex (CircularIndexAppend.append state q v).1.index p v none) _
    rw [CircularIndexAppend.append_run state rows hm q v hq]
    exact move_reversed_owns state.index parents ho p q v state.nextId hp hpq

omit [DecidableEq α] in
theorem value_owners (state : State α α) (rows : α → List Nat) (hm : Model state rows)
    (parents : α → Option α) (ho : Owns state.index parents) :
    OwnedChildMove.Owners (CircularIndexValues.values state rows) parents := by
  intro p v
  rw [CircularIndexValues.mem_values state rows hm p v]
  constructor
  · rintro ⟨h,hh⟩
    apply (ho p v).mp
    rw [hh]
    simp
  · intro hp
    have hn := (ho p v).mpr hp
    cases hi : state.index p v with
    | none => exact False.elim (hn hi)
    | some h => exact ⟨h,rfl⟩

omit [DecidableEq α] in
theorem abstract_model (state : State α α) (heap : OwnedChildLists.Heap α)
    (parents : α → Option α) (hr : CircularRelation.Related state heap) (ho : Owns state.index parents) :
    OwnedChildFamily.Model heap parents := by
  obtain ⟨rows,hm,hrep⟩ := hr
  exact ⟨CircularIndexValues.values state rows,hrep,value_owners state rows hm parents ho⟩

end DynamicLexBFS.CircularOwnership
