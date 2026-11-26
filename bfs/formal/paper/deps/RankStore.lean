module
public import OrderUpdate

@[expose] public section

/-! Direct rank-to-vertex fields. Numeric clearing and sequential writes
visit only the replaced suffix. The field model includes absent entries
outside the selected order; these cannot retain stale selected vertices. -/
namespace DynamicLexBFS.RankStore
variable {α : Type}

abbrev Store (α : Type) := Nat → Option α

def put (state : Store α) (time : Nat) (value : Option α) : Store α :=
  fun i => if i = time then value else state i

def writeFrom : Store α → Nat → List α → Store α × Nat
  | state, _, [] => (state,0)
  | state, time, v :: vs =>
    let rest := writeFrom (put state time (some v)) (time+1) vs
    (rest.1,rest.2+2)

def clearFrom : Store α → Nat → Nat → Store α × Nat
  | state, _, 0 => (state,0)
  | state, time, count+1 =>
    let rest := clearFrom (put state time none) (time+1) count
    (rest.1,rest.2+2)

def Model (state : Store α) (order : List α) : Prop :=
  state 0 = none ∧ ∀ i, state (i+1) = order[i]?

theorem write_charge (state : Store α) (time : Nat) (xs : List α) :
    (writeFrom state time xs).2 = 2*xs.length := by
  induction xs generalizing state time with
  | nil => rfl
  | cons v vs ih => simp only [writeFrom,ih,List.length_cons]; omega

theorem write_frame (state : Store α) (time : Nat) (xs : List α) (i : Nat)
    (hi : i < time ∨ time+xs.length ≤ i) : (writeFrom state time xs).1 i = state i := by
  induction xs generalizing state time with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ time := by simp only [List.length_cons] at hi; omega
    have htail : i < time+1 ∨ time+1+vs.length ≤ i := by
      simp only [List.length_cons] at hi
      omega
    simpa only [writeFrom,put,ite_eq_right hne] using ih (put state time (some v)) (time+1) htail

theorem write_at (state : Store α) (time : Nat) (xs : List α) (i : Nat) (hi : i < xs.length) :
    (writeFrom state time xs).1 (time+i) = xs[i]? := by
  induction xs generalizing state time i with
  | nil => simp at hi
  | cons v vs ih =>
    cases i with
    | zero =>
      have hf := write_frame (put state time (some v)) (time+1) vs time (Or.inl (by omega))
      simpa [writeFrom,put] using hf
    | succ i =>
      have hh := ih (put state time (some v)) (time+1) i (by simpa using hi)
      simpa [writeFrom,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

theorem clear_charge (state : Store α) (time count : Nat) :
    (clearFrom state time count).2 = 2*count := by
  induction count generalizing state time with
  | zero => rfl
  | succ count ih => simp only [clearFrom,ih]; omega

theorem clear_value (state : Store α) (time count i : Nat) :
    (clearFrom state time count).1 i = if time ≤ i ∧ i < time+count then none else state i := by
  induction count generalizing state time with
  | zero => simp only [clearFrom,Nat.add_zero,ite_eq_right (show ¬(time ≤ i ∧ i < time) by omega)]
  | succ count ih =>
    simp only [clearFrom,ih,put]
    by_cases he : i = time
    · subst i
      simp
    · by_cases hlo : time ≤ i <;> by_cases hhi : i < time+(count+1) <;>
        simp [he,hlo,hhi,show time+1 ≤ i ↔ time ≤ i by omega,show time+1+count = time+(count+1) by omega]

theorem clear_suffix (state : Store α) (pre tail : List α) (hm : Model state (pre ++ tail)) :
    Model (clearFrom state (pre.length+1) tail.length).1 pre := by
  refine ⟨?_,?_⟩
  · simpa [clear_value] using hm.1
  · intro i
    rw [clear_value,hm.2 i]
    by_cases hp : i < pre.length
    · rw [ite_eq_right (by omega),List.getElem?_append_left hp]
    · have hp' : pre.length ≤ i := by omega
      have he : pre[i]? = none := List.getElem?_eq_none hp'
      rw [List.getElem?_append_right hp',he]
      by_cases ht : i < pre.length+tail.length
      · rw [ite_eq_left (by omega)]
      · rw [ite_eq_right (by omega),List.getElem?_eq_none (by omega)]

theorem write_append (state : Store α) (pre tail : List α) (hm : Model state pre) :
    Model (writeFrom state (pre.length+1) tail).1 (pre ++ tail) := by
  refine ⟨?_,?_⟩
  · rw [write_frame state (pre.length+1) tail 0 (Or.inl (by omega))]
    exact hm.1
  · intro i
    by_cases hp : i < pre.length
    · rw [write_frame state (pre.length+1) tail (i+1) (Or.inl (by omega)),hm.2 i,
        List.getElem?_append_left hp]
    · have hp' : pre.length ≤ i := by omega
      rw [List.getElem?_append_right hp']
      by_cases ht : i-pre.length < tail.length
      · have ha := write_at state (pre.length+1) tail (i-pre.length) ht
        have he : pre.length+1+(i-pre.length) = i+1 := by omega
        rw [he] at ha
        exact ha
      · rw [write_frame state (pre.length+1) tail (i+1) (Or.inr (by omega)),hm.2 i,
          List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

def create (order : List α) : Store α × Nat := writeFrom (fun _ => none) 1 order

theorem create_correct_cost (order : List α) :
    Model (create order).1 order ∧ (create order).2 = 2*order.length := by
  have hm : Model (fun _ => none) ([] : List α) := ⟨rfl,by intro i; simp⟩
  exact ⟨write_append (fun _ => none) [] order hm,write_charge _ _ _⟩

def replace (state : Store α) (T oldEnd : Nat) (newSuffix : List α) : Store α × Nat :=
  let erased := clearFrom state (T+1) (oldEnd-T)
  let written := writeFrom erased.1 (T+1) newSuffix
  (written.1,erased.2+written.2+2)

theorem replace_correct_cost (state : Store α) (pre oldSuffix newSuffix : List α)
    (hm : Model state (pre ++ oldSuffix)) :
    Model (replace state pre.length (pre.length+oldSuffix.length) newSuffix).1 (pre ++ newSuffix) ∧
      (replace state pre.length (pre.length+oldSuffix.length) newSuffix).2 =
        2*oldSuffix.length+2*newSuffix.length+2 := by
  have hc := clear_suffix state pre oldSuffix hm
  have hw := write_append (clearFrom state (pre.length+1) oldSuffix.length).1 pre newSuffix hc
  refine ⟨?_,?_⟩
  · simpa only [replace,Nat.add_sub_cancel_left] using hw
  · simp only [replace,clear_charge,write_charge,Nat.add_sub_cancel_left]

end DynamicLexBFS.RankStore
