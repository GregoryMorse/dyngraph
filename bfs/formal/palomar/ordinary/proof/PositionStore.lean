module
public import StoredExecutable

@[expose] public section

/-! Actual position writes, clearing and suffix replacement. Ghost lists
describe the positions; the programs visit only their supplied write lists,
and never use idxOf or traverse the retained prefix. -/
namespace DynamicLexBFS.PositionStore
variable {α : Type} [DecidableEq α]

abbrev Store (α : Type) := α → Option Nat

def put (state : Store α) (v : α) (value : Option Nat) : Store α :=
  fun w => if w = v then value else state w

def writeFrom : Store α → Nat → List α → Store α × Nat
  | state, _, [] => (state,0)
  | state, time, v :: vs =>
    let rest := writeFrom (put state v (some time)) (time+1) vs
    (rest.1,rest.2+2)

def clear : Store α → List α → Store α × Nat
  | state, [] => (state,0)
  | state, v :: vs =>
    let rest := clear (put state v none) vs
    (rest.1,rest.2+2)

theorem write_charge (state : Store α) (time : Nat) (xs : List α) :
    (writeFrom state time xs).2 = 2*xs.length := by
  induction xs generalizing state time with
  | nil => rfl
  | cons v vs ih => simp only [writeFrom,ih,List.length_cons]; omega

theorem write_value (state : Store α) (time : Nat) (xs : List α) (hn : xs.Nodup) (w : α) :
    (writeFrom state time xs).1 w = if w ∈ xs then some (time+xs.idxOf w) else state w := by
  induction xs generalizing state time with
  | nil => simp [writeFrom]
  | cons v vs ih =>
    have hnot := (List.nodup_cons.mp hn).1
    have ht := (List.nodup_cons.mp hn).2
    simp only [writeFrom,ih _ _ ht]
    by_cases hw : w = v
    · subst w
      simp [put,hnot]
    · by_cases hm : w ∈ vs <;>
        simp [put,hw,Ne.symm hw,hm,List.idxOf_cons,beq_iff_eq,Nat.add_comm,Nat.add_left_comm]

theorem clear_charge (state : Store α) (xs : List α) : (clear state xs).2 = 2*xs.length := by
  induction xs generalizing state with
  | nil => rfl
  | cons v vs ih => simp only [clear,ih,List.length_cons]; omega

theorem clear_value (state : Store α) (xs : List α) (w : α) :
    (clear state xs).1 w = if w ∈ xs then none else state w := by
  induction xs generalizing state with
  | nil => simp [clear]
  | cons v vs ih =>
    simp only [clear,ih]
    by_cases hw : w = v <;> by_cases hm : w ∈ vs <;> simp [put,hw,hm]

def create (order : List α) : Store α × Nat := writeFrom (fun _ => none) 1 order

theorem create_correct_cost (order : List α) (hn : order.Nodup) :
    PrefixVisited.Positions (create order).1 order ∧ (create order).2 = 2*order.length := by
  refine ⟨?_,write_charge _ _ _⟩
  intro v
  simpa [create,Nat.add_comm] using write_value (fun _ => none) 1 order hn v

theorem clear_suffix (state : Store α) (pre tail : List α)
    (hp : PrefixVisited.Positions state (pre ++ tail)) (hn : (pre ++ tail).Nodup) :
    PrefixVisited.Positions (clear state tail).1 pre := by
  intro v
  rw [clear_value,hp v]
  by_cases hpre : v ∈ pre
  · have htail : v ∉ tail := fun hm => (List.nodup_append.mp hn).2.2 v hpre v hm rfl
    simp [hpre,htail,List.idxOf_append]
  · by_cases htail : v ∈ tail <;> simp [hpre,htail]

theorem write_append (state : Store α) (pre tail : List α) (time : Nat) (ht : time = pre.length+1)
    (hp : PrefixVisited.Positions state pre) (hn : (pre ++ tail).Nodup) :
    PrefixVisited.Positions (writeFrom state time tail).1 (pre ++ tail) := by
  intro v
  rw [write_value state time tail (List.nodup_append.mp hn).2.1 v,hp v]
  by_cases hpre : v ∈ pre
  · have htail : v ∉ tail := fun hm => (List.nodup_append.mp hn).2.2 v hpre v hm rfl
    simp [hpre,htail,List.idxOf_append]
  · by_cases htail : v ∈ tail <;>
      simp [hpre,htail,List.idxOf_append,ht,Nat.add_assoc,Nat.add_comm]

def replace (state : Store α) (T : Nat) (oldSuffix newSuffix : List α) : Store α × Nat :=
  let erased := clear state oldSuffix
  let written := writeFrom erased.1 (T+1) newSuffix
  (written.1,erased.2+written.2+2)

theorem replace_correct_cost (state : Store α) (T : Nat) (pre oldSuffix newSuffix : List α)
    (ht : T = pre.length) (hp : PrefixVisited.Positions state (pre ++ oldSuffix))
    (hold : (pre ++ oldSuffix).Nodup) (hnew : (pre ++ newSuffix).Nodup) :
    PrefixVisited.Positions (replace state T oldSuffix newSuffix).1 (pre ++ newSuffix) ∧
      (replace state T oldSuffix newSuffix).2 = 2*oldSuffix.length+2*newSuffix.length+2 := by
  refine ⟨write_append _ pre newSuffix (T+1) (by omega) (clear_suffix state pre oldSuffix hp hold) hnew,?_⟩
  simp only [replace,clear_charge,write_charge]

theorem replace_prefix_flag (state : Store α) (T : Nat) (pre oldSuffix newSuffix : List α)
    (ht : T = pre.length) (hp : PrefixVisited.Positions state (pre ++ oldSuffix))
    (hold : (pre ++ oldSuffix).Nodup) (hnew : (pre ++ newSuffix).Nodup) :
    PrefixVisited.prefixFlag (replace state T oldSuffix newSuffix).1 T =
      PrefixVisited.prefixFlag state T := by
  have hn := (replace_correct_cost state T pre oldSuffix newSuffix ht hp hold hnew).1
  have hb := PrefixVisited.prefix_seen state (pre ++ oldSuffix) T hp hold
  have ha := PrefixVisited.prefix_seen (replace state T oldSuffix newSuffix).1 (pre ++ newSuffix) T hn hnew
  have htakeOld : (pre ++ oldSuffix).take T = pre := by simp [ht]
  have htakeNew : (pre ++ newSuffix).take T = pre := by simp [ht]
  funext v
  have h1 := ha v
  have h2 := hb v
  rw [htakeNew] at h1
  rw [htakeOld] at h2
  exact Bool.eq_iff_iff.mpr (h1.trans h2.symm)

end DynamicLexBFS.PositionStore
