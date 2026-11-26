module
public import IndexedParent

@[expose] public section

/-! Actual parent and level fields, with absent values for unsettled
vertices. Writing and clearing visit only the supplied vertices. -/
namespace DynamicLexBFS.AuxFields
variable {α : Type} [DecidableEq α]

structure State (α : Type) where
  parent : α → Option α
  level : α → Option Nat

def Model (state : State α) (done : List α) (parents : α → Option α) (d : α → Nat) : Prop :=
  (∀ v, state.parent v = if v ∈ done then parents v else none) ∧
  (∀ v, state.level v = if v ∈ done then some (d v) else none)

def empty : State α := ⟨fun _ => none,fun _ => none⟩

def put (state : State α) (v : α) (parent : Option α) (level : Option Nat) : State α :=
  ⟨fun w => if w = v then parent else state.parent w,
   fun w => if w = v then level else state.level w⟩

theorem empty_model (parents : α → Option α) (d : α → Nat) : Model empty [] parents d := by
  constructor <;> intro v <;> simp [empty]

theorem write_model (state : State α) (done : List α) (parents : α → Option α) (d : α → Nat)
    (hm : Model state done parents d) (v : α) :
    Model (put state v (parents v) (some (d v))) (done ++ [v]) parents d := by
  constructor
  · intro w
    by_cases he : w = v <;> simp [put,he,hm.1 w]
  · intro w
    by_cases he : w = v <;> simp [put,he,hm.2 w]

def clear : State α → List α → State α × Nat
  | state, [] => (state,0)
  | state, v :: vs =>
    let rest := clear (put state v none none) vs
    (rest.1,rest.2+3)

theorem clear_charge (state : State α) (xs : List α) : (clear state xs).2 = 3*xs.length := by
  induction xs generalizing state with
  | nil => rfl
  | cons v vs ih => simp only [clear,ih,List.length_cons]; omega

theorem clear_values (state : State α) (xs : List α) (w : α) :
    (clear state xs).1.parent w = (if w ∈ xs then none else state.parent w) ∧
    (clear state xs).1.level w = (if w ∈ xs then none else state.level w) := by
  induction xs generalizing state with
  | nil => simp [clear]
  | cons v vs ih =>
    have hh := ih (put state v none none)
    simp only [clear]
    rw [hh.1,hh.2]
    by_cases he : w = v <;> by_cases ht : w ∈ vs <;> simp [put,he,ht]

theorem clear_suffix (state : State α) (pre tail : List α) (parents : α → Option α) (d : α → Nat)
    (hm : Model state (pre ++ tail) parents d) (hn : (pre ++ tail).Nodup) :
    Model (clear state tail).1 pre parents d := by
  constructor
  · intro v
    rw [(clear_values state tail v).1,hm.1 v]
    by_cases hp : v ∈ pre
    · have ht : v ∉ tail := fun hv => (List.nodup_append.mp hn).2.2 v hp v hv rfl
      simp [hp,ht]
    · by_cases ht : v ∈ tail <;> simp [hp,ht]
  · intro v
    rw [(clear_values state tail v).2,hm.2 v]
    by_cases hp : v ∈ pre
    · have ht : v ∉ tail := fun hv => (List.nodup_append.mp hn).2.2 v hp v hv rfl
      simp [hp,ht]
    · by_cases ht : v ∈ tail <;> simp [hp,ht]

theorem transport (state : State α) (done : List α) (parents parents' : α → Option α) (d d' : α → Nat)
    (hm : Model state done parents d) (hp : ∀ v ∈ done, parents v = parents' v)
    (hd : ∀ v ∈ done, d v = d' v) : Model state done parents' d' := by
  constructor
  · intro v
    rw [hm.1 v]
    by_cases hv : v ∈ done <;> simp [hv,hp v]
  · intro v
    rw [hm.2 v]
    by_cases hv : v ∈ done <;> simp [hv,hd v]

end DynamicLexBFS.AuxFields
