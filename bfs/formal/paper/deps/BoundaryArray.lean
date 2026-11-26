module
public import BoundaryTrace

@[expose] public section

/-! The boundary array has a cached count and direct endpoint slots.
Push and pop touch its last slot only, including clearing a popped entry. -/
namespace DynamicLexBFS.BoundaryArray

structure State where
  values : RankStore.Store Nat
  count : Nat

def Model (state : State) (values : List Nat) : Prop :=
  RankStore.Model state.values values ∧ state.count = values.length

def empty : State := ⟨fun _ => none,0⟩

def push (state : State) (value : Nat) : State × Nat :=
  let written := RankStore.writeFrom state.values (state.count+1) [value]
  (⟨written.1,state.count+1⟩,written.2+2)

def pop (state : State) : State × Nat :=
  let cleared := RankStore.clearFrom state.values state.count 1
  (⟨cleared.1,state.count-1⟩,cleared.2+2)

def peek (state : State) : Option Nat := state.values state.count

theorem empty_model : Model empty [] := by
  exact ⟨⟨rfl,by intro i; simp [empty]⟩,rfl⟩

theorem push_correct_cost (state : State) (values : List Nat) (value : Nat) (hm : Model state values) :
    Model (push state value).1 (values ++ [value]) ∧ (push state value).2 = 4 := by
  have hw := RankStore.write_append state.values values [value] hm.1
  constructor
  · constructor
    · simpa only [push,hm.2] using hw
    · simp only [push,hm.2,List.length_append,List.length_singleton]
  · simp only [push,RankStore.write_charge,List.length_singleton]

theorem pop_correct_cost (state : State) (values : List Nat) (value : Nat) (hm : Model state (values ++ [value])) :
    Model (pop state).1 values ∧ (pop state).2 = 4 := by
  have hc := RankStore.clear_suffix state.values values [value] hm.1
  constructor
  · constructor
    · simpa only [pop,hm.2,List.length_append,List.length_singleton] using hc
    · simp only [pop,hm.2,List.length_append,List.length_singleton,Nat.add_sub_cancel]
  · simp only [pop,RankStore.clear_charge]

theorem peek_last (state : State) (values : List Nat) (value : Nat) (hm : Model state (values ++ [value])) :
    peek state = some value := by
  rw [peek,hm.2,List.length_append,List.length_singleton,hm.1.2 values.length,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem peek_empty (state : State) (hm : Model state []) : peek state = none := by
  rw [peek,hm.2]
  exact hm.1.1

theorem peek_member (state : State) (values : List Nat) (hm : Model state values)
    (hn : 0 < state.count) : ∃ v, peek state = some v ∧ v ∈ values := by
  have hcount := hm.2
  have hi : state.count-1 < values.length := by omega
  have hv := hm.1.2 (state.count-1)
  have he : state.count-1+1 = state.count := by omega
  rw [he,List.getElem?_eq_getElem hi] at hv
  exact ⟨values[state.count-1],hv,List.getElem_mem hi⟩

theorem count_zero (state : State) (values : List Nat) (hm : Model state values) :
    state.count = 0 ↔ values = [] := by
  rw [hm.2,List.length_eq_zero_iff]

end DynamicLexBFS.BoundaryArray
