module
public import LevelEnds

@[expose] public section

/-! Indexed level endpoints and a height counter. The endpoint array is a
field store; the canonical label list is used only in its representation. -/
namespace DynamicLexBFS.LevelStore
open LevelEnds

structure State where
  ends : Nat → Option Nat
  height : Nat

def Model (state : State) (labels : List Nat) : Prop :=
  (∀ k, state.ends k = endpoint labels k) ∧ state.height = LevelEnds.height labels

def empty : State := ⟨fun _ => none,0⟩

def write (state : State) (k : Nat) (value : Option Nat) : State :=
  ⟨fun q => if q = k then value else state.ends q,state.height⟩

def append (state : State) (k position : Nat) : State :=
  ⟨fun q => if q = k then some position else state.ends q,k+1⟩

theorem empty_model : Model empty [] := by
  exact ⟨fun k => (at_empty k).symm,rfl⟩

theorem append_model (state : State) (labels : List Nat) (k : Nat)
    (hm : Model state labels) (hmax : ∀ j ∈ labels, j ≤ k) :
    Model (append state k (labels.length+1)) (labels ++ [k]) := by
  constructor
  · intro q
    simp only [append,hm.1 q,at_append labels k hmax q]
  · exact (height_append labels k).symm

def clear {α : Type} (levels : α → Nat) : State → List α → State × Nat
  | state, [] => (state,0)
  | state, v :: vs =>
    let rest := clear levels (write state (levels v) none) vs
    (rest.1,rest.2+3)

theorem clear_values {α : Type} (levels : α → Nat) (state : State) (vs : List α) :
    (∀ k, (clear levels state vs).1.ends k = if k ∈ vs.map levels then none else state.ends k) ∧
      (clear levels state vs).1.height = state.height := by
  induction vs generalizing state with
  | nil => exact ⟨by simp [clear],rfl⟩
  | cons v vs ih =>
    have hh := ih (write state (levels v) none)
    constructor
    · intro k
      simp only [clear]
      rw [hh.1 k]
      by_cases hv : k = levels v <;> simp [write,List.map_cons,hv]
    · exact hh.2

theorem clear_charge {α : Type} (levels : α → Nat) (state : State) (vs : List α) :
    (clear levels state vs).2 = 3*vs.length := by
  induction vs generalizing state with
  | nil => rfl
  | cons v vs ih =>
    simp only [clear,ih,List.length_cons]
    omega

def trim {α : Type} (levels : α → Nat) (state : State) (pivot : α) (position : Nat) (vs : List α) : State × Nat :=
  let cleared := clear levels state vs
  (append cleared.1 (levels pivot) position,cleared.2+5)

theorem trim_model {α : Type} (levels : α → Nat) (state : State) (pivot : α)
    (pre : List Nat) (tail : List α)
    (hm : Model state ((pre ++ [levels pivot]) ++ tail.map levels))
    (hpre : ∀ j ∈ pre, j ≤ levels pivot) (htail : ∀ v ∈ tail, levels pivot ≤ levels v) :
    Model (trim levels state pivot (pre.length+1) tail).1 (pre ++ [levels pivot]) ∧
      (trim levels state pivot (pre.length+1) tail).2 = 3*tail.length+5 := by
  have hc := clear_values levels state tail
  have hmax : ∀ j ∈ pre ++ [levels pivot], j ≤ levels pivot := by
    intro j hj
    rcases List.mem_append.mp hj with hp | hp
    · exact hpre j hp
    · simpa only [List.mem_singleton.mp hp] using Nat.le_refl (levels pivot)
  have hmin : ∀ j ∈ tail.map levels, levels pivot ≤ j := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
    exact htail v hv
  constructor
  · constructor
    · intro k
      simp only [trim,append,hc.1 k,hm.1 k]
      by_cases hk : k = levels pivot
      · subst k
        rw [ite_eq_left rfl,at_cut (pre ++ [levels pivot]) (levels pivot) (by simp) hmax]
        simp only [List.length_append,List.length_singleton]
      · rw [ite_eq_right hk]
        by_cases hlt : k < levels pivot
        · have hn : k ∉ tail.map levels := by
            intro hh
            have hb := hmin k hh
            omega
          rw [ite_eq_right hn]
          exact below_cut (pre ++ [levels pivot]) (tail.map levels) (levels pivot) k hlt hmin
        · have hgt : levels pivot < k := by omega
          have hp := above_cut (pre ++ [levels pivot]) (levels pivot) k hgt hmax
          rw [hp]
          by_cases ht : k ∈ tail.map levels
          · exact ite_eq_left ht
          · rw [ite_eq_right ht]
            apply (at_none _ k).mpr
            have hnp : k ∉ pre ++ [levels pivot] := (at_none _ k).mp hp
            simpa only [List.mem_append,not_or] using And.intro hnp ht
    · exact (height_append pre (levels pivot)).symm
  · simp only [trim,clear_charge]

end DynamicLexBFS.LevelStore
