module
public import RankPrefix

@[expose] public section

/-! Scan a supplied neighbor list through the maintained position index.
The result is the least present rank; absent vertices are ignored. -/
namespace DynamicLexBFS.PositionMinimum
variable {α : Type}

def combine : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

def scan (position : α → Option Nat) : List α → Option Nat × Nat
  | [] => (none,0)
  | v :: vs =>
    let rest := scan position vs
    (combine (position v) rest.1,rest.2+4)

def Minimum (position : α → Option Nat) (xs : List α) : Option Nat → Prop
  | none => ∀ v ∈ xs, position v = none
  | some i => (∃ v ∈ xs, position v = some i) ∧
    ∀ v ∈ xs, ∀ j, position v = some j → i ≤ j

theorem cons_minimum (position : α → Option Nat) (v : α) (vs : List α) (best : Option Nat)
    (hm : Minimum position vs best) : Minimum position (v :: vs) (combine (position v) best) := by
  cases hp : position v with
  | none =>
    cases best with
    | none =>
      simp only [combine,Minimum] at ⊢ hm
      intro w hw
      rcases List.mem_cons.mp hw with he | ht
      · simpa only [he] using hp
      · exact hm w ht
    | some j =>
      simp only [combine,Minimum] at ⊢ hm
      obtain ⟨⟨w,hw,he⟩,hmin⟩ := hm
      refine ⟨⟨w,List.mem_cons_of_mem _ hw,he⟩,?_⟩
      intro q hq k hk
      rcases List.mem_cons.mp hq with hqv | hqt
      · subst q; rw [hp] at hk; cases hk
      · exact hmin q hqt k hk
  | some i =>
    cases best with
    | none =>
      simp only [combine,Minimum] at ⊢ hm
      refine ⟨⟨v,by simp,hp⟩,?_⟩
      intro w hw j hj
      rcases List.mem_cons.mp hw with he | ht
      · subst w; rw [hp] at hj; exact Nat.le_of_eq (Option.some.inj hj)
      · rw [hm w ht] at hj; cases hj
    | some j =>
      simp only [combine,Minimum] at ⊢ hm
      obtain ⟨⟨w,hw,he⟩,hmin⟩ := hm
      refine ⟨?_,?_⟩
      · by_cases hij : i ≤ j
        · exact ⟨v,by simp,by simpa only [Nat.min_eq_left hij] using hp⟩
        · exact ⟨w,List.mem_cons_of_mem _ hw,by simpa only [Nat.min_eq_right (show j ≤ i by omega)] using he⟩
      · intro q hq k hk
        rcases List.mem_cons.mp hq with hqv | hqt
        · subst q
          have hik := Option.some.inj (hp.symm.trans hk)
          omega
        · have hjk := hmin q hqt k hk
          omega

theorem scan_correct (position : α → Option Nat) (xs : List α) :
    Minimum position xs (scan position xs).1 := by
  induction xs with
  | nil => simp [scan,Minimum]
  | cons v vs ih => exact cons_minimum position v vs _ ih

theorem scan_charge (position : α → Option Nat) (xs : List α) : (scan position xs).2 = 4*xs.length := by
  induction xs with
  | nil => rfl
  | cons v vs ih => simp only [scan,ih,List.length_cons]; omega

theorem minimum_unique (position : α → Option Nat) (xs : List α) (a b : Option Nat)
    (ha : Minimum position xs a) (hb : Minimum position xs b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      obtain ⟨⟨v,hv,he⟩,_⟩ := hb
      rw [ha v hv] at he
      cases he
  | some i =>
    cases b with
    | none =>
      obtain ⟨⟨v,hv,he⟩,_⟩ := ha
      rw [hb v hv] at he
      cases he
    | some j =>
      obtain ⟨⟨v,hv,he⟩,hminA⟩ := ha
      obtain ⟨⟨w,hw,hf⟩,hminB⟩ := hb
      have hij := hminA w hw j hf
      have hji := hminB v hv i he
      congr 1
      omega

end DynamicLexBFS.PositionMinimum
