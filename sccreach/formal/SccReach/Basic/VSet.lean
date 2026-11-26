module

/-! Finite vertex sets over `Fin n`, represented as predicates (R11).

The plan proposed `Nat` bitmasks; proofs about the algorithms use set-builder comprehensions
throughout, so sets are predicates and a computable closure on `Bool` matrices (Offline) gives kernel evaluation. -/

namespace SccReach

public section

/-- A set of vertices of the universe `Fin n`. -/
@[expose] def VSet (n : Nat) : Type := Fin n → Prop

namespace VSet

variable {n : Nat}

@[expose] def Mem (A : VSet n) (v : Fin n) : Prop := A v
@[expose] def empty : VSet n := fun _ => False
@[expose] def univ : VSet n := fun _ => True
@[expose] def singleton (v : Fin n) : VSet n := fun w => w = v
@[expose] def union (A B : VSet n) : VSet n := fun v => A v ∨ B v
@[expose] def inter (A B : VSet n) : VSet n := fun v => A v ∧ B v
@[expose] def sdiff (A B : VSet n) : VSet n := fun v => A v ∧ ¬ B v
@[expose] def Subset (A B : VSet n) : Prop := ∀ v, A v → B v

instance : Membership (Fin n) (VSet n) := ⟨fun A v => Mem A v⟩
instance : EmptyCollection (VSet n) := ⟨empty⟩
instance : Singleton (Fin n) (VSet n) := ⟨singleton⟩
instance : Union (VSet n) := ⟨union⟩
instance : Inter (VSet n) := ⟨inter⟩
instance : SDiff (VSet n) := ⟨sdiff⟩
instance : HasSubset (VSet n) := ⟨Subset⟩

/-- Set-builder notation: the set of vertices satisfying a predicate. -/
@[expose] def ofPred (p : Fin n → Prop) : VSet n := p

@[ext] theorem ext {A B : VSet n} (h : ∀ v, v ∈ A ↔ v ∈ B) : A = B :=
  funext fun v => propext (h v)

@[simp] theorem mem_ofPred {p : Fin n → Prop} {v : Fin n} : v ∈ ofPred p ↔ p v := Iff.rfl
@[simp] theorem mem_empty {v : Fin n} : v ∈ (∅ : VSet n) ↔ False := Iff.rfl
@[simp] theorem mem_univ {v : Fin n} : v ∈ (univ : VSet n) ↔ True := Iff.rfl
@[simp] theorem mem_singleton {v w : Fin n} : v ∈ ({w} : VSet n) ↔ v = w := Iff.rfl
@[simp] theorem mem_union {A B : VSet n} {v : Fin n} : v ∈ A ∪ B ↔ v ∈ A ∨ v ∈ B := Iff.rfl
@[simp] theorem mem_inter {A B : VSet n} {v : Fin n} : v ∈ A ∩ B ↔ v ∈ A ∧ v ∈ B := Iff.rfl
@[simp] theorem mem_sdiff {A B : VSet n} {v : Fin n} : v ∈ A \ B ↔ v ∈ A ∧ v ∉ B := Iff.rfl
theorem subset_def {A B : VSet n} : A ⊆ B ↔ ∀ v, v ∈ A → v ∈ B := Iff.rfl

theorem subset_refl (A : VSet n) : A ⊆ A := fun _ h => h
theorem subset_trans {A B C : VSet n} (h : A ⊆ B) (h' : B ⊆ C) : A ⊆ C := fun v hv => h' v (h v hv)
theorem subset_antisymm {A B : VSet n} (h : A ⊆ B) (h' : B ⊆ A) : A = B :=
  ext fun v => ⟨h v, h' v⟩

/-- The set is empty. -/
@[expose] def IsEmpty (A : VSet n) : Prop := ∀ v, v ∉ A

open Classical

/-- Number of elements of `A` in a list of vertices. -/
@[expose] noncomputable def cnt (A : VSet n) (l : List (Fin n)) : Nat :=
  (l.filter (fun v => decide (v ∈ A))).length

theorem cnt_cons (A : VSet n) (a : Fin n) (l : List (Fin n)) :
    cnt A (a :: l) = cnt A l + (if a ∈ A then 1 else 0) := by
  unfold cnt
  by_cases h : a ∈ A <;> simp [h]

theorem cnt_mono {A B : VSet n} (h : A ⊆ B) (l : List (Fin n)) : cnt A l ≤ cnt B l := by
  induction l with
  | nil => simp [cnt]
  | cons a l ih =>
    rw [cnt_cons, cnt_cons]
    by_cases ha : a ∈ A
    · have hb : a ∈ B := h a ha
      simp [ha, hb]; omega
    · by_cases hb : a ∈ B <;> simp [ha, hb] <;> omega

theorem cnt_lt {A B : VSet n} (h : A ⊆ B) {v : Fin n} (hB : v ∈ B) (hA : v ∉ A) (l : List (Fin n))
    (mem : v ∈ l) : cnt A l < cnt B l := by
  induction l with
  | nil => simp at mem
  | cons a l ih =>
    rw [cnt_cons, cnt_cons]
    rcases List.mem_cons.mp mem with rfl | hl
    · have := cnt_mono h l
      simp [hA, hB]; omega
    · have := ih hl
      by_cases ha : a ∈ A
      · have hb : a ∈ B := h a ha
        simp [ha, hb]; omega
      · by_cases hb : a ∈ B <;> simp [ha, hb] <;> omega

/-- Cardinality, counted over the universe. -/
@[expose] noncomputable def card (A : VSet n) : Nat := cnt A (List.finRange n)

theorem card_mono {A B : VSet n} (h : A ⊆ B) : card A ≤ card B := cnt_mono h _

theorem card_lt_of_ssubset {A B : VSet n} (h : A ⊆ B) {v : Fin n} (hB : v ∈ B) (hA : v ∉ A) :
    card A < card B := cnt_lt h hB hA _ (List.mem_finRange v)

theorem card_le (A : VSet n) : card A ≤ n := by
  unfold card cnt
  calc _ ≤ (List.finRange n).length := List.length_filter_le _ _
    _ = n := List.length_finRange

end VSet

end

end SccReach
