module
public import History

@[expose] public section

namespace DynamicLexBFS.TreeBagCompare
variable {α : Type} [DecidableEq α]

structure Bag (α : Type) where
  count : α → Nat
  mass : Nat

def Rep (b : Bag α) (L : List α) : Prop :=
  (∀ v, b.count v = L.count v) ∧ b.mass = L.length

def put (counts : α → Nat) (v : α) (n : Nat) : α → Nat :=
  fun w => if w = v then n else counts w

def build : List α → Bag α × Nat
  | [] => (⟨fun _ => 0,0⟩,2)
  | v :: vs =>
      let tail := build vs
      (⟨put tail.1.count v (tail.1.count v+1),tail.1.mass+1⟩,tail.2+4)

def remove (b : Bag α) (v : α) : Bag α :=
  ⟨put b.count v (b.count v-1),b.mass-1⟩

def consume (b : Bag α) : List α → Bool × Nat
  | [] => (decide (b.mass = 0),2)
  | v :: vs =>
      if b.count v = 0 then (false,3) else
        let tail := consume (remove b v) vs
        (tail.1,tail.2+6)

def checkBag (C D : List α) : Bool × Nat :=
  let bag := build C
  let checked := consume bag.1 D
  (checked.1,bag.2+checked.2+1)

theorem build_rep (L : List α) : Rep (build L).1 L := by
  induction L with
  | nil => exact ⟨fun _ => rfl,rfl⟩
  | cons v vs ih =>
    constructor
    · intro w
      by_cases hw : w = v
      · subst w
        simp only [build,put,ite_true,ih.1,List.count_cons_self]
      · simp only [build,put,ite_eq_right hw,ih.1,List.count_cons_of_ne (Ne.symm hw)]
    · simpa only [build,List.length_cons] using congrArg (fun z => z+1) ih.2

theorem build_charge (L : List α) : (build L).2 = 4*L.length+2 := by
  induction L with
  | nil => rfl
  | cons v vs ih =>
    change (build vs).2+4 = _
    rw [ih]
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]

theorem remove_rep (b : Bag α) (L : List α) (v : α)
    (hr : Rep b L) (hv : v ∈ L) : Rep (remove b v) (L.erase v) := by
  constructor
  · intro w
    by_cases hw : w = v
    · subst w
      simp only [remove,put,ite_true,hr.1,List.count_erase_self]
    · simp only [remove,put,ite_eq_right hw,hr.1,List.count_erase_of_ne hw]
  · simp only [remove,hr.2,List.length_erase_of_mem hv]

theorem consume_correct (b : Bag α) (C D : List α) (hr : Rep b C) :
    (consume b D).1 = true ↔ D.Perm C := by
  induction D generalizing b C with
  | nil =>
    constructor
    · intro ha
      have hz : b.mass = 0 := of_decide_eq_true ha
      have he : C = [] := List.length_eq_zero_iff.mp (hr.2.symm.trans hz)
      subst C
      exact .refl _
    · intro hp
      have hz : C.length = 0 := hp.length_eq.symm
      change decide (b.mass = 0) = true
      exact decide_eq_true (hr.2.trans hz)
  | cons v vs ih =>
    by_cases hz : b.count v = 0
    · have hn : v ∉ C := by
        intro hv
        have hpos := List.count_pos_iff.mpr hv
        rw [← hr.1 v,hz] at hpos
        omega
      rw [consume,ite_eq_left hz]
      constructor
      · intro h
        cases h
      · intro hp
        exact False.elim (hn (hp.mem_iff.mp List.mem_cons_self))
    · have hv : v ∈ C := by
        apply List.count_pos_iff.mp
        rw [← hr.1 v]
        omega
      have hi := ih (remove b v) (C.erase v) (remove_rep b C v hr hv)
      rw [consume,ite_eq_right hz]
      change (consume (remove b v) vs).1 = true ↔ (v :: vs).Perm C
      rw [hi]
      constructor
      · intro hp
        exact (hp.cons v).trans (List.perm_cons_erase hv).symm
      · intro hp
        exact (hp.trans (List.perm_cons_erase hv)).cons_inv

theorem consume_charge (b : Bag α) (D : List α) :
    (consume b D).2 ≤ 6*D.length+2 := by
  induction D generalizing b with
  | nil => exact Nat.le_refl 2
  | cons v vs ih =>
    have hi := ih (remove b v)
    by_cases hz : b.count v = 0
    · simp only [consume,ite_eq_left hz,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · simp only [consume,ite_eq_right hz,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega

theorem checkBag_correct (C D : List α) :
    (checkBag C D).1 = true ↔ D.Perm C :=
  consume_correct (build C).1 C D (build_rep C)

theorem checkBag_charge (C D : List α) :
    (checkBag C D).2 ≤ 4*C.length+6*D.length+5 := by
  have hb := build_charge C
  have hc := consume_charge (build C).1 D
  change (build C).2+(consume (build C).1 D).2+1 ≤ _
  rw [hb]
  omega

end DynamicLexBFS.TreeBagCompare
