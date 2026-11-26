module
public import TreeBagCompare

@[expose] public section

/-! Finite supplied map entries are indexed by the checker. Its key-bag
test rejects duplicate, missing, and extraneous entries. Option-valued
entries retain the distinction between a present None and absence. -/
namespace DynamicLexBFS.RawMapCheck
variable {α β : Type} [DecidableEq α]

abbrev Index (α β : Type) := α → Option β

def put (M : Index α β) (v : α) (b : β) : Index α β :=
  fun w => if w=v then some b else M w

def install (M : Index α β) : List (α × β) → Index α β × Nat
  | [] => (M,1)
  | (v,b)::rows =>
      let tail := install (put M v b) rows
      (tail.1,tail.2+3)

def build (rows : List (α × β)) : Index α β × Nat :=
  install (fun _ => none) rows

def agrees [DecidableEq β] (expected observed : Index α β) : List α → Bool × Nat
  | [] => (true,1)
  | v::vs =>
      if observed v=expected v then
        let tail := agrees expected observed vs
        (tail.1,tail.2+4)
      else (false,3)

def check [DecidableEq β] (domain : List α) (expected : Index α β)
    (rows : List (α × β)) : Bool × Nat :=
  let observed := build rows
  let keys := rows.map Prod.fst
  let bag := TreeBagCompare.checkBag keys domain
  let values := agrees expected observed.1 domain
  (bag.1 && values.1,observed.2+rows.length+1+bag.2+values.2+1)

theorem install_charge (M : Index α β) (rows : List (α × β)) :
    (install M rows).2=3*rows.length+1 := by
  induction rows generalizing M with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨v,b⟩
    change (install (put M v b) rows).2+3 = _
    rw [ih]
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]

theorem install_append (M : Index α β) (A B : List (α × β)) :
    (install M (A++B)).1=(install (install M A).1 B).1 := by
  induction A generalizing M with
  | nil => rfl
  | cons row A ih =>
    rcases row with ⟨v,b⟩
    exact ih (put M v b)

theorem install_outside (M : Index α β) (rows : List (α × β))
    (v : α) (hv : v ∉ rows.map Prod.fst) : (install M rows).1 v=M v := by
  induction rows generalizing M with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨w,b⟩
    have hn : v ≠ w := by
      intro h
      apply hv
      simp [h]
    have ht : v ∉ rows.map Prod.fst := by
      intro h
      apply hv
      simp only [List.map_cons,List.mem_cons]
      exact Or.inr h
    change (install (put M w b) rows).1 v = _
    rw [ih _ ht]
    exact ite_eq_right hn

theorem install_absent (M : Index α β) (rows : List (α × β)) (v : α) :
    (install M rows).1 v=none ↔ M v=none ∧ v ∉ rows.map Prod.fst := by
  induction rows generalizing M with
  | nil => simp [install]
  | cons row rows ih =>
    rcases row with ⟨w,b⟩
    change (install (put M w b) rows).1 v=none ↔ _
    rw [ih]
    by_cases he : v=w
    · subst v
      simp [put]
    · simp [put,he]

theorem build_domain (rows : List (α × β)) (v : α) :
    (build rows).1 v=none ↔ v ∉ rows.map Prod.fst := by
  simpa only [build,true_and] using install_absent (fun _ => none) rows v

variable [DecidableEq β]

omit [DecidableEq α] in
theorem agrees_correct (expected observed : Index α β) (domain : List α) :
    (agrees expected observed domain).1=true ↔
      ∀ v ∈ domain, observed v=expected v := by
  induction domain with
  | nil => simp [agrees]
  | cons v vs ih =>
    by_cases he : observed v=expected v
    · simp only [agrees,ite_eq_left he,ih,List.mem_cons]
      constructor
      · intro ht w hw
        rcases hw with rfl | hw
        · exact he
        · exact ht w hw
      · intro ht w hw
        exact ht w (Or.inr hw)
    · simp only [agrees,ite_eq_right he,Bool.false_eq_true,false_iff]
      intro ht
      exact he (ht v List.mem_cons_self)

omit [DecidableEq α] in
theorem agrees_charge (expected observed : Index α β) (domain : List α) :
    (agrees expected observed domain).2 ≤ 4*domain.length+1 := by
  induction domain with
  | nil => exact Nat.le_refl 1
  | cons v vs ih =>
    by_cases he : observed v=expected v
    · simp only [agrees,ite_eq_left he,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
    · simp only [agrees,ite_eq_right he,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega

theorem check_correct (domain : List α) (expected : Index α β)
    (rows : List (α × β)) :
    (check domain expected rows).1=true ↔
      domain.Perm (rows.map Prod.fst) ∧
      ∀ v ∈ domain, (build rows).1 v=expected v := by
  change ((TreeBagCompare.checkBag (rows.map Prod.fst) domain).1 &&
    (agrees expected (build rows).1 domain).1) = true ↔ _
  rw [Bool.and_eq_true,TreeBagCompare.checkBag_correct,agrees_correct]

theorem check_charge (domain : List α) (expected : Index α β)
    (rows : List (α × β)) :
    (check domain expected rows).2 ≤ 8*rows.length+10*domain.length+9 := by
  have hb := install_charge (fun _ => none) rows
  have hk := TreeBagCompare.checkBag_charge (rows.map Prod.fst) domain
  have hv := agrees_charge expected (build rows).1 domain
  change (build rows).2+rows.length+1+
    (TreeBagCompare.checkBag (rows.map Prod.fst) domain).2+
    (agrees expected (build rows).1 domain).2+1 ≤ _
  simp only [List.length_map] at hk
  change (build rows).2=3*rows.length+1 at hb
  rw [hb]
  omega

theorem checked_keys (domain : List α) (expected : Index α β)
    (rows : List (α × β)) (hn : domain.Nodup)
    (hy : (check domain expected rows).1=true) :
    (rows.map Prod.fst).Nodup ∧
      (∀ v, (build rows).1 v=none ↔ v ∉ domain) := by
  have hp := (check_correct domain expected rows).mp hy
  exact ⟨hp.1.nodup hn,fun v => by rw [build_domain,hp.1.mem_iff]⟩

theorem checked_ext (domain : List α) (expected : Index α β)
    (rows : List (α × β))
    (hout : ∀ v, v ∉ domain → expected v=none)
    (hy : (check domain expected rows).1=true) : (build rows).1=expected := by
  have hp := (check_correct domain expected rows).mp hy
  funext v
  by_cases hv : v ∈ domain
  · exact hp.2 v hv
  · have hn : v ∉ rows.map Prod.fst := fun hm => hv (hp.1.mem_iff.mpr hm)
    rw [← build_domain] at hn
    rw [hn,hout v hv]

end DynamicLexBFS.RawMapCheck
