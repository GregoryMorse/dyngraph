module
public import TreeBagCompare

@[expose] public section

namespace DynamicLexBFS.TreeCompare
open History
variable {α : Type} [DecidableEq α]

def orderedEq : List α → List α → Bool × Nat
  | [],[] => (true,1)
  | v :: vs,w :: ws =>
      let tail := orderedEq vs ws
      (decide (v=w) && tail.1,tail.2+3)
  | _,_ => (false,1)

theorem orderedEq_correct (C D : List α) : (orderedEq C D).1 = true ↔ C=D := by
  induction C generalizing D with
  | nil => cases D <;> simp [orderedEq]
  | cons v vs ih =>
    cases D with
    | nil => simp [orderedEq]
    | cons w ws => simp only [orderedEq,Bool.and_eq_true,decide_eq_true_eq,ih,List.cons.injEq]

theorem orderedEq_charge (C D : List α) :
    (orderedEq C D).2 ≤ 3*(C.length+D.length)+1 := by
  induction C generalizing D with
  | nil => cases D <;> simp [orderedEq]
  | cons v vs ih =>
    cases D with
    | nil => simp [orderedEq]
    | cons w ws =>
      have hi := ih ws
      simp only [orderedEq,List.length_cons]
      omega

def kindEq : Kind α → Kind α → Bool
  | .root,.root => true
  | .pop v,.pop w => decide (v=w)
  | .hit v,.hit w => decide (v=w)
  | _,_ => false

theorem kindEq_correct (k j : Kind α) : kindEq k j = true ↔ k=j := by
  cases k <;> cases j <;> simp [kindEq]

def weight : Tree α → Nat
  | .cell C => C.length+1
  | .done _ _ => 1
  | .branch _ _ cache l r => cache.length+1+weight l+weight r

omit [DecidableEq α] in
theorem weight_positive (h : Tree α) : 1 ≤ weight h := by
  cases h <;> simp only [weight] <;> omega

def compare : Tree α → Tree α → Bool × Nat
  | .cell C,.cell D => TreeBagCompare.checkBag D C
  | .done v t,.done w s => (decide (v=w) && decide (t=s),3)
  | .branch k t cache l r,.branch j s other a b =>
      let caches := orderedEq cache other
      let left := compare l a
      let right := compare r b
      (kindEq k j && decide (t=s) && caches.1 && left.1 && right.1,
        caches.2+left.2+right.2+7)
  | _,_ => (false,1)

theorem compare_correct (h other : Tree α) :
    (compare h other).1 = true ↔ Equiv h other := by
  induction h generalizing other with
  | cell C =>
    cases other with
    | cell D =>
      rw [compare,TreeBagCompare.checkBag_correct]
      constructor
      · exact Equiv.cell
      · intro h
        cases h with | cell hp => exact hp
    | done v t => constructor <;> intro h <;> cases h
    | branch k t cache l r => constructor <;> intro h <;> cases h
  | done v t =>
    cases other with
    | cell C => constructor <;> intro h <;> cases h
    | done w s =>
      constructor
      · intro h
        have he : v=w ∧ t=s := by
          simpa only [compare,Bool.and_eq_true,decide_eq_true_eq] using h
        rcases he with ⟨hv,ht⟩
        subst w
        subst s
        exact Equiv.done v t
      · intro h
        cases h
        simp [compare]
    | branch k s cache l r => constructor <;> intro h <;> cases h
  | branch k t cache l r ihl ihr =>
    cases other with
    | cell C => constructor <;> intro h <;> cases h
    | done v s => constructor <;> intro h <;> cases h
    | branch j s other a b =>
      constructor
      · intro h
        have he : ((((k=j ∧ t=s) ∧ cache=other) ∧ Equiv l a) ∧ Equiv r b) := by
          simpa only [compare,Bool.and_eq_true,kindEq_correct,decide_eq_true_eq,
            orderedEq_correct,ihl,ihr] using h
        rcases he with ⟨⟨⟨⟨hk,ht⟩,hc⟩,hl⟩,hr⟩
        subst j
        subst s
        subst other
        exact Equiv.branch hl hr
      · intro h
        cases h with
        | branch hl hr =>
          simp only [compare,Bool.and_eq_true,kindEq_correct,decide_eq_true_eq,
            orderedEq_correct,ihl,ihr]
          exact ⟨⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,hl⟩,hr⟩

theorem compare_charge (h other : Tree α) :
    (compare h other).2 ≤ 8*(weight h+weight other) := by
  induction h generalizing other with
  | cell C =>
    cases other with
    | cell D =>
      have hc := TreeBagCompare.checkBag_charge D C
      change (TreeBagCompare.checkBag D C).2 ≤ 8*((C.length+1)+(D.length+1))
      omega
    | done v t => simp only [compare,weight]; omega
    | branch k t cache l r => simp only [compare,weight]; omega
  | done v t =>
    cases other <;> simp only [compare,weight] <;> omega
  | branch k t cache l r ihl ihr =>
    cases other with
    | cell C => simp only [compare,weight]; omega
    | done v s => simp only [compare,weight]; omega
    | branch j s other a b =>
      have hl := ihl a
      have hr := ihr b
      have hc := orderedEq_charge cache other
      simp only [compare,weight]
      omega

end DynamicLexBFS.TreeCompare
