module
public import ArxivBFSBridge

@[expose] public section
set_option autoImplicit false
namespace DynamicLexBFS.ArxivBFSInsertionGuard
open ArxivBFSBridge
variable {α : Type}

structure State (α : Type) where
  level : α → Option Nat
  parent : α → Option α
  index : α → Option Nat

inductive Start where
  | unchanged
  | sweep (level : Nat)
  | missing
  deriving DecidableEq

-- These are the short-circuit reads before the first sweep iteration.
-- This model makes undefined reads explicit and supplies no cost theorem.
def start (state : State α) (x y : α) : Start :=
  match state.level x with
  | none => .unchanged
  | some lx =>
    match state.level y with
    | none => .sweep (lx+1)
    | some ly =>
      if lx+1<ly then .sweep (lx+1) else
      if ly=lx+1 then
        match state.parent y with
        | none => .missing
        | some p =>
          match state.index p,state.index x with
          | some pi,some xi => if xi<pi then .sweep (lx+1) else .unchanged
          | _,_ => .missing
      else .unchanged

theorem new_head (state : State α) (x y : α) (lx : Nat)
    (tail : state.level x=some lx) (head : state.level y=none) :
    start state x y=.sweep (lx+1) := by simp [start,tail,head]

theorem started_level (state : State α) (x y : α) (k : Nat)
    (begins : start state x y=.sweep k) :
    ∃ lx, state.level x=some lx ∧ k=lx+1 ∧
      (state.level y=none ∨ ∃ ly, state.level y=some ly ∧ lx+1≤ly) := by
  cases hx : state.level x with
  | none => simp [start,hx] at begins
  | some lx =>
    cases hy : state.level y with
    | none =>
      have same : lx+1=k := by simpa [start,hx,hy] using begins
      exact ⟨lx,rfl,same.symm,Or.inl rfl⟩
    | some ly =>
      have finish (same : lx+1=k) (bound : lx+1≤ly) :
          ∃ l, state.level x=some l ∧ k=l+1 ∧
            (state.level y=none ∨ ∃ m, state.level y=some m ∧ l+1≤m) :=
        ⟨lx,hx,same.symm,Or.inr ⟨ly,hy,bound⟩⟩
      by_cases shorter : lx+1<ly
      · simpa only [hx,hy] using finish (by simpa [start,hx,hy,shorter] using begins) (by omega)
      · by_cases tie : ly=lx+1
        · cases hp : state.parent y with
          | none => simp [start,hx,hy,tie,hp] at begins
          | some p =>
            cases hi : state.index p with
            | none => simp [start,hx,hy,tie,hp,hi] at begins
            | some pi =>
              cases hj : state.index x with
              | none => simp [start,hx,hy,tie,hp,hi,hj] at begins
              | some xi =>
                by_cases better : xi<pi
                · simpa only [hx,hy] using finish (by simpa [start,hx,hy,tie,hp,hi,hj,better] using begins) (by omega)
                · simp [start,hx,hy,tie,hp,hi,hj,better] at begins
        · simp [start,hx,hy,shorter,tie] at begins

theorem old_expression_agrees (state : State α) (x y : α) (k ly : Nat)
    (begins : start state x y=.sweep k) (oldHead : state.level y=some ly) :
    ∃ lx, state.level x=some lx ∧ k=lx+(if ly≠lx then 1 else 0) := by
  obtain ⟨lx,hx,hk,head⟩:=started_level state x y k begins
  have bound : lx+1≤ly := by
    rcases head with missing|⟨m,hm,hle⟩
    · rw [oldHead] at missing; contradiction
    · have same : m=ly := Option.some.inj (hm.symm.trans oldHead)
      simpa only [same] using hle
  have different : ly≠lx := by omega
  exact ⟨lx,hx,by simpa only [ite_eq_left different] using hk⟩

theorem no_missing [DecidableEq α] (E : α → α → Bool) (r x y : α)
    (order : List α) (parent : α → Option α) (level : α → Nat)
    (valid : ValidView E r order parent level) (state : State α)
    (levels : ∀ v, state.level v=if v∈order then some (level v) else none)
    (parents : state.parent=parent)
    (indices : ∀ v∈order, ∃ i, state.index v=some i) :
    start state x y≠.missing := by
  cases hx : state.level x with
  | none => simp [start,hx]
  | some lx =>
    cases hy : state.level y with
    | none => simp [start,hx,hy]
    | some ly =>
      by_cases shorter : lx+1<ly
      · simp [start,hx,hy,shorter]
      · by_cases tie : ly=lx+1
        · have xmem : x∈order := by
            rw [levels x] at hx
            split at hx <;> simp_all
          have ymem : y∈order := by
            rw [levels y] at hy
            split at hy <;> simp_all
          have hly : level y=ly := by
            rw [levels y,ite_eq_left ymem] at hy
            exact Option.some.inj hy
          have notRoot : y≠r := by
            intro same; subst y
            rw [valid.root_level] at hly
            omega
          obtain ⟨p,hp,_,selected,_⟩:=valid.parents y ymem notRoot
          have storedParent : state.parent y=some p := by rw [parents];exact selected
          obtain ⟨pi,readParent⟩:=indices p hp
          obtain ⟨xi,readTail⟩:=indices x xmem
          simp only [start,hx,hy]
          rw [ite_eq_right shorter,ite_eq_left tie]
          simp only [storedParent,readParent,readTail]
          by_cases better : xi<pi <;> simp [better]
        · simp [start,hx,hy,shorter,tie]

end DynamicLexBFS.ArxivBFSInsertionGuard
