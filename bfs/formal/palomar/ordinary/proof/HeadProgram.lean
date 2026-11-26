module
public import FirstHitCut

@[expose] public section

/-! Select the actual insertion or deletion head operation. Its initial
invariants are derived from the old stored state and a valid computed new
order. No parent map for the new order is supplied as program input. -/
namespace DynamicLexBFS.HeadProgram
open Completion ActualDistances
variable {α : Type} [DecidableEq α]

def run (ins : Bool) (state : AuxCore.State α) (x y : α) (pred : α → List α) : AuxFields.State α × Nat :=
  if ins then HeadFields.insert state x y else HeadFields.delete state x y (pred y)

theorem frame (ins : Bool) (state : AuxCore.State α) (x y v : α) (pred : α → List α) (hv : v ≠ y) :
    (run ins state x y pred).1.parent v = state.values.parent v ∧
      (run ins state x y pred).1.level v = state.values.level v := by
  cases ins with
  | false => exact HeadFields.delete_frame state x y v (pred y) hv
  | true => exact HeadFields.insert_frame state x y v hv

theorem correct_cost (ins : Bool) (E : α → α → Bool) (r x y : α) (V pre post : List α)
    (state : AuxCore.State α) (pred : α → List α) (hm : AuxCore.Model E r V (pre ++ x :: post) state)
    (hy : y ∉ pre ++ [x]) (ha : E x y = !ins)
    (hpred : ∀ p, p ∈ pred y ↔ Dynamic.update ins E x y p y = true) :
    HeadFields.view state.base.core.globalOrder.position (pre.length+1) (run ins state x y pred).1 =
      ParentState.first (Dynamic.update ins E x y) r (pre ++ [x]) ∧
      (run ins state x y pred).2 ≤ 10*(pred y).length+12 := by
  cases ins with
  | false =>
    have hc := HeadDelete.correct_cost E r x y V pre post state (pred y) hm hy ha hpred
    exact ⟨hc.1,by have h := hc.2; change (HeadFields.delete state x y (pred y)).2 ≤ _; omega⟩
  | true =>
    have hc := HeadInsert.correct_cost E r x y V pre post state hm hy ha
    exact ⟨hc.1,by have h := hc.2; change (HeadFields.insert state x y).2 ≤ _; omega⟩

theorem ready (ins : Bool) (E : α → α → Bool) (r x y : α) (V pre post tail : List α)
    (state : AuxCore.State α) (pred : α → List α) (d : α → Nat)
    (hm : AuxCore.Model E r V (pre ++ x :: post) state)
    (hy : y ∉ pre ++ [x]) (ha : E x y = !ins) (hr : r ∈ V) (hn : V.Nodup)
    (hpred : ∀ p, p ∈ pred y ↔ Dynamic.update ins E x y p y = true)
    (ho : RootedOrder (Dynamic.update ins E x y) r V ((pre ++ [x]) ++ tail))
    (hd : ShortestOn (Dynamic.update ins E x y) r ((pre ++ [x]) ++ tail) d) :
    SettledLevels.Ready r
      (HeadFields.view state.base.core.globalOrder.position (pre.length+1) (run ins state x y pred).1)
      (run ins state x y pred).1 d := by
  cases ins with
  | false => exact SettledLevels.delete_ready E r x y V pre post tail state (pred y) d hm hy ha hr hn hpred ho hd
  | true => exact SettledLevels.insert_ready E r x y V pre post tail state d hm hy ha hr hn ho hd

theorem outside (ins : Bool) (E : α → α → Bool) (r x y v : α) (V pre post tail : List α)
    (state : AuxCore.State α) (pred : α → List α)
    (hm : AuxCore.Model E r V (pre ++ x :: post) state) (ha : E x y = !ins)
    (ho : RootedOrder (Dynamic.update ins E x y) r V ((pre ++ [x]) ++ tail))
    (hold : v ∉ pre ++ x :: post) (hnew : v ∉ (pre ++ [x]) ++ tail) :
    (run ins state x y pred).1.parent v = none ∧ (run ins state x y pred).1.level v = none := by
  have hvy : v ≠ y := by
    intro he
    subst v
    cases ins with
    | false =>
      have hx : Completion.Reachable E r x := (hm.core.core.rooted.2.2.1 x).mpr (by simp)
      exact hold ((hm.core.core.rooted.2.2.1 y).mp (.step hx ha))
    | true =>
      have hx : Completion.Reachable (Dynamic.update true E x y) r x := (ho.2.2.1 x).mpr (by simp)
      have hxy : Dynamic.update true E x y x y = true := by simp [Dynamic.update,Dynamic.changed]
      exact hnew ((ho.2.2.1 y).mp (.step hx hxy))
  have hf := frame ins state x y v pred hvy
  obtain ⟨d,_,hvalues⟩ := hm.values
  exact ⟨hf.1.trans (by simpa only [ite_eq_right hold] using hvalues.1 v),
    hf.2.trans (by simpa only [ite_eq_right hold] using hvalues.2 v)⟩

end DynamicLexBFS.HeadProgram
