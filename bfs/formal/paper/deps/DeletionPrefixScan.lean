module
public import ParentPrefixEdit

@[expose] public section

/-! The deletion pre-step's incoming-neighbor scan, with its self-loop,
presence, prefix and least-rank checks. Its absence result at an actual
deleted first parent follows from the old stored state, not a supplied
condition that the scan has no eligible neighbors. -/
namespace DynamicLexBFS.DeletionPrefixScan
open Completion
variable {α : Type} [DecidableEq α]

def choose (position : PositionStore.Store α) (T : Nat) (y : α) (best : Option α) (p : α) : Option α :=
  if p = y then best else
  match position p with
  | none => best
  | some i =>
    if i ≤ T then
      match best with
      | none => some p
      | some b => if i < (position b).getD 0 then some p else best
    else best

def scan (position : PositionStore.Store α) (T : Nat) (y : α) : List α → Option α → Option α × Nat
  | [], best => (best,0)
  | p :: ps, best =>
    let rest := scan position T y ps (choose position T y best p)
    (rest.1,rest.2+10)

theorem scan_charge (position : PositionStore.Store α) (T : Nat) (y : α) (xs : List α) (best : Option α) :
    (scan position T y xs best).2 = 10*xs.length := by
  induction xs generalizing best with
  | nil => rfl
  | cons p ps ih => simp only [scan,ih,List.length_cons]; omega

theorem choose_none (position : PositionStore.Store α) (T : Nat) (y p : α)
    (hf : PrefixVisited.prefixFlag position T p = false) : choose position T y none p = none := by
  by_cases hpy : p = y
  · simp only [choose,ite_eq_left hpy]
  · cases hp : position p with
    | none => simp only [choose,ite_eq_right hpy,hp]
    | some i =>
      have hi : ¬ i ≤ T := by simpa only [PrefixVisited.prefixFlag,hp,decide_eq_false_iff_not] using hf
      simp only [choose,ite_eq_right hpy,hp,ite_eq_right hi]

theorem scan_none (position : PositionStore.Store α) (T : Nat) (y : α) (xs : List α)
    (hf : ∀ p ∈ xs, PrefixVisited.prefixFlag position T p = false) :
    (scan position T y xs none).1 = none := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have hc := choose_none position T y p (hf p (by simp))
    have ht := ih (fun q hq => hf q (List.mem_cons_of_mem _ hq))
    simpa only [scan,hc] using ht

theorem actual_ineligible (E : α → α → Bool) (r x y : α) (V pre post : List α)
    (state : AuxCore.State α) (neighbors : List α)
    (hm : AuxCore.Model E r V (pre ++ x :: post) state) (hp : state.values.parent y = some x)
    (hn : ∀ p, p ∈ neighbors ↔ Dynamic.update false E x y p y = true) :
    ∀ p ∈ neighbors, PrefixVisited.prefixFlag state.base.core.globalOrder.position (pre.length+1) p = false := by
  let kept := pre ++ [x]
  have hold : AuxCore.Model E r V (kept ++ post) state := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hm
  have hfirst : ParentState.first E r (kept ++ post) y = some x :=
    (congrFun (SelectiveParentView.parent_total E r V (kept ++ post) state hold) y).symm.trans hp
  have hx : x ∉ pre := by
    intro hx
    exact (List.nodup_append.mp hm.core.core.rooted.2.1).2.2 x hx x (by simp) rfl
  have hy : y ≠ r := by intro he; simp [ParentState.first,he] at hfirst
  have hnone := ParentPrefixEdit.delete_no_prefix_pred E r x y pre post hx hy hfirst
  have hseen := PrefixVisited.prefix_seen state.base.core.globalOrder.position (kept ++ post) kept.length
    hold.core.core.globalOrder.2.1 hold.core.core.rooted.2.1
  intro p hmem
  have he := (hn p).mp hmem
  have hnot : p ∉ kept := by
    intro hk
    rw [hnone p hk] at he
    cases he
  have hh : PrefixVisited.prefixFlag state.base.core.globalOrder.position kept.length p = false := by
    cases hf : PrefixVisited.prefixFlag state.base.core.globalOrder.position kept.length p with
    | false => rfl
    | true =>
      have hk := (hseen p).mp hf
      rw [List.take_left] at hk
      exact False.elim (hnot hk)
  simpa only [kept,List.length_append,List.length_singleton] using hh

theorem actual_scan (E : α → α → Bool) (r x y : α) (V pre post : List α)
    (state : AuxCore.State α) (neighbors : List α)
    (hm : AuxCore.Model E r V (pre ++ x :: post) state) (hp : state.values.parent y = some x)
    (hn : ∀ p, p ∈ neighbors ↔ Dynamic.update false E x y p y = true) :
    (scan state.base.core.globalOrder.position (pre.length+1) y neighbors none).1 = none ∧
      (scan state.base.core.globalOrder.position (pre.length+1) y neighbors none).2 = 10*neighbors.length :=
  ⟨scan_none _ _ _ _ (actual_ineligible E r x y V pre post state neighbors hm hp hn),
    scan_charge _ _ _ _ _⟩

end DynamicLexBFS.DeletionPrefixScan
