module

public import LNF.Irreducible.BackendReexec
public import LNF.Reducible.DfsInsertionStack
public import LNF.Reducible.DfsDeletionStack
import LNF.Reducible.DfsDeletionVP
import LNF.Reducible.DfsInsertionAdequacy

public section

/-! L10 (paper claims `irred:lem:reexec`, `irred:inline:backend_window`), (E1) on the explicit stack:
*at realization the parent is the currently visited (deepest open) vertex of the explicit stack*.

The machines `DfsIns.stepTask` / `DfsDel.stepTask` are the explicit traversal stacks.  A visited vertex
`u` is *open* while its `loop`/`exit` frames are on the stack; the deepest open vertex of a stack is the
vertex of its first `loop`/`exit` frame (`openTop`).  We show:

* insertion: a machine step changes the parent map only (a) by an adoption `setPar par v u` at a graph
  loop frame whose vertex `u` is the deepest open vertex and whose entered child is the adopted `v`
  (the new top task is `enter v`, directly above `u`'s loop frame), or (b) by the clearing of a graph
  frame's children at the entry of `u`, which is then the deepest open vertex;
* deletion: the child entered from a loop frame `u` has parent `u` in the entered state -- by the live
  tree (a tree frame) or by the pull (a graph frame) -- and `u` is the deepest open vertex when it is
  entered. -/

set_option autoImplicit false

namespace LNF.Irreducible

open LNF.Reducible

universe u

variable {W : Type u} [DecidableEq W]

/-! ### Insertion machine -/

section Ins
open LNF.Reducible.DfsIns

/-- the deepest open vertex of an explicit stack: the vertex of its first loop/exit frame -/
def openTopI : List (DfsIns.Task W) → Option W
  | [] => none
  | Task.enter _ _ :: S => openTopI S
  | Task.loop _ u _ _ :: _ => some u
  | Task.exit u :: _ => some u

theorem e1_ins_stack (c : Cfg W) (S : List (DfsIns.Task W)) (p : PState W) :
    (stepTask c S p).2.par = p.par ∨
    (∃ n u v vs S0, S = Task.loop n u true (v :: vs) :: S0 ∧ openTopI S = some u ∧
        (stepTask c S p).1 = Task.enter n v :: Task.loop n u true vs :: S0 ∧
        (stepTask c S p).2.par = setPar p.par v u) ∨
    (∃ n u S0, S = Task.enter (n + 1) u :: S0 ∧ openTopI (stepTask c S p).1 = some u ∧
        (stepTask c S p).2.par = clearKids c.root p.par u) := by
  rcases S with _ | ⟨t, S0⟩
  · left; rfl
  · rcases t with ⟨_ | n, u⟩ | ⟨n, u, g, kids⟩ | u
    · left; rfl
    · by_cases hg : u ∈ (enterStep c.t u p.s).gs
      · right; right
        refine ⟨n, u, S0, rfl, ?_, ?_⟩
        · simp [stepTask, hg, openTopI]
        · simp [stepTask, hg]
      · left
        simp [stepTask, hg]
    · cases kids with
      | nil => left; simp [stepTask]
      | cons v vs =>
        cases g with
        | false =>
          left
          simp only [stepTask, Bool.false_eq_true, ite_false]
          split <;> rfl
        | true =>
          by_cases hc : (overlap c p.s v && !subsetCi c p.s v && decide (v ∉ p.s.vis)) = true
          · right; left
            refine ⟨n, u, v, vs, S0, rfl, rfl, ?_, ?_⟩
            · simp only [stepTask, ite_true]; rw [if_pos hc]
            · simp only [stepTask, ite_true]; rw [if_pos hc]; rfl
          · left
            simp only [stepTask, ite_true]
            rw [if_neg hc]
    · left; rfl

/-- **(E1, insertion) realization of an adoption.**  The adopted vertex is re-hung under the frame
vertex, which is the deepest open vertex of the stack, and the entered child sits directly above it. -/
theorem e1_ins_adopt_parent (c : Cfg W) (n : Nat) (u v : W) (vs : List W) (S : List (DfsIns.Task W))
    (p : PState W)
    (hc : (overlap c p.s v && !subsetCi c p.s v && decide (v ∉ p.s.vis)) = true) :
    openTopI (Task.loop n u true (v :: vs) :: S) = some u ∧
    stepTask c (Task.loop n u true (v :: vs) :: S) p =
      (Task.enter n v :: Task.loop n u true vs :: S, pullS p u v) ∧
    (pullS p u v).par v = some u := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [stepTask, ite_true]; rw [if_pos hc]
  · show setPar p.par v u v = some u
    simp [setPar]

end Ins

/-! ### Deletion machine -/

section Del
open LNF.Reducible.DfsDel

/-- the deepest open vertex of an explicit stack -/
def openTopD : List (DfsDel.Task W) → Option W
  | [] => none
  | Task.enter _ _ :: S => openTopD S
  | Task.loop _ u _ _ _ :: _ => some u
  | Task.post _ u _ _ _ _ :: _ => some u
  | Task.exit u :: _ => some u

/-- **(E1, deletion) realization.**  A loop frame `u` enters a child `v`: `u` is the deepest open
vertex, the child frame sits directly above it, and in the entered state the parent of `v` is `u` --
by the live tree in a tree frame (the tree being well formed), by the pull in a graph frame. -/
theorem e1_del_enter (c : Cfg W) (n : Nat) (u : W) (g : Bool) (k i : Nat) (S : List (DfsDel.Task W))
    (s : DS W) (v : W) (hv : (frameKids c g u s)[i]? = some v) (hok : childOK s g v = true)
    (hu : u ≠ c.root) (hT : g = false → TWF c s.tr) :
    openTopD (Task.loop n u g (k + 1) i :: S) = some u ∧
    stepTask c (Task.loop n u g (k + 1) i :: S) s =
      (Task.enter n v :: Task.post n u g k (i + 1) v :: S, childPre c g u v s) ∧
    (childPre c g u v s).tr.pred v = some u := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [stepTask, hv, hok, if_true]
  · cases g with
    | true => exact pullD_pred_self c u v s hu
    | false =>
      have hm : v ∈ kidsOf c s.tr u := by
        have : v ∈ frameKids c false u s := List.mem_of_getElem? hv
        simpa [frameKids] using this
      simpa [childPre] using (hT rfl).pred u v hm

end Del

end LNF.Irreducible
