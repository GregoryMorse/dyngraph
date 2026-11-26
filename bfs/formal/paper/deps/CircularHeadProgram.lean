module
public import CircularHeadDelete
public import VirtualHeadProgram

@[expose] public section

/-! Dispatch circular head correction using the old maintained positions. -/
namespace DynamicLexBFS.CircularHeadProgram
variable {α : Type} [DecidableEq α]

def run (ins : Bool) (r : α) (position : PositionStore.Store α) (tree : CircularTree.State α)
    (x y : α) (pred : α → List α) : CircularTree.State α × Nat :=
  if ins then CircularHeadInsert.run r position tree x y else CircularHeadDelete.run r position tree x y (pred y)

theorem refines (ins : Bool) (E : α → α → Bool) (r x y : α) (V pre post : List α)
    (state : AuxCore.State α) (tree : CircularTree.State α) (reference : VirtualTree.State α)
    (pred : α → List α)
    (hm : AuxCore.Model E r V (pre ++ x :: post) state) (ht : VirtualTree.Model r reference)
    (hf : VirtualTree.fields r reference = state.values) (hy : y ∉ pre ++ [x])
    (he : ∀ p, p ∈ pred y ↔ Dynamic.update ins E x y p y = true)
    (hr : CircularTree.Related r tree reference) :
    CircularTree.Related r (run ins r state.base.core.globalOrder.position tree x y pred).1
      (VirtualHeadProgram.run ins r state.base.core.globalOrder.position reference x y pred).1 ∧
      (run ins r state.base.core.globalOrder.position tree x y pred).2 ≤
        4*(VirtualHeadProgram.run ins r state.base.core.globalOrder.position reference x y pred).2 := by
  cases ins with
  | false => exact CircularHeadDelete.refines E r x y V pre post state tree reference (pred y) hm ht hf he hr
  | true => exact CircularHeadInsert.refines E r x y V pre post state tree reference hm ht hy hr

end DynamicLexBFS.CircularHeadProgram
