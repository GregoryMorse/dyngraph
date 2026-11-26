module
public import VirtualHeadDelete

@[expose] public section

/-! Dispatch the concrete head edit before replacement of the old index.
Its projected state is the head consumed by the verified selective update. -/
namespace DynamicLexBFS.VirtualHeadProgram
variable {α : Type} [DecidableEq α]

def run (ins : Bool) (r : α) (position : PositionStore.Store α) (tree : VirtualTree.State α)
    (x y : α) (pred : α → List α) : VirtualTree.State α × Nat :=
  if ins then VirtualHeadInsert.run r position tree x y else VirtualHeadDelete.run r position tree x y (pred y)

theorem correct_cost (ins : Bool) (E : α → α → Bool) (r x y : α) (V pre post : List α)
    (state : AuxCore.State α) (tree : VirtualTree.State α) (pred : α → List α)
    (hm : AuxCore.Model E r V (pre ++ x :: post) state) (ht : VirtualTree.Model r tree)
    (hf : VirtualTree.fields r tree = state.values) (hy : y ∉ pre ++ [x])
    (he : ∀ p, p ∈ pred y ↔ Dynamic.update ins E x y p y = true) :
    VirtualTree.Model r (run ins r state.base.core.globalOrder.position tree x y pred).1 ∧
      VirtualTree.fields r (run ins r state.base.core.globalOrder.position tree x y pred).1 =
        (HeadProgram.run ins state x y pred).1 ∧
      (run ins r state.base.core.globalOrder.position tree x y pred).2 ≤ 10*(pred y).length+42 := by
  cases ins with
  | false =>
    have hc := VirtualHeadDelete.correct_cost E r x y V pre post state tree (pred y) hm ht hf he
    refine ⟨hc.1,hc.2.1,?_⟩
    have hcost := hc.2.2
    change (VirtualHeadDelete.run r state.base.core.globalOrder.position tree x y (pred y)).2 ≤ _
    omega
  | true =>
    have hc := VirtualHeadInsert.correct_cost E r x y V pre post state tree hm ht hf hy
    refine ⟨hc.1,hc.2.1,?_⟩
    have hcost := hc.2.2
    change (VirtualHeadInsert.run r state.base.core.globalOrder.position tree x y).2 ≤ _
    omega

end DynamicLexBFS.VirtualHeadProgram
