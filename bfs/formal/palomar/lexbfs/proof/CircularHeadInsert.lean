module
public import CircularHeadTests
public import VirtualHeadInsert

@[expose] public section

/-! Circular insertion head correction executes preparation and reparenting
before the suffix pass, under the completed old-state invariant. -/
namespace DynamicLexBFS.CircularHeadInsert
variable {α : Type} [DecidableEq α]

def run (r : α) (position : PositionStore.Store α) (tree : CircularTree.State α) (x y : α) :
    CircularTree.State α × Nat :=
  let T := (position x).getD 0
  if CircularHeadTests.insertTest r position T tree y then
    let changed := CircularTreeReparent.reparent r tree x y
    (changed.1,changed.2+6)
  else (tree,6)

theorem refines (E : α → α → Bool) (r x y : α) (V pre post : List α)
    (state : AuxCore.State α) (tree : CircularTree.State α) (reference : VirtualTree.State α)
    (hm : AuxCore.Model E r V (pre ++ x :: post) state) (ht : VirtualTree.Model r reference)
    (hy : y ∉ pre ++ [x])
    (hr : CircularTree.Related r tree reference) :
    CircularTree.Related r (run r state.base.core.globalOrder.position tree x y).1
      (VirtualHeadInsert.run r state.base.core.globalOrder.position reference x y).1 ∧
      (run r state.base.core.globalOrder.position tree x y).2 ≤
        4*(VirtualHeadInsert.run r state.base.core.globalOrder.position reference x y).2 := by
  have heq := CircularHeadTests.insert_eq r state.base.core.globalOrder.position
    ((state.base.core.globalOrder.position x).getD 0) tree reference y hr
  by_cases htest : VirtualHeadTests.insertTest r state.base.core.globalOrder.position
      ((state.base.core.globalOrder.position x).getD 0) reference y = true
  · have hroot := HeadFields.root_in_cut E r x V pre post hm.core.core.rooted
    have hyr : y ≠ r := fun he => hy (he ▸ hroot)
    have hc := CircularTreeReparent.reparent_refines r tree reference x y hr ht hyr
    simp only [run,VirtualHeadInsert.run,heq,ite_eq_left htest]
    refine ⟨hc.1,?_⟩
    have hb := hc.2
    omega
  · simp only [run,VirtualHeadInsert.run,heq,ite_eq_right htest]
    exact ⟨hr,by decide⟩

end DynamicLexBFS.CircularHeadInsert
