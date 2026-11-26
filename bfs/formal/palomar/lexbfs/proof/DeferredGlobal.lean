module
public import CleanupPositionJoin

@[expose] public section

/-! Replace the selected-order links and write new positions while retaining
old positions of vertices not selected again. Cleanup will clear those entries.
The program never copies the old position store. -/
namespace DynamicLexBFS.DeferredGlobal
variable {α : Type} [DecidableEq α]

def withPosition (state : GlobalOrder.State α) (position : PositionStore.Store α) : GlobalOrder.State α :=
  ⟨state.links,position,state.count⟩

def replace (state : GlobalOrder.State α) (pivot : α) (newSuffix : List α) : GlobalOrder.State α × Nat :=
  let T := (state.position pivot).getD 0
  let linked := OrderLinks.replace state.links pivot newSuffix
  let written := PositionStore.writeFrom state.position (T+1) newSuffix
  let count := newSuffix.length
  (⟨linked.1,written.1,T+count⟩,linked.2+written.2+count+6)

theorem restore (state : GlobalOrder.State α) (pivot : α) (oldSuffix newSuffix : List α) :
    withPosition (replace state pivot newSuffix).1
      (GlobalOrder.replace state pivot oldSuffix newSuffix).1.position =
        (GlobalOrder.replace state pivot oldSuffix newSuffix).1 := rfl

theorem position (state : GlobalOrder.State α) (pivot : α) (newSuffix : List α) :
    (replace state pivot newSuffix).1.position =
      (PositionStore.writeFrom state.position ((state.position pivot).getD 0+1) newSuffix).1 := rfl

theorem charge_save (state : GlobalOrder.State α) (pivot : α) (oldSuffix newSuffix : List α) :
    (replace state pivot newSuffix).2+2*oldSuffix.length =
      (GlobalOrder.replace state pivot oldSuffix newSuffix).2 := by
  simp only [replace,GlobalOrder.replace,PositionStore.replace,
    PositionStore.write_charge,PositionStore.clear_charge]
  omega

end DynamicLexBFS.DeferredGlobal
