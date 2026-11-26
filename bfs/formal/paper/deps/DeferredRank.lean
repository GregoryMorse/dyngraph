module
public import DeferredOrder

@[expose] public section

/-! The inverse-rank store is maintained normally; stale direct positions
remain available until the computed bucket cleanup has consumed them. -/
namespace DynamicLexBFS.DeferredRank
variable {α : Type} [DecidableEq α]

def withPosition (state : RankCore.State α) (position : PositionStore.Store α) : RankCore.State α :=
  ⟨DeferredOrder.withPosition state.core position,state.rank⟩

def update (state : RankCore.State α) (hs : StoredExecutable.Supported state.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) : RankCore.Result α :=
  let T := (state.core.globalOrder.position pivot).getD 0
  let changed := DeferredOrder.update state.core hs ins pivot y r succ pred
  let ranked := RankStore.replace state.rank T state.core.globalOrder.count changed.suffix
  ⟨changed.suffix,⟨changed.state,ranked.1⟩,changed.charge+ranked.2+4⟩

theorem suffix_eq (state : RankCore.State α) (hs : StoredExecutable.Supported state.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) :
    (update state hs ins pivot y r succ pred).suffix =
      (RankUpdate.update state hs ins pivot y r succ pred).suffix := rfl

theorem restore (state : RankCore.State α) (hs : StoredExecutable.Supported state.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) :
    withPosition (update state hs ins pivot y r succ pred).state
      (RankUpdate.update state hs ins pivot y r succ pred).state.core.globalOrder.position =
        (RankUpdate.update state hs ins pivot y r succ pred).state := rfl

theorem position (state : RankCore.State α) (hs : StoredExecutable.Supported state.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) :
    (update state hs ins pivot y r succ pred).state.core.globalOrder.position =
      (PositionStore.writeFrom state.core.globalOrder.position ((state.core.globalOrder.position pivot).getD 0+1)
        (update state hs ins pivot y r succ pred).suffix).1 := rfl

theorem charge_save (state : RankCore.State α) (hs : StoredExecutable.Supported state.core.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) :
    (update state hs ins pivot y r succ pred).charge+
      2*(StoredEnumeration.build state.core.globalOrder state.core.machine pivot (state.core.registered+1)).oldSuffix.length =
        (RankUpdate.update state hs ins pivot y r succ pred).charge := by
  have h := DeferredOrder.charge_save state.core hs ins pivot y r succ pred
  simp only [update,RankUpdate.update,DeferredOrder.suffix_eq]
  omega

end DynamicLexBFS.DeferredRank
