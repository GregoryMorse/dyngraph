module
public import DeferredGlobal

@[expose] public section

/-! The stored certificate continuation and global link update run as before.
Only stale vertex-position clearing is deferred to the cleanup stage. -/
namespace DynamicLexBFS.DeferredOrder
variable {α : Type} [DecidableEq α]

def withPosition (state : OrderCore.State α) (position : PositionStore.Store α) : OrderCore.State α :=
  ⟨state.machine,DeferredGlobal.withPosition state.globalOrder position,state.registered⟩

def update (state : OrderCore.State α) (hs : StoredExecutable.Supported state.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) : OrderCore.Result α :=
  let T := (state.globalOrder.position pivot).getD 0
  let gathered := StoredEnumeration.build state.globalOrder state.machine pivot (state.registered+1)
  let changed := StoredExecutable.update state.machine.base state.machine.done T hs gathered.input
    ins pivot y r state.globalOrder.position succ pred state.registered
  let ordered := DeferredGlobal.replace state.globalOrder pivot changed.suffix
  ⟨changed.suffix,⟨changed.state,ordered.1,state.registered⟩,
    gathered.charge+changed.charge+ordered.2+4⟩

theorem suffix_eq (state : OrderCore.State α) (hs : StoredExecutable.Supported state.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) :
    (update state hs ins pivot y r succ pred).suffix =
      (OrderUpdate.update state hs ins pivot y r succ pred).suffix := rfl

theorem restore (state : OrderCore.State α) (hs : StoredExecutable.Supported state.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) :
    withPosition (update state hs ins pivot y r succ pred).state
      (OrderUpdate.update state hs ins pivot y r succ pred).state.globalOrder.position =
        (OrderUpdate.update state hs ins pivot y r succ pred).state := rfl

theorem position (state : OrderCore.State α) (hs : StoredExecutable.Supported state.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) :
    (update state hs ins pivot y r succ pred).state.globalOrder.position =
      (PositionStore.writeFrom state.globalOrder.position ((state.globalOrder.position pivot).getD 0+1)
        (update state hs ins pivot y r succ pred).suffix).1 := rfl

theorem charge_save (state : OrderCore.State α) (hs : StoredExecutable.Supported state.machine.base)
    (ins : Bool) (pivot y r : α) (succ pred : α → List α) :
    (update state hs ins pivot y r succ pred).charge+
      2*(StoredEnumeration.build state.globalOrder state.machine pivot (state.registered+1)).oldSuffix.length =
        (OrderUpdate.update state hs ins pivot y r succ pred).charge := by
  let T := (state.globalOrder.position pivot).getD 0
  let gathered := StoredEnumeration.build state.globalOrder state.machine pivot (state.registered+1)
  let changed := StoredExecutable.update state.machine.base state.machine.done T hs gathered.input
    ins pivot y r state.globalOrder.position succ pred state.registered
  have h := DeferredGlobal.charge_save state.globalOrder pivot gathered.oldSuffix changed.suffix
  change gathered.charge+changed.charge+(DeferredGlobal.replace state.globalOrder pivot changed.suffix).2+4+
      2*gathered.oldSuffix.length =
    gathered.charge+changed.charge+(GlobalOrder.replace state.globalOrder pivot gathered.oldSuffix changed.suffix).2+4
  omega

end DynamicLexBFS.DeferredOrder
