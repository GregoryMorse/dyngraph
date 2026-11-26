module
public import WordHashInteriorRegisterStack
public import WordHashInteriorStackPeak
public import WordHashInteriorStepCost

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashPhysicalStack
open WordHashLookupPacket
open WordHashInteriorUnlinkCost (StackState Instruction SavedField)
open WordHashFlatCaller (Store)

-- The heap below is one shared RAM. The stack is not a second memory or list.
-- The abstract list occurs only in the representation relation and proofs.
structure State (width : Nat) where
  store : Store width
  sp : Word width
  saved : WordHashInteriorUnlink.Saved width
  cursor : Word width

def write {width : Nat} (memory : Word width → Word width) (address value : Word width) : Word width → Word width :=
  fun target=>if target=address then value else memory target

def snapshot {width : Nat} (physical : State width) : StackState width :=
  ⟨physical.store,[],physical.saved,physical.cursor⟩

def directExecute {width : Nat} (base : Nat) (instruction : Instruction) (state : State width) : State width :=
  match instruction with
  | .push source =>
    let value:=WordHashInteriorUnlinkCost.read source (snapshot state)
    {state with store:={state.store with heap:=write state.store.heap state.sp value},sp:=word width (state.sp.val+1)}
  | .pop destination =>
    if state.sp.val=base then state else
      let next:=word width (state.sp.val-1)
      {state with sp:=next,saved:=WordHashInteriorUnlinkCost.savedPut state.saved destination (state.store.heap next)}
  | .rememberCursor => {state with cursor:=state.store.registers (.packet false .cursor)}
  | .write destination source => {state with store:=WordHashFlatCaller.write state.store destination (WordHashInteriorUnlinkCost.read source (snapshot state))}
  | .wordCode code => {state with store:=WordHashInteriorStore.run code state.store}
  | .decrementFuel => {state with store:=WordHashFlatCaller.write state.store (.argument .initialized) (word width ((WordHashInteriorLookup.fuel state.store).val-1))}

end DynamicLexBFS.WordHashPhysicalStack
