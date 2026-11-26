module
public import WordHashHeapPut

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashHeapUnlink
open WordHashLookupPacket
open WordHashHeapPut (State view)

def load {width : Nat} (start cap : Nat) (state : State width) (address : Word width) :
    Option (WordHashLookupPacketExec.Record width) :=
  WordHashHeapBank.load state.memory start cap state.liveCount address

theorem load_refinement {width : Nat} (start cap : Nat) (state : State width) (address : Word width) :
    load start cap state address=WordHashLazyBank.load (view start cap state) address :=
  WordHashHeapBank.load_refinement state.memory start cap state.headCount state.liveCount address

def store {width : Nat} (start cap : Nat) (state : State width) (index : Word width)
    (record : Option (WordHashLookupPacketExec.Record width)) : State width :=
  {state with memory:=WordHashHeapBank.writeRecord state.memory start cap index record}

theorem store_refinement {width : Nat} (start cap : Nat) (state : State width) (index : Word width)
    (record : Option (WordHashLookupPacketExec.Record width)) (hw : start+7*cap≤2^width) :
    view start cap (store start cap state index record)=WordHashLazyUnlink.store (view start cap state) index record :=
  WordHashHeapBank.write_record_refinement state.memory start cap state.headCount state.liveCount index record hw

def setHead {width : Nat} (start cap : Nat) (state : State width) (index value : Word width) : State width :=
  let changed:=WordHashHeapHeads.writeHead state.memory start cap state.headCount index value
  ⟨changed.1,changed.2,state.liveCount⟩

theorem set_head_refinement {width : Nat} (start cap : Nat) (state : State width) (index : Fin cap)
    (value : Word width) (hw : start+7*cap≤2^width) :
    view start cap (setHead start cap state (word width index.val) value)=
      WordHashLazyInsert.setHead (view start cap state) index value :=
  WordHashHeapBank.write_head_refinement state.memory start cap state.headCount state.liveCount (word width index.val) value hw

def unlink {width : Nat} (start cap : Nat) : Nat → State width → Word width → Word width → Word width × State width
  | 0,state,address,_ => (address,state)
  | fuel+1,state,address,key =>
    if address.val=0 then (address,state) else
      match load start cap state address with
      | none => (address,state)
      | some node =>
        if node.key.val=key.val then (node.next,store start cap state (word width (address.val-1)) none) else
          let tail:=unlink start cap fuel state node.next key
          if tail.1.val=node.next.val then (address,tail.2)
          else (address,store start cap tail.2 (word width (address.val-1)) (some {node with next:=tail.1}))

theorem unlink_refinement {width : Nat} (start cap fuel : Nat) (state : State width) (address key : Word width)
    (hw : start+7*cap≤2^width) :
    ((unlink start cap fuel state address key).1,view start cap (unlink start cap fuel state address key).2)=
      WordHashLazyUnlink.unlink fuel (view start cap state) address key := by
  induction fuel generalizing state address with
  | zero => rfl
  | succ fuel ih =>
    by_cases hz : address.val=0
    · simp only [unlink,WordHashLazyUnlink.unlink,ite_eq_left hz]
    · simp only [unlink,WordHashLazyUnlink.unlink,ite_eq_right hz,load_refinement]
      cases hr : WordHashLazyBank.load (view start cap state) address with
      | none => rfl
      | some node =>
        by_cases hk : node.key.val=key.val
        · simp only [ite_eq_left hk]
          rw [store_refinement start cap state _ none hw]
        · simp only [ite_eq_right hk]
          have ht:=ih state node.next
          have ha : (unlink start cap fuel state node.next key).1=
              (WordHashLazyUnlink.unlink fuel (view start cap state) node.next key).1 :=congrArg Prod.fst ht
          have hs : view start cap (unlink start cap fuel state node.next key).2=
              (WordHashLazyUnlink.unlink fuel (view start cap state) node.next key).2 :=congrArg Prod.snd ht
          rw [←ha]
          by_cases he : (unlink start cap fuel state node.next key).1.val=node.next.val
          · simp only [ite_eq_left he]
            rw [hs]
          · simp only [ite_eq_right he]
            rw [store_refinement start cap _ _ _ hw,hs]

def eraseChain {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key : Word width) : State width :=
  let result:=unlink start cap (state.liveCount.val+1) state
    (WordHashHeapHeads.readHead state.memory start cap state.headCount (word width (hash key).val)) key
  setHead start cap result.2 (word width (hash key).val) result.1

theorem chain_refinement {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key : Word width) (hw : start+7*cap≤2^width) :
    view start cap (eraseChain start cap state hash key)=WordHashLazyUnlink.eraseChain hash (view start cap state) key := by
  let address:=WordHashHeapHeads.readHead state.memory start cap state.headCount (word width (hash key).val)
  have ht:=unlink_refinement start cap (state.liveCount.val+1) state address key hw
  have ha : (unlink start cap (state.liveCount.val+1) state address key).1=
      (WordHashLazyUnlink.unlink (state.liveCount.val+1) (view start cap state) address key).1 :=congrArg Prod.fst ht
  have hs : view start cap (unlink start cap (state.liveCount.val+1) state address key).2=
      (WordHashLazyUnlink.unlink (state.liveCount.val+1) (view start cap state) address key).2 :=congrArg Prod.snd ht
  change view start cap (setHead start cap (unlink start cap (state.liveCount.val+1) state address key).2
      (word width (hash key).val) (unlink start cap (state.liveCount.val+1) state address key).1)=_
  rw [set_head_refinement start cap _ (hash key) _ hw,ha,hs]
  dsimp only [address]
  rw [WordHashHeapHeads.read_refinement]
  rfl

end DynamicLexBFS.WordHashHeapUnlink
