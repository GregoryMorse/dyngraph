module
public import WordHashHeapUnlink

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashHeapErase
open WordHashLookupPacket
open WordHashHeapPut (State view)
open WordHashHeapUnlink (load store setHead eraseChain)

def plant {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (slot key value : Word width) : State width :=
  let node : WordHashLookupPacketExec.Record width:=
    ⟨key,value,WordHashHeapHeads.readHead state.memory start cap state.headCount (word width (hash key).val)⟩
  setHead start cap (store start cap state slot (some node)) (word width (hash key).val) (word width (slot.val+1))

theorem plant_refinement {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (slot key value : Word width) (hw : start+7*cap≤2^width) :
    view start cap (plant start cap state hash slot key value)=WordHashLazyCompact.plant hash (view start cap state) slot (key,value) := by
  let node : WordHashLookupPacketExec.Record width:=
    ⟨key,value,WordHashHeapHeads.readHead state.memory start cap state.headCount (word width (hash key).val)⟩
  change view start cap (setHead start cap (store start cap state slot (some node))
      (word width (hash key).val) (word width (slot.val+1)))=_
  rw [WordHashHeapUnlink.set_head_refinement start cap _ (hash key) _ hw,
    WordHashHeapUnlink.store_refinement start cap state slot (some node) hw]
  dsimp only [node]
  rw [WordHashHeapHeads.read_refinement]
  rfl

def closeCount {width : Nat} (state : State width) (count : Word width) : State width :=
  {state with liveCount:=count}

theorem close_refinement {width : Nat} (start cap : Nat) (state : State width) (count : Word width) :
    view start cap (closeCount state count)=WordHashLazyCompact.closeCount (view start cap state) count := rfl

def dropLast {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap) (key : Word width) : State width :=
  closeCount (eraseChain start cap state hash key) (word width (state.liveCount.val-1))

theorem drop_refinement {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key : Word width) (hw : start+7*cap≤2^width) :
    view start cap (dropLast start cap state hash key)=WordHashLazyCompact.dropLast hash (view start cap state) key := by
  unfold dropLast
  rw [close_refinement,WordHashHeapUnlink.chain_refinement start cap state hash key hw]
  rfl

def staged {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key slot : Word width) (last : WordHashLookupPacketExec.Record width) : State width :=
  plant start cap (eraseChain start cap (eraseChain start cap state hash key) hash last.key) hash slot last.key last.value

theorem staged_refinement {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key slot : Word width) (last : WordHashLookupPacketExec.Record width) (hw : start+7*cap≤2^width) :
    view start cap (staged start cap state hash key slot last)=WordHashLazyRelocate.staged hash (view start cap state) key slot last := by
  unfold staged
  rw [plant_refinement start cap _ hash slot last.key last.value hw,
    WordHashHeapUnlink.chain_refinement start cap _ hash last.key hw,
    WordHashHeapUnlink.chain_refinement start cap state hash key hw]
  rfl

def relocate {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key slot : Word width) (last : WordHashLookupPacketExec.Record width) : State width :=
  closeCount (staged start cap state hash key slot last) (word width (state.liveCount.val-1))

theorem relocate_refinement {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key slot : Word width) (last : WordHashLookupPacketExec.Record width) (hw : start+7*cap≤2^width) :
    view start cap (relocate start cap state hash key slot last)=WordHashLazyRelocate.relocate hash (view start cap state) key slot last := by
  unfold relocate
  rw [close_refinement,staged_refinement start cap state hash key slot last hw]
  rfl

def hit {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap) (key : Word width) : Option Nat :=
  let packet:=WordHashHeapBank.lookup state.memory start cap state.headCount state.liveCount hash key
  if packet.answerTag.val=0 then none else some (packet.cursor.val-1)

theorem hit_refinement {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap) (key : Word width) :
    hit start cap state hash key=WordHashLazyErase.hit (view start cap state) hash key := by
  unfold hit WordHashLazyErase.hit
  rw [WordHashHeapBank.lookup_refinement]
  rfl

def erase {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap) (key : Word width) : State width :=
  match hit start cap state hash key with
  | none => state
  | some slot =>
    match load start cap state state.liveCount with
    | none => state
    | some last =>
      if slot=state.liveCount.val-1 then dropLast start cap state hash key
      else relocate start cap state hash key (word width slot) last

theorem erase_refinement {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key : Word width) (hw : start+7*cap≤2^width) :
    view start cap (erase start cap state hash key)=WordHashLazyErase.erase (view start cap state) hash key := by
  have hcount : (view start cap state).count=state.liveCount := rfl
  simp only [erase,WordHashLazyErase.erase,hit_refinement,WordHashHeapUnlink.load_refinement,hcount]
  cases hh : WordHashLazyErase.hit (view start cap state) hash key with
  | none => rfl
  | some slot =>
    cases hl : WordHashLazyBank.load (view start cap state) state.liveCount with
    | none => rfl
    | some last =>
      by_cases he : slot=state.liveCount.val-1
      · simp only [ite_eq_left he];exact drop_refinement start cap state hash key hw
      · simp only [ite_eq_right he];exact relocate_refinement start cap state hash key (word width slot) last hw

theorem erase_correct {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (records : List (WordHashGlobalBuild.Entry width)) (hr : WordHashLazyAPI.Rep hash cap records (view start cap state))
    (key : Word width) (hw : start+7*cap≤2^width) :
    ∃ changed,WordHashLazyAPI.Rep hash cap changed (view start cap (erase start cap state hash key)) ∧
      ∀ query,(decode (WordHashHeapBank.lookup (erase start cap state hash key).memory start cap
        (erase start cap state hash key).headCount (erase start cap state hash key).liveCount hash query)).answer=
          CertificateCellMap.put (WordHashBoundedMap.view records) key.val none query.val := by
  obtain ⟨changed,hrep,hmap⟩:=WordHashLazyAPI.erase_correct cap hash records (view start cap state) hr key
  have hn : WordHashLazyAPI.Rep hash cap changed (view start cap (erase start cap state hash key)) := by
    rw [erase_refinement start cap state hash key hw];exact hrep
  refine ⟨changed,hn,?_⟩
  intro query
  rw [WordHashHeapBank.query _ start cap _ _ hash changed hn query]
  exact congrFun hmap query.val

theorem erase_count {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (records : List (WordHashGlobalBuild.Entry width)) (hr : WordHashLazyAPI.Rep hash cap records (view start cap state))
    (key : Word width) (hw : start+7*cap≤2^width) :
    (erase start cap state hash key).liveCount.val=
      if WordHashBoundedMap.view records key.val=none then state.liveCount.val else state.liveCount.val-1 := by
  have hc:=congrArg (fun stored=>stored.count.val) (erase_refinement start cap state hash key hw)
  exact hc.trans (WordHashLiveCounts.erase_delta cap hash records (view start cap state) hr key)

end DynamicLexBFS.WordHashHeapErase
