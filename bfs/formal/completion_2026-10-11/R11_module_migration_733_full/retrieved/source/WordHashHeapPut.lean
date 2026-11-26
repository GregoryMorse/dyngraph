module
public import WordHashHeapBank

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashHeapPut
open WordHashLookupPacket WordHashHeapBank

structure State (width : Nat) where
  memory : Word width → Word width
  headCount : Word width
  liveCount : Word width

def view {width : Nat} (start cap : Nat) (state : State width) : WordHashLazyBank.State width :=
  project state.memory start cap state.headCount state.liveCount

def append {width : Nat} (start cap : Nat) (state : State width) (node : WordHashLookupPacketExec.Record width) : State width :=
  ⟨writeRecord state.memory start cap state.liveCount (some node),state.headCount,word width (state.liveCount.val+1)⟩

theorem append_refinement {width : Nat} (start cap : Nat) (state : State width)
    (node : WordHashLookupPacketExec.Record width) (hw : start+7*cap≤2^width) :
    view start cap (append start cap state node)=WordHashLazyBank.append (view start cap state) node := by
  change {project (writeRecord state.memory start cap state.liveCount (some node)) start cap state.headCount state.liveCount
      with count:=word width (state.liveCount.val+1)}=_
  rw [write_record_refinement state.memory start cap state.headCount state.liveCount state.liveCount (some node) hw]
  rfl

def add {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key value : Word width) : State width :=
  let node : WordHashLookupPacketExec.Record width:=
    ⟨key,value,WordHashHeapHeads.readHead state.memory start cap state.headCount (word width (hash key).val)⟩
  let appended:=append start cap state node
  let changed:=WordHashHeapHeads.writeHead appended.memory start cap appended.headCount
    (word width (hash key).val) (word width (state.liveCount.val+1))
  ⟨changed.1,changed.2,appended.liveCount⟩

theorem add_refinement {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key value : Word width) (hw : start+7*cap≤2^width) :
    view start cap (add start cap state hash key value)=WordHashLazyInsert.add hash (view start cap state) (key,value) := by
  let node : WordHashLookupPacketExec.Record width:=
    ⟨key,value,WordHashHeapHeads.readHead state.memory start cap state.headCount (word width (hash key).val)⟩
  change project (WordHashHeapHeads.writeHead (append start cap state node).memory start cap
      (append start cap state node).headCount (word width (hash key).val) (word width (state.liveCount.val+1))).1
      start cap (WordHashHeapHeads.writeHead (append start cap state node).memory start cap
        (append start cap state node).headCount (word width (hash key).val) (word width (state.liveCount.val+1))).2
      (append start cap state node).liveCount=_
  rw [write_head_refinement _ start cap _ _ _ _ hw]
  change {view start cap (append start cap state node) with heads:=(WordHashLazyHeads.write
      (view start cap (append start cap state node)).heads (word width (hash key).val) (word width (state.liveCount.val+1)))}=_
  rw [append_refinement start cap state node hw]
  dsimp only [node]
  rw [WordHashHeapHeads.read_refinement]
  rfl

def overwrite {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key value : Word width) : State width :=
  let packet:=lookup state.memory start cap state.headCount state.liveCount hash key
  if packet.answerTag.val=0 then state else
    match load state.memory start cap state.liveCount packet.cursor with
    | none => state
    | some node => {state with memory:=writeRecord state.memory start cap (word width (packet.cursor.val-1)) (some {node with value:=value})}

theorem overwrite_refinement {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key value : Word width) (hw : start+7*cap≤2^width) :
    view start cap (overwrite start cap state hash key value)=WordHashLazyOverwrite.overwrite (view start cap state) hash key value := by
  have hp : lookup state.memory start cap state.headCount state.liveCount hash key=
      WordHashLazyBank.lookup (view start cap state) hash key :=
    lookup_refinement state.memory start cap state.headCount state.liveCount hash key
  have hl : ∀ address,load state.memory start cap state.liveCount address=WordHashLazyBank.load (view start cap state) address :=
    fun address=>load_refinement state.memory start cap state.headCount state.liveCount address
  simp only [overwrite,hp,hl,WordHashLazyOverwrite.overwrite]
  by_cases hz : (WordHashLazyBank.lookup (view start cap state) hash key).answerTag.val=0
  · simp only [ite_eq_left hz]
  · simp only [ite_eq_right hz]
    cases hr : WordHashLazyBank.load (view start cap state) (WordHashLazyBank.lookup (view start cap state) hash key).cursor with
    | none => rfl
    | some node => exact write_record_refinement state.memory start cap state.headCount state.liveCount _ (some {node with value:=value}) hw

def put {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key value : Word width) : Option (State width) :=
  match (decode (lookup state.memory start cap state.headCount state.liveCount hash key)).answer with
  | some _ => some (overwrite start cap state hash key value)
  | none => if state.liveCount.val<cap then some (add start cap state hash key value) else none

theorem put_refinement {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key value : Word width) (hw : start+7*cap≤2^width) :
    (put start cap state hash key value).map (view start cap)=WordHashLazyAPI.put (view start cap state) hash key value := by
  have hp : lookup state.memory start cap state.headCount state.liveCount hash key=
      WordHashLazyBank.lookup (view start cap state) hash key :=
    lookup_refinement state.memory start cap state.headCount state.liveCount hash key
  have hs : (view start cap state).data.size/4=cap := by
    simp only [view,project,WordHashHeapFields.window,WordHashArenaSupply.slice,Array.size_ofFn,
      WordHashHeapFields.span,Nat.mul_div_cancel_left _ (by decide : 0<4)]
  have hcount : (view start cap state).count=state.liveCount := rfl
  simp only [put,hp,WordHashLazyAPI.put,WordHashLazyAPI.answer,hs,hcount]
  cases hanswer : (decode (WordHashLazyBank.lookup (view start cap state) hash key)).answer with
  | some previous =>
    simp only [Option.map_some]
    exact congrArg some (overwrite_refinement start cap state hash key value hw)
  | none =>
    by_cases hc : state.liveCount.val<cap
    · simp only [ite_eq_left hc,Option.map_some]
      exact congrArg some (add_refinement start cap state hash key value hw)
    · simp only [ite_eq_right hc,Option.map_none]

theorem put_correct {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (records : List (WordHashGlobalBuild.Entry width)) (hr : WordHashLazyAPI.Rep hash cap records (view start cap state))
    (key value : Word width) (hw : start+7*cap≤2^width)
    (ha : WordHashBoundedMap.view records key.val≠none ∨ records.length<cap) :
    ∃ next,put start cap state hash key value=some next ∧
      WordHashLazyAPI.Rep hash cap (WordHashBoundedMap.putRecords records key value) (view start cap next) ∧
      ∀ query,(decode (lookup next.memory start cap next.headCount next.liveCount hash query)).answer=
        CertificateCellMap.put (WordHashBoundedMap.view records) key.val (some value.val) query.val := by
  obtain ⟨functional,hput,hrep,hmap⟩:=WordHashLazyAPI.put_correct cap hash records (view start cap state) hr key value ha
  have he:=put_refinement start cap state hash key value hw
  rw [hput] at he
  cases hp : put start cap state hash key value with
  | none => rw [hp] at he;cases he
  | some next =>
    rw [hp] at he
    have hv : view start cap next=functional :=Option.some.inj he
    have hn : WordHashLazyAPI.Rep hash cap (WordHashBoundedMap.putRecords records key value) (view start cap next) :=by rw [hv];exact hrep
    refine ⟨next,rfl,hn,?_⟩
    intro query
    rw [WordHashHeapBank.query next.memory start cap next.headCount next.liveCount hash _ hn query]
    exact congrFun hmap query.val

end DynamicLexBFS.WordHashHeapPut
