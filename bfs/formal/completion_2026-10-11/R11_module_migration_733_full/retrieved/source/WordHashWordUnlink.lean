module
public import WordHashWordUnlinkBlocks

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordUnlink
open WordHashLookupPacket WordHashWordProgram WordHashWordFields WordHashWordUnlinkBlocks

structure Outcome (width : Nat) where
  machine : Machine width
  work : Nat
  frames : Nat

def back {width : Nat} (address : Word width) (state : Machine width) : Machine width :=
  {state with packet:={state.packet with cursor:=address}}

def execute {width : Nat} (context : Context width) (remaining : Word width) (state : Machine width) : Outcome width :=
  if hz : remaining.val=0 then ⟨state,4,1⟩ else
    let checkedNull:=test context state isNull
    if checkedNull.1 then ⟨state,4+checkedNull.2+1,1⟩ else
      let loaded:=run context WordHashWordRecordLoad.loadCode state
      let checkedMissing:=test context loaded.1 isMissing
      if checkedMissing.1 then ⟨loaded.1,4+checkedNull.2+1+loaded.2+checkedMissing.2+1,1⟩ else
        let checkedMatch:=test context loaded.1 isMatch
        let base:=4+checkedNull.2+1+loaded.2+checkedMissing.2+1+checkedMatch.2+1
        if checkedMatch.1 then
          let cleared:=run context clearCode loaded.1
          ⟨cleared.1,base+cleared.2+2,1⟩
        else
          let moved:=run context moveCode loaded.1
          let tail:=execute context (word width (remaining.val-1)) moved.1
          let common:=base+8+moved.2+5+2+tail.work+4
          if tail.machine.packet.cursor.val=loaded.1.packet.next.val then
            ⟨back state.packet.cursor tail.machine,common+2,1+tail.frames⟩
          else
            let restored:=restore tail.machine.memory state.packet.cursor loaded.1.packet.key loaded.1.packet.value tail.machine.packet.cursor
            let repaired:=run context writeCode restored
            ⟨repaired.1,common+20+repaired.2+2,1+tail.frames⟩
termination_by remaining.val
decreasing_by
  rw [word_value width _ (by have h:=remaining.isLt;omega)]
  omega

def visits {width : Nat} (start cap : Nat) (live : Word width) :
    Nat → (Word width → Word width) → Word width → Word width → Nat
  | 0,_,_,_ => 1
  | fuel+1,memory,address,key =>
    if address.val=0 then 1 else
      match WordHashHeapBank.load memory start cap live address with
      | none => 1
      | some node => if node.key.val=key.val then 1 else 1+visits start cap live fuel memory node.next key

theorem execution {width : Nat} (start cap : Nat) (initialized live remaining : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    let out:=execute (environment width start cap initialized live) remaining state
    let reference:=WordHashHeapUnlink.unlink start cap remaining.val ⟨state.memory,initialized,live⟩ state.packet.cursor state.packet.query
    let count:=visits start cap live remaining.val state.memory state.packet.cursor state.packet.query
    out.machine.packet.cursor=reference.1 ∧ out.machine.memory=reference.2.memory ∧
    out.work≤512*count ∧ out.frames=count := by
  generalize hn : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state with
  | ind n ih =>
    subst n
    dsimp only
    have h0:=word_value width 0 (Nat.two_pow_pos width)
    have h1:=word_value width 1 (by omega)
    have hload:=WordHashWordRecordLoad.load_refinement start cap initialized live state hf hw
    have hloadWork:=WordHashWordRecordLoad.load_work (environment width start cap initialized live) state
    by_cases hz : remaining.val=0
    · rw [execute,dite_eq_left hz]
      simp only [hz,WordHashHeapUnlink.unlink,visits]
      decide
    · have hv:=word_value width (remaining.val-1) (by have h:=remaining.isLt;omega)
      have hs : remaining.val=(remaining.val-1)+1 :=by omega
      have href :=congrArg (fun n=>WordHashHeapUnlink.unlink start cap n
        (WordHashHeapPut.State.mk state.memory initialized live) state.packet.cursor state.packet.query) hs
      have hvisit:=congrArg (fun n=>visits start cap live n state.memory state.packet.cursor state.packet.query) hs
      rw [execute,dite_eq_right hz]
      simp only [isNull,test,evaluate,WordHashScalarLanguage.get,h0]
      by_cases ha : state.packet.cursor.val=0
      · simp only [ha,decide_true,ite_true,href,hvisit,WordHashHeapUnlink.unlink,visits]
        decide
      · simp only [ha,decide_false,Bool.false_eq_true,ite_false]
        dsimp only [WordHashWordRecordLoad.expected] at hload
        cases hl : WordHashHeapBank.load state.memory start cap live state.packet.cursor with
        | none =>
          rw [hl] at hload
          dsimp only at hload
          simp only [hload,isMissing,evaluate,WordHashScalarLanguage.get,h0,decide_true,ite_true,
            href,hvisit,WordHashHeapUnlink.unlink,WordHashHeapUnlink.load,ha,ite_false,hl,visits]
          refine ⟨True.intro,True.intro,?_,True.intro⟩
          omega
        | some node =>
          rw [hl] at hload
          dsimp only at hload
          simp only [hload,isMissing,isMatch,evaluate,WordHashScalarLanguage.get,h0,h1,Nat.one_ne_zero,
            decide_false,Bool.false_eq_true,ite_false]
          by_cases hk : node.key.val=state.packet.query.val
          · have hclear:=clear_refinement start cap initialized live
              (run (environment width start cap initialized live) WordHashWordRecordLoad.loadCode state).1 hf hw
            have hclearWork:=(block_work (environment width start cap initialized live)
              (run (environment width start cap initialized live) WordHashWordRecordLoad.loadCode state).1).1
            rw [hload] at hclear hclearWork
            dsimp only at hclear hclearWork
            simp only [hk,decide_true,ite_true,href,hvisit,WordHashHeapUnlink.unlink,WordHashHeapUnlink.load,
              WordHashHeapUnlink.store,ha,ite_false,hl,ite_true,visits,hclear.1,hclear.2]
            refine ⟨True.intro,True.intro,?_,True.intro⟩
            omega
          · simp only [hk,decide_false,Bool.false_eq_true,ite_false]
            have hr:=ih (remaining.val-1) (by omega) (word width (remaining.val-1))
              (run (environment width start cap initialized live) moveCode
                (run (environment width start cap initialized live) WordHashWordRecordLoad.loadCode state).1).1 hv
            rw [hload] at hr
            have hmove : ∀ machine : Machine width,
                run (environment width start cap initialized live) moveCode machine=
                ({machine with packet:={machine.packet with cursor:=machine.packet.next}},2) :=by intro machine;rfl
            rw [hmove] at hr
            dsimp only at hr
            rcases hr with ⟨haddress,hmemory,hwork,hframes⟩
            let child:=execute (environment width start cap initialized live) (word width (remaining.val-1))
              {state with packet:={state.packet with pc:=word width 3,cursor:=node.next,nodeTag:=word width 1,key:=node.key,value:=node.value,next:=node.next}}
            by_cases he : (execute (environment width start cap initialized live) (word width (remaining.val-1))
                (run (environment width start cap initialized live) moveCode
                  {state with packet:={state.packet with pc:=word width 3,nodeTag:=word width 1,key:=node.key,value:=node.value,next:=node.next}}).1).machine.packet.cursor.val=node.next.val
            · simp only [ite_eq_left he]
              rw [hmove] at he
              dsimp only at he
              have hre : (WordHashHeapUnlink.unlink start cap (remaining.val-1) ⟨state.memory,initialized,live⟩ node.next state.packet.query).1.val=node.next.val :=by
                rw [←haddress];exact he
              simp only [href,hvisit,WordHashHeapUnlink.unlink,WordHashHeapUnlink.load,ha,ite_false,hl,hk,visits,
                ite_eq_left hre,hmove,back,←hmemory]
              refine ⟨True.intro,True.intro,?_,?_⟩ <;> omega
            · simp only [ite_eq_right he]
              rw [hmove] at he
              dsimp only at he
              have hre : ¬(WordHashHeapUnlink.unlink start cap (remaining.val-1) ⟨state.memory,initialized,live⟩ node.next state.packet.query).1.val=node.next.val :=by
                rw [←haddress];exact he
              simp only [href,hvisit,WordHashHeapUnlink.unlink,WordHashHeapUnlink.load,ha,ite_false,hl,hk,visits,
                ite_eq_right hre,hmove,←hmemory,WordHashHeapUnlink.store]
              have hwrite:=write_refinement start cap initialized live
                (restore child.machine.memory state.packet.cursor node.key node.value child.machine.packet.cursor) hf hw
              have hwriteWork:=(block_work (environment width start cap initialized live)
                (restore child.machine.memory state.packet.cursor node.key node.value child.machine.packet.cursor)).2.1
              dsimp only [child] at hwrite hwriteWork
              dsimp only [restore] at hwriteWork
              simp only [restore,WordHashWordRecordStore.record,h1,Nat.one_ne_zero,ite_false] at hwrite
              simp only [restore,hwrite.1,hwrite.2,←haddress]
              refine ⟨True.intro,True.intro,?_,?_⟩ <;> omega

end DynamicLexBFS.WordHashWordUnlink
