module
public import WordHashWordUnlink

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordUnlinkBound
open WordHashLookupPacket WordHashWordProgram WordHashWordFields WordHashWordUnlink

theorem trace_bridge {width : Nat} (start cap : Nat) (live : Word width) (memory : Word width → Word width)
    (fuel : Nat) (address query : Word width) :
    visits start cap live fuel memory address query≤
      (WordHashLinkedLookup.trace fuel (WordHashLookupPacketExec.heapView (WordHashHeapBank.load memory start cap live))
        address.val query.val).length := by
  induction fuel generalizing address with
  | zero => simp only [visits,WordHashLinkedLookup.trace,List.length_cons,List.length_nil];omega
  | succ fuel ih =>
    by_cases hz : address.val=0
    · simp only [visits,WordHashLinkedLookup.trace,hz,ite_true,List.length_append,List.length_cons,List.length_nil];omega
    · have hh : WordHashLookupPacketExec.heapView (WordHashHeapBank.load memory start cap live) address.val=
          (WordHashHeapBank.load memory start cap live address).map
            (fun node=>WordHashLinkedLookup.Node.mk node.key.val node.value.val node.next.val) :=by
        simp only [WordHashLookupPacketExec.heapView,WordHashLookupPacketExec.cursor_word]
      simp only [visits,WordHashLinkedLookup.trace,hz,ite_false,hh]
      cases hl : WordHashHeapBank.load memory start cap live address with
      | none => simp only [Option.map_none,List.length_append,List.length_cons,List.length_nil];omega
      | some node =>
        have hi:=ih node.next
        by_cases hk : node.key.val=query.val
        · simp only [Option.map_some,hk,ite_true,List.length_append,List.length_cons,List.length_nil];omega
        · simp only [Option.map_some,hk,ite_false,List.length_append,List.length_cons,List.length_nil];omega

theorem represented {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project state.memory start cap initialized live))
    (hhead : state.packet.cursor=WordHashHeapHeads.readHead state.memory start cap initialized (word width (hash state.packet.query).val))
    (hf : start+7*cap<2^width) :
    let out:=execute (environment width start cap initialized live) (word width (live.val+1)) state
    let reference:=WordHashHeapUnlink.unlink start cap (live.val+1) ⟨state.memory,initialized,live⟩ state.packet.cursor state.packet.query
    out.machine.packet.cursor=reference.1 ∧ out.machine.memory=reference.2.memory ∧
    out.work≤512*(12*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash state.packet.query)) state.packet.query.val+8) ∧
    out.frames≤12*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash state.packet.query)) state.packet.query.val+8 := by
  have hw:=hr.width_bound
  have hp:=hr.capacity_bound
  have hc : live.val≤cap :=hr.model.count_le
  have hn : live.val=records.length :=hr.model.count_eq
  have hv:=word_value width (live.val+1) (by omega)
  have hbucket:=WordHashGlobalBuild.bucket_length width cap hash records (hash state.packet.query)
  have hchain:=WordHashWordLookupLoop.represented_chain start cap initialized live state.memory hash records hr state.packet.query
  rw [←hhead] at hchain
  have htrace:=WordHashLinkedLookup.length_bound
    (WordHashLookupPacketExec.heapView (WordHashHeapBank.load state.memory start cap live)) state.packet.cursor.val
    (WordHashGlobalBuild.bucket hash records (hash state.packet.query)) state.packet.query.val (live.val+1) hchain (by omega)
  have hvisit:=trace_bridge start cap live state.memory (live.val+1) state.packet.cursor state.packet.query
  have he:=execution start cap initialized live (word width (live.val+1)) state hf (by omega)
  dsimp only at he ⊢
  rw [hv] at he
  exact ⟨he.1,he.2.1,by have h:=he.2.2.1;omega,by have h:=he.2.2.2;omega⟩

theorem reference_counts {width : Nat} (start cap fuel : Nat) (state : WordHashHeapPut.State width)
    (address query : Word width) :
    (WordHashHeapUnlink.unlink start cap fuel state address query).2.headCount=state.headCount ∧
    (WordHashHeapUnlink.unlink start cap fuel state address query).2.liveCount=state.liveCount := by
  induction fuel generalizing state address with
  | zero => exact ⟨rfl,rfl⟩
  | succ fuel ih =>
    by_cases hz : address.val=0
    · simp only [WordHashHeapUnlink.unlink,hz,ite_true];exact ⟨True.intro,True.intro⟩
    · simp only [WordHashHeapUnlink.unlink,hz,ite_false]
      cases hl : WordHashHeapUnlink.load start cap state address with
      | none => exact ⟨rfl,rfl⟩
      | some node =>
        by_cases hk : node.key.val=query.val
        · simp only [hk,ite_true,WordHashHeapUnlink.store];exact ⟨True.intro,True.intro⟩
        · simp only [hk,ite_false]
          have ht:=ih state node.next
          split <;> exact ht

def setupCode : Code := .sequence WordHashWordHeads.readHeadCode
  (WordHashWordHeadWrite.block [.assign .cursor (.register .answer),.assign .query (.register .value)])

def started {width : Nat} (start cap : Nat) (initialized : Word width) (state : Machine width) : Machine width :=
  let head:=WordHashWordInsert.headResult start cap initialized state
  {head with packet:={head.packet with cursor:=head.packet.answer,query:=head.packet.value}}

theorem setup_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    (run (environment width start cap initialized live) setupCode state).1=started start cap initialized state := by
  simp only [setupCode,
    WordHashWordInsert.head_read_full start cap initialized live state hf hw,WordHashWordHeadWrite.block,
    run,evaluate,WordHashScalarLanguage.get,WordHashScalarLanguage.put,started]

def headInputs {width : Nat} (context : Context width) (bucket : Word width) (state : Machine width) : Machine width :=
  {state with packet:={state.packet with query:=bucket,value:=state.packet.cursor,fuel:=context.live}}

def executeChain {width : Nat} (context : Context width) (state : Machine width) : WordHashWordLookupLoop.Outcome width :=
  let prepared:=run context setupCode state
  let budget:=evaluate context prepared.1 (.add (.metadata .live) (.literal 1))
  let unlinked:=execute context budget.1 prepared.1
  let finished:=run context WordHashWordHeadWrite.writeHeadCode (headInputs context state.packet.query unlinked.machine)
  ⟨finished.1,word width 0,prepared.2+budget.2+1+2+unlinked.work+6+2+finished.2+2,1+unlinked.frames⟩

theorem chain_refinement {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project state.memory start cap initialized live))
    (hhash : state.packet.query=word width (hash state.packet.value).val) (hf : start+7*cap<2^width) :
    let out:=executeChain (environment width start cap initialized live) state
    WordHashWordInsert.result out.machine=
      WordHashHeapUnlink.eraseChain start cap ⟨state.memory,initialized,live⟩ hash state.packet.value ∧
    out.work≤256+512*(12*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash state.packet.value)) state.packet.value.val+8) ∧
    out.frames≤1+(12*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash state.packet.value)) state.packet.value.val+8) := by
  have hw:=hr.width_bound
  have h1:=word_value width 1 (by omega)
  let first:=started start cap initialized state
  let tail:=execute (environment width start cap initialized live) (word width (live.val+1)) first
  have hu:=represented start cap initialized live first hash records hr (by
    change WordHashHeapHeads.readHead state.memory start cap initialized state.packet.query=_
    rw [hhash]
    rfl) hf
  dsimp only at hu
  have hq : first.packet.query=state.packet.value :=rfl
  have hmem : first.memory=state.memory :=rfl
  have haddr : first.packet.cursor=WordHashHeapHeads.readHead state.memory start cap initialized state.packet.query :=rfl
  rw [hq,hmem,haddr,hhash] at hu
  dsimp only [first] at hu
  have hwrite:=WordHashWordHeadWrite.write_refinement start cap initialized live
    (headInputs (environment width start cap initialized live) state.packet.query tail.machine) hf (by omega)
  have hframe:=WordHashWordInsert.fuel_frame (environment width start cap initialized live) WordHashWordHeadWrite.writeHeadCode
    (headInputs (environment width start cap initialized live) state.packet.query tail.machine)
    (by simp only [WordHashWordHeadWrite.writeHeadCode,WordHashWordHeads.markedCode,WordHashWordHeadWrite.freshCode,
      WordHashWordHeadWrite.block,storeCode,readCode,WordHashWordInsert.keepsFuel,and_self])
  have hsetupWork : (run (environment width start cap initialized live) setupCode state).2≤80 :=
    Nat.le_trans (work_bound _ setupCode state) (by decide)
  have hheadWork:=WordHashWordHeadWrite.write_work (environment width start cap initialized live)
    (headInputs (environment width start cap initialized live) state.packet.query tail.machine)
  have hm:=congrArg Prod.fst hwrite
  have ht:=congrArg Prod.snd hwrite
  dsimp only [tail,first] at hm ht hframe hheadWork
  have hcounts:=reference_counts start cap (live.val+1) ⟨state.memory,initialized,live⟩
    (WordHashHeapHeads.readHead state.memory start cap initialized (word width (hash state.packet.value).val)) state.packet.value
  dsimp only [executeChain]
  rw [setup_refinement start cap initialized live state hf (by omega)]
  have hbudget : ∀ machine : Machine width,
      evaluate (environment width start cap initialized live) machine (.add (.metadata .live) (.literal 1))=
      (word width (live.val+1),3) :=by
    intro machine
    simp only [evaluate,contextGet,environment,h1]
  rw [hbudget]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · dsimp only [WordHashWordInsert.result]
    rw [hm,ht,hframe]
    have hlive : (environment width start cap initialized live).live=live :=rfl
    simp only [headInputs,hlive]
    change _=WordHashHeapUnlink.eraseChain start cap ⟨state.memory,initialized,live⟩ hash state.packet.value
    rw [hu.1,hu.2.1]
    simp only [WordHashHeapUnlink.eraseChain,WordHashHeapUnlink.setHead,hcounts.1,hcounts.2,hhash]
  · have hwork:=hu.2.2.1
    omega
  · have hframes:=hu.2.2.2
    omega

end DynamicLexBFS.WordHashWordUnlinkBound
