module
public import WordHashWordPacketStep

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordLookupLoop
open WordHashLookupPacket WordHashWordProgram WordHashWordFields

def active : Test := .less (.register .control) (.literal 6)

structure Outcome (width : Nat) where
  machine : Machine width
  remaining : Word width
  work : Nat
  frames : Nat

-- Counter guard: read, zero literal, comparison, branch (4).
-- Active test uses its executed test charge plus branch (4).
-- Continuing: finite decrement/read/literal/write (5), sequence (1),
-- call/return (2), then the executed packet-step and recursive work.
def execute {width : Nat} (context : Context width) (remaining : Word width)
    (state : Machine width) : Outcome width :=
  if hz : remaining.val=0 then ⟨state,remaining,4,1⟩
  else
    let checked:=test context state active
    if checked.1 then
      let stepped:=run context WordHashWordPacketStep.code state
      let rest:=execute context (word width (remaining.val-1)) stepped.1
      ⟨rest.machine,rest.remaining,4+checked.2+1+5+1+2+stepped.2+rest.work,1+rest.frames⟩
    else ⟨state,remaining,4+checked.2+1,1⟩
termination_by remaining.val
decreasing_by
  rw [word_value width _ (by have h:=remaining.isLt;omega)]
  omega

theorem active_value {width : Nat} (context : Context width) (state : Machine width) (hw : 7<2^width) :
    (test context state active).1=decide (pc state.packet.pc.val≠.done) := by
  have h6:=word_value width 6 (by omega)
  simp only [active,test,evaluate,WordHashScalarLanguage.get,h6]
  by_cases hv : state.packet.pc.val<6
  · have he : state.packet.pc.val=0 ∨ state.packet.pc.val=1 ∨ state.packet.pc.val=2 ∨
        state.packet.pc.val=3 ∨ state.packet.pc.val=4 ∨ state.packet.pc.val=5 :=by omega
    rcases he with he|he|he|he|he|he <;> simp only [he,pc] <;> decide
  · have h0 : state.packet.pc.val≠0 :=by omega
    have h1 : state.packet.pc.val≠1 :=by omega
    have h2 : state.packet.pc.val≠2 :=by omega
    have h3 : state.packet.pc.val≠3 :=by omega
    have h4 : state.packet.pc.val≠4 :=by omega
    have h5 : state.packet.pc.val≠5 :=by omega
    simp only [pc,h0,h1,h2,h3,h4,h5,ite_false,hv,ne_eq,not_true_eq_false,decide_false]

theorem active_work {width : Nat} (context : Context width) (state : Machine width) :
    (test context state active).2=3 := rfl

theorem visited_positive {width : Nat} (budget : Nat) (heap : WordHashLookupPacketExec.Heap width)
    (packet : Packet width) : 0<(WordHashLookupPacketExec.states budget heap packet).length := by
  cases budget with
  | zero => exact Nat.zero_lt_succ 0
  | succ budget =>
    simp only [WordHashLookupPacketExec.states]
    split <;> simp only [List.length_cons] <;> omega

theorem execution {width : Nat} (start cap : Nat) (initialized live : Word width)
    (remaining : Word width) (state : Machine width)
    (hf : start+7*cap<2^width) (hw : 7<2^width) :
    let out:=execute (environment width start cap initialized live) remaining state
    let heap:=WordHashHeapBank.load state.memory start cap live
    let visited:=WordHashLookupPacketExec.states remaining.val heap state.packet
    out.machine={state with packet:=WordHashLookupPacketExec.run remaining.val heap state.packet} ∧
    out.remaining.val+(visited.length-1)=remaining.val ∧
    out.work≤145*visited.length ∧ out.frames=visited.length := by
  generalize hn : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state with
  | ind n ih =>
    subst n
    dsimp only
    by_cases hz : remaining.val=0
    · rw [execute, dite_eq_left hz]
      simp only [hz,WordHashLookupPacketExec.run,WordHashLookupPacketExec.states,List.length_singleton]
      decide
    · have hp : 0<remaining.val :=by omega
      have hv:=word_value width (remaining.val-1) (by have h:=remaining.isLt;omega)
      have ht:=active_value (environment width start cap initialized live) state hw
      have hc:=active_work (environment width start cap initialized live) state
      have hrun : WordHashLookupPacketExec.run remaining.val (WordHashHeapBank.load state.memory start cap live) state.packet=
          (if pc state.packet.pc.val=.done then state.packet else
            WordHashLookupPacketExec.run (remaining.val-1) (WordHashHeapBank.load state.memory start cap live)
              (WordHashLookupPacketExec.step (WordHashHeapBank.load state.memory start cap live) state.packet)) :=by
        exact congrArg (fun n=>WordHashLookupPacketExec.run n (WordHashHeapBank.load state.memory start cap live) state.packet)
          (show remaining.val=(remaining.val-1)+1 by omega)
      have hstates : WordHashLookupPacketExec.states remaining.val (WordHashHeapBank.load state.memory start cap live) state.packet=
          (if pc state.packet.pc.val=.done then [state.packet] else
            state.packet::WordHashLookupPacketExec.states (remaining.val-1) (WordHashHeapBank.load state.memory start cap live)
              (WordHashLookupPacketExec.step (WordHashHeapBank.load state.memory start cap live) state.packet)) :=by
        exact congrArg (fun n=>WordHashLookupPacketExec.states n (WordHashHeapBank.load state.memory start cap live) state.packet)
          (show remaining.val=(remaining.val-1)+1 by omega)
      by_cases hd : pc state.packet.pc.val=.done
      · rw [execute,dite_eq_right hz]
        simp only [ht,hd,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,hc]
        rw [hrun,hstates,ite_eq_left hd,ite_eq_left hd]
        exact ⟨rfl,by simp only [List.length_singleton];omega,by simp only [List.length_singleton];decide,rfl⟩
      · have hs:=WordHashWordPacketStep.step_refinement start cap initialized live state hf hw
        have hb:=WordHashWordPacketStep.step_work (environment width start cap initialized live) state
        have hr:=ih (remaining.val-1) (by omega) (word width (remaining.val-1))
          (run (environment width start cap initialized live) WordHashWordPacketStep.code state).1 hv
        rw [execute,dite_eq_right hz]
        simp only [ht,hd,ne_eq,not_false_eq_true,decide_true,ite_true,hc]
        rw [hs] at hr ⊢
        dsimp only at hr ⊢
        rw [hrun,hstates,ite_eq_right hd,ite_eq_right hd]
        rcases hr with ⟨hm,hr,hwk,hframes⟩
        have hpos:=visited_positive (remaining.val-1) (WordHashHeapBank.load state.memory start cap live)
          (WordHashLookupPacketExec.step (WordHashHeapBank.load state.memory start cap live) state.packet)
        refine ⟨?_,?_,?_,?_⟩
        · simpa only using hm
        · simp only [List.length_cons];omega
        · simp only [List.length_cons];omega
        · simp only [List.length_cons];omega

theorem on_chain {width : Nat} (start cap : Nat) (initialized live fuel address query : Word width)
    (memory : Word width → Word width) (records : List WordHashBucketLookup.Entry)
    (hf : start+7*cap<2^width) (hw : 7<2^width) (hb : 5*fuel.val+1<2^width)
    (hc : WordHashLinkedLookup.Chain (WordHashLookupPacketExec.heapView
      (WordHashHeapBank.load memory start cap live)) address.val records) (hlen : records.length≤fuel.val) :
    let out:=execute (environment width start cap initialized live) (word width (5*fuel.val+1))
      ⟨encode width (WordHashLookupMachine.initial fuel.val address.val query.val),memory⟩
    (decode out.machine.packet).answer=WordHashBucketLookup.lookup records query.val ∧
    (decode out.machine.packet).pc=.done ∧ out.machine.memory=memory ∧
    out.work≤145*(5*WordHashBucketLookup.examined records query.val+3) ∧
    out.frames≤5*WordHashBucketLookup.examined records query.val+3 := by
  have hr:=execution start cap initialized live (word width (5*fuel.val+1))
    ⟨encode width (WordHashLookupMachine.initial fuel.val address.val query.val),memory⟩ hf hw
  have hbudget:=word_value width (5*fuel.val+1) hb
  dsimp only at hr ⊢
  rw [hbudget] at hr
  have hl:=WordHashLookupPacketExec.length_bound width (WordHashHeapBank.load memory start cap live)
    fuel address query records hw hc hlen
  have hresult:=WordHashLookupPacketExec.result width (WordHashHeapBank.load memory start cap live) fuel address query hw
  dsimp only at hresult
  rw [WordHashLinkedLookup.result _ _ records query.val fuel.val hc hlen] at hresult
  rcases hr with ⟨hm,_,hwork,hframes⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (congrArg (fun machine=>(decode machine.packet).answer) hm).trans hresult.1
  · exact (congrArg (fun machine=>(decode machine.packet).pc) hm).trans hresult.2
  · exact congrArg (fun machine=>machine.memory) hm
  · omega
  · omega

theorem represented_chain {width : Nat} (start cap : Nat) (initialized live : Word width)
    (memory : Word width → Word width) (hash : Word width → Fin cap)
    (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project memory start cap initialized live))
    (query : Word width) :
    WordHashLinkedLookup.Chain (WordHashLookupPacketExec.heapView (WordHashHeapBank.load memory start cap live))
      (WordHashHeapHeads.readHead memory start cap initialized (word width (hash query).val)).val
      (WordHashGlobalBuild.bucket hash records (hash query)) := by
  let bank:=WordHashHeapBank.project memory start cap initialized live
  let model:=WordHashLazyBank.project cap bank
  have hl : WordHashHeapBank.load memory start cap live=WordHashLookupArray.read model.data :=by
    have he : WordHashHeapBank.load memory start cap live=WordHashLazyBank.load bank :=by
      funext address
      exact WordHashHeapBank.load_refinement memory start cap initialized live address
    exact he.trans (WordHashLazyBank.load_refinement cap bank)
  have hh : WordHashGlobalBuild.head model (hash query)=
      (WordHashHeapHeads.readHead memory start cap initialized (word width (hash query).val)).val :=by
    rw [WordHashLazyBank.project_head]
    rw [WordHashHeapHeads.read_refinement]
    rfl
  apply WordHashLookupArray.chain_transport width (WordHashSharedHeap.heap model.data) _ _ _
    (WordHashSharedHeap.heap_fits width model.data) (WordHashHeapHeads.readHead memory start cap initialized _).isLt
  · intro address ha
    rw [hl]
    exact WordHashSharedHeap.heap_word width model.data address ha
  · rw [←hh]
    exact hr.model.chains (hash query)

theorem represented_query {width : Nat} (start cap : Nat) (initialized live : Word width)
    (memory : Word width → Word width) (hash : Word width → Fin cap)
    (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project memory start cap initialized live))
    (query : Word width) (hf : start+7*cap<2^width) :
    let out:=execute (environment width start cap initialized live) (word width (5*(live.val+1)+1))
      ⟨encode width (WordHashLookupMachine.initial (word width (live.val+1)).val
        (WordHashHeapHeads.readHead memory start cap initialized (word width (hash query).val)).val query.val),memory⟩
    out.machine.packet=WordHashHeapBank.lookup memory start cap initialized live hash query ∧
    (decode out.machine.packet).answer=WordHashBoundedMap.view records query.val ∧
    (decode out.machine.packet).pc=.done ∧ out.machine.memory=memory ∧
    out.work≤145*(5*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash query)) query.val+3) ∧
    out.frames≤5*WordHashBucketLookup.examined (WordHashGlobalBuild.bucket hash records (hash query)) query.val+3 := by
  have hw:=hr.width_bound
  have hp:=hr.capacity_bound
  have hc : live.val≤cap :=hr.model.count_le
  have hn : live.val=records.length :=hr.model.count_eq
  have hv:=word_value width (live.val+1) (by omega)
  have hlen:=WordHashGlobalBuild.bucket_length width cap hash records (hash query)
  have hchain:=represented_chain start cap initialized live memory hash records hr query
  have hrun:=on_chain start cap initialized live (word width (live.val+1))
    (WordHashHeapHeads.readHead memory start cap initialized (word width (hash query).val)) query memory
    (WordHashGlobalBuild.bucket hash records (hash query)) hf (by omega) (by rw [hv];omega) hchain (by rw [hv];omega)
  dsimp only at hrun ⊢
  rw [hv] at hrun
  have he:=execution start cap initialized live (word width (5*(live.val+1)+1))
    ⟨encode width (WordHashLookupMachine.initial (word width (live.val+1)).val
      (WordHashHeapHeads.readHead memory start cap initialized (word width (hash query).val)).val query.val),memory⟩ hf (by omega)
  dsimp only at he
  have heq:=congrArg (fun machine=>machine.packet) he.1
  change _=WordHashHeapBank.lookup memory start cap initialized live hash query at heq
  have hanswer:=WordHashHeapBank.query memory start cap initialized live hash records hr query
  refine ⟨heq,?_,?_,?_,?_,?_⟩
  · rw [heq];exact hanswer
  · simpa only [hv] using hrun.2.1
  · simpa only [hv] using hrun.2.2.1
  · simpa only [hv] using hrun.2.2.2.1
  · simpa only [hv] using hrun.2.2.2.2

end DynamicLexBFS.WordHashWordLookupLoop
