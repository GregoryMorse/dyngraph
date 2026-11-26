module
public import WordHashBankHashWork

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashCallHashWork
open WordHashLookupPacket WordHashSeedMetadata WordHashWordBankCalls WordHashSeedFixed

structure Result (width : Nat) where
  bank : WordHashHeapPut.State width
  accepted : Bool
  work : Nat
  hashes : Nat

def execute {width : Nat} (metadata : Params width) (call : Call width) : Result width :=
  match call.operation with
  | .put value =>
    let out:=WordHashBankHashWork.put call.start call.cap metadata call.bank call.key value
    ⟨WordHashWordSlotPut.returned out,(WordHashWordPut.value out).isSome,out.work,1⟩
  | .erase =>
    let out:=WordHashBankHashWork.erase call.start call.cap metadata call.bank call.key
    ⟨out.1.bank,true,out.1.work,out.2⟩

def reference {width : Nat} (call : Call width) : WordHashHeapPut.State width × Bool :=
  match call.operation with
  | .put value =>
    let out:=WordHashWordSlotPut.execute call.start call.cap call.bank call.hash call.key value
    (WordHashWordSlotPut.returned out,(WordHashWordPut.value out).isSome)
  | .erase => ((WordHashWordSlotTrace.erase call.start call.cap call.bank call.hash call.key).bank,true)

theorem call_refinement {width : Nat} (metadata : Params width) (call : Call width)
    (hr : DescriptorRep metadata call.cap call.hash) :
    (execute metadata call).bank=(reference call).1 ∧ (execute metadata call).accepted=(reference call).2 ∧
      (execute metadata call).work=WordHashWordBankCalls.work call+12*(expand call).length ∧
      (execute metadata call).hashes=(expand call).length := by
  cases ho : call.operation with
  | put value =>
    have hp:=WordHashBankHashWork.put_refinement call.start call.cap metadata call.bank call.hash call.key value hr
    simp only [execute,reference,WordHashWordBankCalls.work,expand,ho,hp,List.length_cons,List.length_nil]
    refine ⟨?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro
  | erase =>
    have hp:=WordHashBankHashWork.erase_refinement call.start call.cap metadata call.bank call.hash call.key hr
    dsimp only at hp
    simp only [execute,reference,WordHashWordBankCalls.work,expand,ho]
    exact ⟨hp.1,True.intro,by rw [hp.2.2.2.1,hp.2.2.2.2];rfl,hp.2.2.2.2⟩

theorem expand_length_le {width : Nat} (call : Call width) : (expand call).length≤4 := by
  cases ho : call.operation with
  | put value => simp only [expand,ho,List.length_cons,List.length_nil];decide
  | erase =>
    simpa only [expand,ho] using WordHashWordEraseSites.events_length call.start call.cap call.bank.headCount call.bank.liveCount call.hash (input call)

theorem flatten_length_le {width : Nat} (calls : List (Call width)) : (flatten calls).length≤4*calls.length := by
  induction calls with
  | nil => exact Nat.le_refl 0
  | cons call rest ih =>
    have hh:=expand_length_le call
    simp only [flatten,List.flatMap_cons,List.length_append,List.length_cons]
    have ht : (rest.flatMap expand).length≤4*rest.length:=ih
    omega

def measuredCharge {width : Nat} (calls : List (Params width × Call width)) : Nat :=
  (calls.map (fun pair=>(execute pair.1 pair.2).work)).sum

def hashCount {width : Nat} (calls : List (Params width × Call width)) : Nat :=
  (calls.map (fun pair=>(execute pair.1 pair.2).hashes)).sum

theorem charge_refinement {width : Nat} (calls : List (Params width × Call width))
    (hr : ∀ pair∈calls,DescriptorRep pair.1 pair.2.cap pair.2.hash) :
    measuredCharge calls=charge (calls.map Prod.snd)+12*(flatten (calls.map Prod.snd)).length ∧
      hashCount calls=(flatten (calls.map Prod.snd)).length := by
  induction calls with
  | nil => exact ⟨rfl,rfl⟩
  | cons pair rest ih =>
    have hh:=call_refinement pair.1 pair.2 (hr pair List.mem_cons_self)
    have ht:=ih (by intro item hi;exact hr item (List.mem_cons_of_mem _ hi))
    simp only [measuredCharge,hashCount,List.map_cons,List.sum_cons,flatten,List.flatMap_cons,List.length_append,charge] at ht ⊢
    exact ⟨by have hw:=hh.2.2.1;have hw':=ht.1;omega,by have hn:=hh.2.2.2;have hn':=ht.2;omega⟩

theorem charge_bound {width : Nat} (calls : List (Params width × Call width))
    (hr : ∀ pair∈calls,DescriptorRep pair.1 pair.2.cap pair.2.hash) :
    hashCount calls≤4*calls.length ∧ measuredCharge calls≤charge (calls.map Prod.snd)+48*calls.length := by
  have he:=charge_refinement calls hr
  have hn:=flatten_length_le (calls.map Prod.snd)
  simp only [List.length_map] at hn
  exact ⟨by rw [he.2];exact hn,by rw [he.1];omega⟩

theorem initialized_fixed_hash_sites {width : Nat} (hw : 0<width) (limit : Word width)
    (memory : Word width → Word width) (initialRaw : Word width)
    (inputs : List (WordHashSeedProducerHistory.Input width)) (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val memory (WordHashSeededRequest.initialHash (WordHashSeedMetadata.sample hw initialRaw))=some state ∧
      let fixed:=initialFixed hw (WordHashSeedMetadata.sample hw initialRaw)
      let requests:=WordHashSeededRequest.encode (fixedTrace hw limit state fixed inputs)
      let calls:=WordHashWordControllerCalls.historyCalls limit state requests
      (flatten calls).length≤40*inputs.length ∧
      WordHashWordControllerCalls.historyWork limit state requests+12*(flatten calls).length≤
        3008*inputs.length+charge calls := by
  obtain ⟨state,hi,hm,hp,ht,hb,hs,hcost,hlen⟩:=initialized_fixed hw limit memory initialRaw inputs hl hspace
  have hn:=flatten_length_le (WordHashWordControllerCalls.historyCalls limit state
    (WordHashSeededRequest.encode (fixedTrace hw limit state (initialFixed hw (WordHashSeedMetadata.sample hw initialRaw)) inputs)))
  exact ⟨state,hi,by omega,by omega⟩

end DynamicLexBFS.WordHashCallHashWork
