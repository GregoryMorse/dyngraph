module
public import WordHashCallHashWork

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashCallMetadata
open WordHashLookupPacket WordHashWordBankCalls WordHashArenaEpoch WordHashArenaMode
open WordHashResizeMode (Edit)

def Every {width : Nat} (property : Bool → Descriptor width → Prop) (calls : List (Call width)) : Prop :=
  ∀ call∈calls,property call.lane ⟨call.cap,call.hash⟩

theorem append_tagged {width : Nat} (property : Bool → Descriptor width → Prop) (left right : List (Call width))
    (hl : Every property left) (hr : Every property right) :
    Every property (left++right) := by
  intro call hc
  rcases List.mem_append.mp hc with hc|hc
  · exact hl call hc
  · exact hr call hc

theorem dual_tagged {width : Nat} (property : Bool → Descriptor width → Prop)
    (os ns : Bool) (ob oc nb nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (state : WordHashHeapMigration.State width) (key value : Word width)
    (ho : property os ⟨oc,oh⟩) (hn : property ns ⟨nc,nh⟩) :
    Every property (WordHashWordMigrationCalls.dual os ns ob oc nb nc state oh nh key value) := by
  unfold WordHashWordMigrationCalls.dual
  dsimp only
  split <;> intro call hc <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  · subst call;exact hn
  · rcases hc with hc|hc
    · subst call;exact hn
    · subst call;exact ho

theorem transfer_tagged {width : Nat} (property : Bool → Descriptor width → Prop)
    (os ns : Bool) (ob oc nb nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (state : WordHashHeapMigration.State width)
    (ho : property os ⟨oc,oh⟩) (hn : property ns ⟨nc,nh⟩) :
    Every property (WordHashWordMigrationCalls.transfer os ns ob oc nb nc state oh nh) := by
  unfold WordHashWordMigrationCalls.transfer
  dsimp only
  split
  · intro call hc;cases hc
  · exact dual_tagged property os ns ob oc nb nc oh nh _ _ _ ho hn

theorem batch_tagged {width : Nat} (property : Bool → Descriptor width → Prop)
    (os ns : Bool) (ob oc nb nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (remaining : Word width) (state : WordHashHeapMigration.State width)
    (ho : property os ⟨oc,oh⟩) (hn : property ns ⟨nc,nh⟩) :
    Every property (WordHashWordMigrationCalls.batch os ns ob oc nb nc oh nh remaining state) := by
  generalize he : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state with
  | ind n ih =>
    subst n
    by_cases hz : remaining.val=0
    · rw [WordHashWordMigrationCalls.batch,dite_eq_left hz]
      intro call hc;cases hc
    · rw [WordHashWordMigrationCalls.batch,dite_eq_right hz]
      by_cases hc : state.oldCount.val=0
      · rw [ite_eq_left hc];intro call hm;cases hm
      · rw [ite_eq_right hc]
        apply append_tagged
        · exact transfer_tagged property os ns ob oc nb nc oh nh state ho hn
        · apply ih (remaining.val-1) (by omega) _ _
          exact word_value width _ (by have h:=remaining.isLt;omega)

theorem erase_tagged {width : Nat} (property : Bool → Descriptor width → Prop)
    (os ns : Bool) (ob oc nb nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (state : WordHashHeapMigration.State width) (key : Word width)
    (ho : property os ⟨oc,oh⟩) (hn : property ns ⟨nc,nh⟩) :
    Every property (WordHashWordScheduleCalls.erase os ns ob oc nb nc state oh nh key) := by
  intro call hc
  simp only [WordHashWordScheduleCalls.erase,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with hc|hc
  · subst call;exact ho
  · subst call;exact hn

theorem put_tagged {width : Nat} (property : Bool → Descriptor width → Prop)
    (os ns : Bool) (ob oc nb nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (state : WordHashHeapMigration.State width) (key value : Word width)
    (ho : property os ⟨oc,oh⟩) (hn : property ns ⟨nc,nh⟩) :
    Every property (WordHashWordScheduleCalls.put os ns ob oc nb nc state oh nh key value) := by
  unfold WordHashWordScheduleCalls.put
  dsimp only
  split
  · exact append_tagged property _ _ (dual_tagged property os ns ob oc nb nc oh nh state key value ho hn)
      (batch_tagged property os ns ob oc nb nc oh nh _ _ ho hn)
  · exact dual_tagged property os ns ob oc nb nc oh nh state key value ho hn

theorem scheduled_erase_tagged {width : Nat} (property : Bool → Descriptor width → Prop)
    (os ns : Bool) (ob oc nb nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (state : WordHashHeapMigration.State width) (key : Word width)
    (ho : property os ⟨oc,oh⟩) (hn : property ns ⟨nc,nh⟩) :
    Every property (WordHashWordScheduleCalls.scheduledErase os ns ob oc nb nc state oh nh key) := by
  exact append_tagged property _ _ (erase_tagged property os ns ob oc nb nc oh nh state key ho hn)
    (batch_tagged property os ns ob oc nb nc oh nh _ _ ho hn)


open WordHashSeedMetadata

theorem normalized_metadata {width : Nat} (limit : Nat) (state : State width) (metadata : Metadata width)
    (edit : Edit width) (hr : Rep state metadata) :
    Every (fun lane descriptor=>DescriptorRep (metadata lane) descriptor.cap descriptor.hash)
      (WordHashWordCoreCalls.normalizedCalls limit state edit) := by
  cases hl : state.layout with
  | single cap bucketHash slot =>
    have hh : DescriptorRep (metadata slot) cap bucketHash:=by simpa only [Rep,hl] using hr
    cases edit with
    | put key value =>
      intro call hc
      simp only [WordHashWordCoreCalls.normalizedCalls,hl,List.mem_cons,List.not_mem_nil,or_false] at hc
      subst call;exact hh
    | erase key =>
      intro call hc
      simp only [WordHashWordCoreCalls.normalizedCalls,hl,List.mem_cons,List.not_mem_nil,or_false] at hc
      subst call;exact hh
  | active oc nc oh nh os ns =>
    have hh : DescriptorRep (metadata os) oc oh ∧ DescriptorRep (metadata ns) nc nh:=by simpa only [Rep,hl] using hr
    cases edit with
    | put key value =>
      simpa only [WordHashWordCoreCalls.normalizedCalls,hl] using put_tagged
        (fun lane descriptor=>DescriptorRep (metadata lane) descriptor.cap descriptor.hash) os ns _ oc _ nc oh nh (dualState state) key value hh.1 hh.2
    | erase key =>
      simpa only [WordHashWordCoreCalls.normalizedCalls,hl] using scheduled_erase_tagged
        (fun lane descriptor=>DescriptorRep (metadata lane) descriptor.cap descriptor.hash) os ns _ oc _ nc oh nh (dualState state) key hh.1 hh.2

theorem core_metadata {width : Nat} (limit : Nat) (state : State width) (metadata : Metadata width)
    (edit : Edit width) (hr : Rep state metadata) :
    Every (fun lane descriptor=>DescriptorRep (metadata lane) descriptor.cap descriptor.hash)
      (WordHashWordCoreCalls.calls limit state edit) := by
  unfold WordHashWordCoreCalls.calls
  rw [(WordHashWordArenaCore.normalize_refinement state).1]
  exact normalized_metadata limit _ metadata edit (normalize_rep state metadata hr)

def annotate {width : Nat} (metadata : Metadata width) (calls : List (WordHashWordBankCalls.Call width)) :=
  calls.map (fun call=>(metadata call.lane,call))

theorem annotate_projection {width : Nat} (metadata : Metadata width) (calls : List (WordHashWordBankCalls.Call width)) :
    (annotate metadata calls).map Prod.snd=calls := by
  simp only [annotate,List.map_map,Function.comp_def,List.map_id']

theorem annotate_rep {width : Nat} (metadata : Metadata width) (calls : List (WordHashWordBankCalls.Call width))
    (hr : Every (fun lane descriptor=>DescriptorRep (metadata lane) descriptor.cap descriptor.hash) calls) :
    ∀ pair∈annotate metadata calls,DescriptorRep pair.1 pair.2.cap pair.2.hash := by
  intro pair hp
  rcases List.mem_map.mp hp with ⟨call,hc,rfl⟩
  exact hr call hc

def stepPairs {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (fixed : WordHashSeedFixed.Fixed width)
    (edit : Edit width) (raw : Word width) :=
  annotate (WordHashSeedFixed.read (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).2)
    (WordHashWordControllerCalls.stepCalls limit state edit ((WordHashSeedProducer.produce hw state (WordHashSeedFixed.read fixed) raw).map Prod.snd))

theorem step_pairs_rep {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (fixed : WordHashSeedFixed.Fixed width)
    (edit : Edit width) (raw : Word width) (contents : Nat → Option Nat) (ho : Owned limit.val state)
    (hv : WordHashResizeMode.Valid (view limit.val state) contents) (hm : Rep state (WordHashSeedFixed.read fixed)) :
    ∀ pair∈stepPairs hw limit state fixed edit raw,DescriptorRep pair.1 pair.2.cap pair.2.hash := by
  have hp:=WordHashSeedProducer.word_prepare_rep limit state (WordHashSeedFixed.read fixed)
    (WordHashSeedProducer.produce hw state (WordHashSeedFixed.read fixed) raw) contents ho hv hm
    (WordHashSeedProducer.produced_rep hw state (WordHashSeedFixed.read fixed) raw)
  have hr:=(WordHashSeedFixed.step_projection hw limit state fixed edit raw).2
  unfold stepPairs
  rw [hr]
  unfold WordHashWordControllerCalls.stepCalls
  cases he : (WordHashWordPreparation.prepare limit state
      ((WordHashSeedProducer.produce hw state (WordHashSeedFixed.read fixed) raw).map Prod.snd)).1 with
  | none => intro pair hh;cases hh
  | some prepared =>
    simp only [he,WordHashSeedProducer.OptionalRep] at hp
    exact annotate_rep _ _ (core_metadata limit.val prepared _ edit hp)

def historyPairs {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (fixed : WordHashSeedFixed.Fixed width) :
    List (WordHashSeedProducerHistory.Input width) → List (Params width × WordHashWordBankCalls.Call width)
  | [] => []
  | (edit,raw)::rest =>
    let next:=WordHashSeedFixed.fixedStep hw limit state fixed edit raw
    stepPairs hw limit state fixed edit raw ++ historyPairs hw limit next.1.state next.2 rest

theorem history_pairs_projection {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (fixed : WordHashSeedFixed.Fixed width)
    (inputs : List (WordHashSeedProducerHistory.Input width)) :
    (historyPairs hw limit state fixed inputs).map Prod.snd=
      WordHashWordControllerCalls.historyCalls limit state
        (WordHashSeededRequest.encode (WordHashSeedFixed.fixedTrace hw limit state fixed inputs)) := by
  induction inputs generalizing state fixed with
  | nil => rfl
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    simp only [historyPairs,List.map_append,stepPairs,annotate_projection]
    rw [ih]
    simp only [WordHashSeedFixed.fixedTrace,WordHashSeededRequest.encode,List.map,WordHashWordControllerCalls.historyCalls]
    rw [←WordHashSeedProducerHistory.supply_encode hw state (WordHashSeedFixed.read fixed) raw]
    rfl

theorem history_pairs_rep {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (fixed : WordHashSeedFixed.Fixed width)
    (inputs : List (WordHashSeedProducerHistory.Input width)) (contents : Nat → Option Nat) (ho : Owned limit.val state)
    (hv : WordHashResizeMode.Valid (view limit.val state) contents) (hb : WordHashCapacity.Budget (view limit.val state))
    (hm : Rep state (WordHashSeedFixed.read fixed)) :
    ∀ pair∈historyPairs hw limit state fixed inputs,DescriptorRep pair.1 pair.2.cap pair.2.hash := by
  induction inputs generalizing state fixed contents with
  | nil => intro pair hh;cases hh
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    have hh:=step_pairs_rep hw limit state fixed edit raw contents ho hv hm
    have hp:=WordHashWordPreparation.step_correct limit state edit
      ((WordHashSeedProducer.produce hw state (WordHashSeedFixed.read fixed) raw).map Prod.snd) ho contents hv hb
    have hr:=WordHashSeedProducer.step_rep hw limit state (WordHashSeedFixed.read fixed) edit raw contents ho hv hb hm
    have he:=WordHashSeedFixed.step_projection hw limit state fixed edit raw
    have hnew : Rep (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).1.state
        (WordHashSeedFixed.read (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).2):=by rw [he.1,he.2];exact hr
    have ht:=ih (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).1.state
      (WordHashSeedFixed.fixedStep hw limit state fixed edit raw).2 _ hp.1 hp.2.1 hp.2.2.1 hnew
    intro pair hm
    rcases List.mem_append.mp hm with hm|hm
    · exact hh pair hm
    · exact ht pair hm

theorem initialized_measured_bank_trace {width : Nat} (hw : 0<width) (limit : Word width)
    (memory : Word width → Word width) (initialRaw : Word width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val memory (WordHashSeededRequest.initialHash (sample hw initialRaw))=some state ∧
      let fixed:=WordHashSeedFixed.initialFixed hw (sample hw initialRaw)
      let pairs:=historyPairs hw limit state fixed inputs
      let requests:=WordHashSeededRequest.encode (WordHashSeedFixed.fixedTrace hw limit state fixed inputs)
      let calls:=WordHashWordControllerCalls.historyCalls limit state requests
      pairs.map Prod.snd=calls ∧
      (∀ pair∈pairs,DescriptorRep pair.1 pair.2.cap pair.2.hash) ∧
      (∀ pair∈pairs,(WordHashCallHashWork.execute pair.1 pair.2).bank=(WordHashCallHashWork.reference pair.2).1 ∧
        (WordHashCallHashWork.execute pair.1 pair.2).accepted=(WordHashCallHashWork.reference pair.2).2) ∧
      WordHashCallHashWork.measuredCharge pairs=charge calls+12*(flatten calls).length ∧
      WordHashCallHashWork.hashCount pairs=(flatten calls).length ∧
      WordHashCallHashWork.hashCount pairs≤40*inputs.length ∧
      WordHashCallHashWork.measuredCharge pairs≤charge calls+480*inputs.length := by
  obtain ⟨state,hi,ho,hv,hb⟩:=WordHashArenaInitialized.initial_correct limit.val memory (WordHashSeededRequest.initialHash (sample hw initialRaw)) hl hspace
  have hwidth:=WordHashSeededRequest.arena_width limit hl hspace
  have hm:=initial_rep limit.val hw memory (sample hw initialRaw) state hwidth hi
  rw [←WordHashSeedFixed.read_initial hw (sample hw initialRaw)] at hm
  let fixed:=WordHashSeedFixed.initialFixed hw (sample hw initialRaw)
  have hr:=history_pairs_rep hw limit state fixed inputs (fun _=>none) ho hv hb hm
  have he:=history_pairs_projection hw limit state fixed inputs
  have hc:=WordHashCallHashWork.charge_refinement (historyPairs hw limit state fixed inputs) hr
  rw [he] at hc
  have hcost:=WordHashWordControllerCalls.history_work_count limit state
    (WordHashSeededRequest.encode (WordHashSeedFixed.fixedTrace hw limit state fixed inputs)) (fun _=>none) ho hv hb
  have hlen : (WordHashSeedFixed.fixedTrace hw limit state fixed inputs).length=inputs.length:=by
    rw [WordHashSeedFixed.trace_projection]
    exact WordHashSeedProducerHistory.rawTrace_length hw limit state (WordHashSeedFixed.read fixed) inputs
  have hn : (WordHashWordControllerCalls.historyCalls limit state
      (WordHashSeededRequest.encode (WordHashSeedFixed.fixedTrace hw limit state fixed inputs))).length≤10*inputs.length := by
    simpa only [WordHashSeededRequest.encode,List.length_map,hlen] using hcost.2
  have hflat:=WordHashCallHashWork.flatten_length_le (WordHashWordControllerCalls.historyCalls limit state
    (WordHashSeededRequest.encode (WordHashSeedFixed.fixedTrace hw limit state fixed inputs)))
  dsimp only [fixed] at *
  refine ⟨state,hi,he,hr,?_,hc.1,hc.2,?_,?_⟩
  · intro pair hh
    have hp:=WordHashCallHashWork.call_refinement pair.1 pair.2 (hr pair hh)
    exact ⟨hp.1,hp.2.1⟩
  · rw [hc.2]
    omega
  · rw [hc.1]
    omega

end DynamicLexBFS.WordHashCallMetadata
