module
public import WordHashSeedProducer

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashSeedProducerHistory
open WordHashLookupPacket WordHashArenaMode WordHashMultiplyShift WordHashSeedMetadata WordHashSeedProducer
open WordHashSeededRequest WordHashSeededHistory WordHashArenaEpoch WordHashWordEpochHistory
open WordHashResizeMode (Edit)

abbrev Input (width : Nat) := Edit width × Word width

theorem supply_encode {width : Nat} (hw : 0<width) (state : State width) (metadata : Metadata width) (raw : Word width) :
    (produce hw state metadata raw).map Prod.snd=
      make ((select state metadata).getD 0) (sample hw raw) := by
  unfold produce
  cases he : select state metadata with
  | none =>
    change (none : Option (WordHashWordPreparation.Request width))=make 0 (sample hw raw)
    unfold make
    rw [dite_eq_right (by omega : ¬(2≤0 ∧ 0<width))]
  | some bits => exact candidate_supply hw bits (sample hw raw)

def run {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (metadata : Metadata width) :
    List (Input width) → State width × Metadata width
  | [] => (state,metadata)
  | (edit,raw)::rest =>
    let next:=step hw limit state metadata edit raw
    run hw limit next.1.state next.2 rest

def rawTrace {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (metadata : Metadata width) :
    List (Input width) → List (WordHashSeededRequest.Input width)
  | [] => []
  | (edit,raw)::rest =>
    let next:=step hw limit state metadata edit raw
    (edit,(select state metadata).getD 0,sample hw raw)::rawTrace hw limit next.1.state next.2 rest

theorem rawTrace_length {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (metadata : Metadata width)
    (inputs : List (Input width)) : (rawTrace hw limit state metadata inputs).length=inputs.length := by
  induction inputs generalizing state metadata with
  | nil => rfl
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    simp only [rawTrace,List.length_cons]
    rw [ih]

theorem actual_projection {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (metadata : Metadata width)
    (inputs : List (Input width)) :
    (run hw limit state metadata inputs).1=
      (WordHashArenaSlotController.wordDrive limit state (WordHashSeededRequest.encode (rawTrace hw limit state metadata inputs))).1 := by
  induction inputs generalizing state metadata with
  | nil => rfl
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    rw [run,rawTrace]
    rw [ih]
    simp only [WordHashSeededRequest.encode,List.map,WordHashArenaSlotController.wordDrive]
    rw [←supply_encode hw state metadata raw]
    rfl

theorem run_rep {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (metadata : Metadata width)
    (inputs : List (Input width)) (contents : Nat → Option Nat) (ho : Owned limit.val state)
    (hv : WordHashResizeMode.Valid (view limit.val state) contents) (hb : WordHashCapacity.Budget (view limit.val state))
    (hm : Rep state metadata) : Rep (run hw limit state metadata inputs).1 (run hw limit state metadata inputs).2 := by
  induction inputs generalizing state metadata contents with
  | nil => exact hm
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    have hp:=WordHashWordPreparation.step_correct limit state edit ((produce hw state metadata raw).map Prod.snd) ho contents hv hb
    have hr:=step_rep hw limit state metadata edit raw contents ho hv hb hm
    exact ih _ _ _ hp.1 hp.2.1 hp.2.2.1 hr

def Targets {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (metadata : Metadata width) :
    List (Input width) → Prop
  | [] => True
  | (edit,raw)::rest =>
    ((produce hw state metadata raw).map (fun pair=>pair.2.capacity.val))=wanted state ∧
    let next:=step hw limit state metadata edit raw
    Targets hw limit next.1.state next.2 rest

theorem run_targets {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (metadata : Metadata width)
    (inputs : List (Input width)) (contents : Nat → Option Nat) (ho : Owned limit.val state)
    (hv : WordHashResizeMode.Valid (view limit.val state) contents) (hb : WordHashCapacity.Budget (view limit.val state))
    (hm : Rep state metadata) : Targets hw limit state metadata inputs := by
  induction inputs generalizing state metadata contents with
  | nil => exact True.intro
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    have hp:=WordHashWordPreparation.step_correct limit state edit ((produce hw state metadata raw).map Prod.snd) ho contents hv hb
    have hr:=step_rep hw limit state metadata edit raw contents ho hv hb hm
    exact ⟨produce_matches_target hw limit.val state metadata raw ho hm,ih _ _ _ hp.1 hp.2.1 hp.2.2.1 hr⟩

theorem initialized_automatic_producer {width : Nat} (hw : 0<width) (limit : Word width)
    (memory : Word width → Word width) (initialRaw : Word width) (inputs : List (Input width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val memory (initialHash (sample hw initialRaw))=some state ∧
      let metadata:=initialMeta hw (sample hw initialRaw)
      let trace:=rawTrace hw limit state metadata inputs
      let requests:=WordHashSeededRequest.encode trace
      let specs:=collectSpecs limit 1 state (initialSpecs (sample hw initialRaw)) trace
      Rep (run hw limit state metadata inputs).1 (run hw limit state metadata inputs).2 ∧
      (run hw limit state metadata inputs).1=(WordHashArenaSlotController.wordDrive limit state requests).1 ∧
      Targets hw limit state metadata inputs ∧
      BoundCatalog (collect limit 1 state initialNames (initialCatalog (initialHash (sample hw initialRaw))) requests).2 specs ∧
      (∀ entry∈WordHashWordCallEpochHistory.history limit 1 state initialNames requests,
        ∃ spec,specs entry.1=some spec ∧ Matches spec ⟨entry.2.cap,entry.2.hash⟩) ∧
      WordHashWordControllerCalls.historyWork limit state requests≤2528*inputs.length+
        WordHashWordBankCalls.charge (WordHashWordControllerCalls.historyCalls limit state requests) ∧
      (WordHashWordControllerCalls.historyCalls limit state requests).length≤10*inputs.length := by
  obtain ⟨state,hi,ho,hv,hb⟩:=WordHashArenaInitialized.initial_correct limit.val memory (initialHash (sample hw initialRaw)) hl hspace
  have hwidth:=arena_width limit hl hspace
  have hm:=initial_rep limit.val hw memory (sample hw initialRaw) state hwidth hi
  let metadata:=initialMeta hw (sample hw initialRaw)
  let trace:=rawTrace hw limit state metadata inputs
  have hr:=run_rep hw limit state metadata inputs (fun _=>none) ho hv hb hm
  have ht:=run_targets hw limit state metadata inputs (fun _=>none) ho hv hb hm
  have hc:=history_seed_bindings limit 1 state initialNames (initialCatalog (initialHash (sample hw initialRaw)))
    (initialSpecs (sample hw initialRaw)) trace (fun _=>none) ho hv hb (initial_bindings (sample hw initialRaw) hwidth)
  have ha:=WordHashWordCallEpochHistory.history_admitted limit 1 state initialNames (initialCatalog (initialHash (sample hw initialRaw)))
    (WordHashSeededRequest.encode trace) (fun _=>none) ho hv hb
    (initial_tagged limit.val memory (initialHash (sample hw initialRaw)) state hi) (initial_fresh (initialHash (sample hw initialRaw)))
  have hcost:=WordHashWordControllerCalls.history_work_count limit state (WordHashSeededRequest.encode trace) (fun _=>none) ho hv hb
  have hlen : trace.length=inputs.length:=rawTrace_length hw limit state metadata inputs
  simp only [WordHashSeededRequest.encode,List.length_map] at hcost
  rw [hlen] at hcost
  refine ⟨state,hi,hr,actual_projection hw limit state metadata inputs,ht,hc,?_,hcost.1,hcost.2⟩
  intro entry he
  exact hc entry.1 ⟨entry.2.cap,entry.2.hash⟩ (ha entry he)

theorem select_aligned {width : Nat} (limit : Nat) (left right : State width) (lm rm : Metadata width)
    (hc : WordHashArenaSlots.Aligned limit left right) (hlm : Rep left lm) (hrm : Rep right rm) :
    select left lm=select right rm := by
  have ha:=WordHashArenaSlots.normalize_aligned limit left right hc
  have hlmeta:=normalize_rep left lm hlm
  have hrmeta:=normalize_rep right rm hrm
  unfold select
  generalize hel : normalize left=l at ha hlmeta ⊢
  generalize her : normalize right=r at ha hrmeta ⊢
  have hshape:=ha.2.2
  cases hl : l.layout with
  | active oc nc oh nh os ns =>
    cases hr : r.layout with
    | single cap bucketHash slot => simp only [WordHashArenaSlots.Shape,hl,hr] at hshape
    | active roc rnc roh rnh ros rns => simp only [hl,hr]
  | single cap bucketHash slot =>
    cases hr : r.layout with
    | active oc nc oh nh os ns => simp only [WordHashArenaSlots.Shape,hl,hr] at hshape
    | single rcap rhash rslot =>
      simp only [WordHashArenaSlots.Shape,hl,hr] at hshape
      obtain ⟨hcap,hslot,hbank⟩:=hshape
      subst rcap;subst rslot
      have hcount : l.count.val=r.count.val:=hbank.1
      have lrep : DescriptorRep (lm slot) cap bucketHash:=by simpa only [Rep,hl] using hlmeta
      have rrep : DescriptorRep (rm slot) cap rhash:=by simpa only [Rep,hr] using hrmeta
      have hp : 2^(lm slot).bits.val=2^(rm slot).bits.val:=lrep.2.2.2.1.symm.trans rrep.2.2.2.1
      have hbits : (lm slot).bits.val=(rm slot).bits.val:=by
        have hle:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq hp)
        have hge:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq hp.symm)
        omega
      simp only [hl,hr,hcount,hbits]

theorem automatic_supplies {width : Nat} (hw : 0<width) (limit : Nat) (left right : State width) (lm rm : Metadata width)
    (lr rr : Word width) (hc : WordHashArenaSlots.Aligned limit left right) (hlm : Rep left lm) (hrm : Rep right rm) :
    WordHashArenaSlotController.Supplies
      (((produce hw left lm lr).map Prod.snd).map WordHashWordPreparation.decode)
      (((produce hw right rm rr).map Prod.snd).map WordHashWordPreparation.decode) := by
  rw [supply_encode hw left lm lr,supply_encode hw right rm rr,select_aligned limit left right lm rm hc hlm hrm]
  exact make_supplies _ (sample hw lr) (sample hw rr)

abbrev PairedInput (width : Nat) := Edit width × Word width × Word width

def leftWords {width : Nat} (inputs : List (PairedInput width)) : List (Input width) :=
  inputs.map (fun input=>(input.1,input.2.1))

def rightWords {width : Nat} (inputs : List (PairedInput width)) : List (Input width) :=
  inputs.map (fun input=>(input.1,input.2.2))

def pairTrace {width : Nat} (hw : 0<width) (limit : Word width) (left right : State width) (lm rm : Metadata width) :
    List (PairedInput width) → List (WordHashSeededHistory.PairedInput width)
  | [] => []
  | (edit,lr,rr)::rest =>
    let ln:=step hw limit left lm edit lr
    let rn:=step hw limit right rm edit rr
    (edit,(select left lm).getD 0,sample hw lr,sample hw rr)::pairTrace hw limit ln.1.state rn.1.state ln.2 rn.2 rest

theorem pairTrace_length {width : Nat} (hw : 0<width) (limit : Word width) (left right : State width) (lm rm : Metadata width)
    (inputs : List (PairedInput width)) : (pairTrace hw limit left right lm rm inputs).length=inputs.length := by
  induction inputs generalizing left right lm rm with
  | nil => rfl
  | cons input rest ih =>
    rcases input with ⟨edit,lr,rr⟩
    simp only [pairTrace,List.length_cons]
    rw [ih]

theorem trace_pairing {width : Nat} (hw : 0<width) (limit : Word width) (left right : State width) (lm rm : Metadata width)
    (inputs : List (PairedInput width)) (cl cr : Nat → Option Nat)
    (hol : Owned limit.val left) (hor : Owned limit.val right)
    (hvl : WordHashResizeMode.Valid (view limit.val left) cl) (hvr : WordHashResizeMode.Valid (view limit.val right) cr)
    (hbl : WordHashCapacity.Budget (view limit.val left)) (hbr : WordHashCapacity.Budget (view limit.val right))
    (hc : WordHashArenaSlots.Aligned limit.val left right) (hlm : Rep left lm) (hrm : Rep right rm) :
    WordHashSeededHistory.leftRaw (pairTrace hw limit left right lm rm inputs)=rawTrace hw limit left lm (leftWords inputs) ∧
    WordHashSeededHistory.rightRaw (pairTrace hw limit left right lm rm inputs)=rawTrace hw limit right rm (rightWords inputs) := by
  induction inputs generalizing left right lm rm cl cr with
  | nil => exact ⟨rfl,rfl⟩
  | cons input rest ih =>
    rcases input with ⟨edit,lr,rr⟩
    have hs:=automatic_supplies hw limit.val left right lm rm lr rr hc hlm hrm
    have ha:=WordHashArenaSlotController.word_step_aligned limit left right edit
      ((produce hw left lm lr).map Prod.snd) ((produce hw right rm rr).map Prod.snd)
      cl cr hol hor hvl hvr hbl hbr hc hs
    have lp:=WordHashWordPreparation.step_correct limit left edit ((produce hw left lm lr).map Prod.snd) hol cl hvl hbl
    have rp:=WordHashWordPreparation.step_correct limit right edit ((produce hw right rm rr).map Prod.snd) hor cr hvr hbr
    have lrep:=step_rep hw limit left lm edit lr cl hol hvl hbl hlm
    have rrep:=step_rep hw limit right rm edit rr cr hor hvr hbr hrm
    have hh:=ih (step hw limit left lm edit lr).1.state (step hw limit right rm edit rr).1.state
      (step hw limit left lm edit lr).2 (step hw limit right rm edit rr).2 _ _
      lp.1 rp.1 lp.2.1 rp.2.1 lp.2.2.1 rp.2.2.1 ha.2.1 lrep rrep
    have hselect:=select_aligned limit.val left right lm rm hc hlm hrm
    constructor
    · simpa only [WordHashSeededHistory.leftRaw,pairTrace,rawTrace,leftWords,List.map] using
        congrArg (fun tail=>(edit,(select left lm).getD 0,sample hw lr)::tail) hh.1
    · simpa only [WordHashSeededHistory.rightRaw,pairTrace,rawTrace,rightWords,List.map,hselect] using
        congrArg (fun tail=>(edit,(select right rm).getD 0,sample hw rr)::tail) hh.2

theorem initialized_automatic_paired {width : Nat} (hw : 0<width) (limit : Word width)
    (lm rm : Word width → Word width) (lr rr : Word width) (inputs : List (PairedInput width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ left right,WordHashArenaInitialized.initial limit.val lm (initialHash (sample hw lr))=some left ∧
      WordHashArenaInitialized.initial limit.val rm (initialHash (sample hw rr))=some right ∧
      let lmeta:=initialMeta hw (sample hw lr)
      let rmeta:=initialMeta hw (sample hw rr)
      let pairs:=pairTrace hw limit left right lmeta rmeta inputs
      let requests:=pairedEncode pairs
      WordHashSeededHistory.leftRaw pairs=rawTrace hw limit left lmeta (leftWords inputs) ∧
      WordHashSeededHistory.rightRaw pairs=rawTrace hw limit right rmeta (rightWords inputs) ∧
      WordHashWordCallEpochHistory.Matched
        (WordHashWordCallEpochHistory.history limit 1 left initialNames (WordHashArenaSlotController.wordLeftInputs requests))
        (WordHashWordCallEpochHistory.history limit 1 right initialNames (WordHashArenaSlotController.wordRightInputs requests)) ∧
      (∀ entry∈WordHashWordCallEpochHistory.history limit 1 left initialNames (WordHashArenaSlotController.wordLeftInputs requests),∃ spec,
        collectSpecs limit 1 left (initialSpecs (sample hw lr)) (WordHashSeededHistory.leftRaw pairs) entry.1=some spec ∧ Matches spec ⟨entry.2.cap,entry.2.hash⟩) ∧
      (∀ entry∈WordHashWordCallEpochHistory.history limit 1 right initialNames (WordHashArenaSlotController.wordRightInputs requests),∃ spec,
        collectSpecs limit 1 right (initialSpecs (sample hw rr)) (WordHashSeededHistory.rightRaw pairs) entry.1=some spec ∧ Matches spec ⟨entry.2.cap,entry.2.hash⟩) ∧
      WordHashWordControllerCalls.historyWork limit left (WordHashArenaSlotController.wordLeftInputs requests)≤2528*inputs.length+
        WordHashWordBankCalls.charge (WordHashWordControllerCalls.historyCalls limit left (WordHashArenaSlotController.wordLeftInputs requests)) ∧
      WordHashWordControllerCalls.historyWork limit right (WordHashArenaSlotController.wordRightInputs requests)≤2528*inputs.length+
        WordHashWordBankCalls.charge (WordHashWordControllerCalls.historyCalls limit right (WordHashArenaSlotController.wordRightInputs requests)) ∧
      (WordHashWordControllerCalls.historyCalls limit left (WordHashArenaSlotController.wordLeftInputs requests)).length≤10*inputs.length ∧
      (WordHashWordControllerCalls.historyCalls limit right (WordHashArenaSlotController.wordRightInputs requests)).length≤10*inputs.length := by
  obtain ⟨left,right,li,ri,hc,hol,hor,hvl,hvr,hbl,hbr⟩:=WordHashArenaSlots.initial_aligned limit.val lm rm (initialHash (sample hw lr)) (initialHash (sample hw rr)) hl hspace
  have hwidth:=arena_width limit hl hspace
  have lrep:=initial_rep limit.val hw lm (sample hw lr) left hwidth li
  have rrep:=initial_rep limit.val hw rm (sample hw rr) right hwidth ri
  let lmeta:=initialMeta hw (sample hw lr)
  let rmeta:=initialMeta hw (sample hw rr)
  let pairs:=pairTrace hw limit left right lmeta rmeta inputs
  have hp:=trace_pairing hw limit left right lmeta rmeta inputs (fun _=>none) (fun _=>none) hol hor hvl hvr hbl hbr hc lrep rrep
  obtain ⟨l,r,li',ri',hm,lb,rb,lc,rc,ln,rn⟩:=initialized_paired_seed_bindings limit lm rm (sample hw lr) (sample hw rr) pairs hl hspace
  have hle : left=l:=Option.some.inj (li.symm.trans li')
  have hre : right=r:=Option.some.inj (ri.symm.trans ri')
  subst l;subst r
  have hlen : pairs.length=inputs.length:=pairTrace_length hw limit left right lmeta rmeta inputs
  rw [hlen] at lc rc ln rn
  exact ⟨left,right,li,ri,hp.1,hp.2,hm,lb,rb,lc,rc,ln,rn⟩

end DynamicLexBFS.WordHashSeedProducerHistory
