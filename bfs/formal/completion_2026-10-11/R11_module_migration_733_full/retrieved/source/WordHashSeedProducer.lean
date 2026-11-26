module
public import WordHashSeedMetadata

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashSeedProducer
open WordHashLookupPacket WordHashArenaMode WordHashMultiplyShift WordHashSeedMetadata
open WordHashWordEpochHistory

def candidate {width : Nat} (hw : 0<width) (bits : Nat) (seed : Seed width) :
    Option (Params width × WordHashWordPreparation.Request width) :=
  (WordHashSeededRequest.make bits seed).map (fun request=>(params hw bits seed,request))

def ProvidedRep {width : Nat} : Option (Params width × WordHashWordPreparation.Request width) → Prop
  | none => True
  | some (metadata,request) => DescriptorRep metadata request.capacity.val request.hash

theorem candidate_rep {width : Nat} (hw : 0<width) (bits : Nat) (seed : Seed width) :
    ProvidedRep (candidate hw bits seed) := by
  unfold candidate WordHashSeededRequest.make
  split
  · rename_i good
    exact params_rep hw bits seed good
  · exact True.intro

theorem candidate_supply {width : Nat} (hw : 0<width) (bits : Nat) (seed : Seed width) :
    (candidate hw bits seed).map Prod.snd=WordHashSeededRequest.make bits seed := by
  unfold candidate
  cases he : WordHashSeededRequest.make bits seed <;> rfl

def select {width : Nat} (state : State width) (metadata : Metadata width) : Option Nat :=
  let current:=normalize state
  match current.layout with
  | .active _ _ _ _ _ _ => none
  | .single cap _ slot =>
    if current.count.val=cap then some ((metadata slot).bits.val+1)
    else if 8≤cap ∧ 4*current.count.val≤cap then some ((metadata slot).bits.val-1) else none

def wanted {width : Nat} (state : State width) : Option Nat :=
  let current:=normalize state
  match current.layout with
  | .active _ _ _ _ _ _ => none
  | .single cap _ _ => WordHashLazySchedule.target current.count.val cap

theorem single_capacity_bound {width : Nat} (limit : Nat) (state : State width) (cap : Nat)
    (bucketHash : Word width → Fin cap) (slot : Bool) (hl : state.layout=.single cap bucketHash slot)
    (ho : Owned limit state) : cap≤limit := by
  have hc:=ho.2.2
  rw [hl] at hc
  have hb : (WordHashArena.get state.arena slot).val≤limit:=by
    cases slot
    · exact ho.1.1
    · exact ho.1.2
  exact hc.2.1 ▸ hb

theorem selection_correct {width : Nat} (limit : Nat) (state : State width) (metadata : Metadata width)
    (ho : Owned limit state) (hr : Rep state metadata) :
    (select state metadata).map (fun bits=>2^bits)=wanted state ∧
      ∀ bits,select state metadata=some bits → 2≤bits ∧ bits<width := by
  have hn:=normalize_owned limit state ho
  have hm:=normalize_rep state metadata hr
  unfold select wanted
  generalize he : normalize state=current at hn hm ⊢
  rcases current with ⟨arena,layout,head,count,otherHead,otherCount⟩
  cases layout with
  | active oc nc oh nh os ns => exact ⟨rfl,by intro bits hb;cases hb⟩
  | single cap bucketHash slot =>
    let s : State width:=⟨arena,.single cap bucketHash slot,head,count,otherHead,otherCount⟩
    have hbnd:=single_capacity_bound limit s cap bucketHash slot rfl hn
    change DescriptorRep (metadata slot) cap bucketHash at hm
    have hb:=hm.1
    have hbw:=hm.2.1
    have hcap:=hm.2.2.2.1
    have hfour : 4≤cap:=by rw [hcap];exact Nat.pow_le_pow_right (by decide : 0<2) hb
    dsimp only
    have htarget : WordHashLazySchedule.target count.val cap=WordHashMigrationBatch.target count.val cap:=rfl
    rw [htarget]
    unfold WordHashMigrationBatch.target
    by_cases hg : count.val=cap
    · have hdouble : 2^((metadata slot).bits.val+1)=2*cap:=by rw [Nat.pow_succ,hcap];omega
      have hfits : (metadata slot).bits.val+1<width:=by
        have hspace:=hn.2.1
        have hp : 2^((metadata slot).bits.val+1)<2^width:=by rw [hdouble];omega
        exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hp
      simp only [hg,ite_true,Option.map_some,Nat.max_eq_right (by omega : 4≤2*cap)]
      refine ⟨congrArg some hdouble,?_⟩
      intro bits heq
      have hx:=Option.some.inj heq
      rw [←hx]
      exact ⟨by omega,hfits⟩
    · simp only [hg,ite_false]
      by_cases hs : 8≤cap ∧ 4*count.val≤cap
      · have hthree : 3≤(metadata slot).bits.val:=by
          by_cases hh : 3≤(metadata slot).bits.val
          · exact hh
          · have hx : (metadata slot).bits.val=2:=by omega
            have hc:=hs.1
            rw [hcap,hx] at hc
            change 8≤4 at hc
            omega
        have hp : cap=2^((metadata slot).bits.val-1)*2:=by
          rw [hcap,←Nat.pow_succ]
          congr 1
          omega
        have hhalf : 2^((metadata slot).bits.val-1)=cap/2:=by rw [hp,Nat.mul_div_cancel _ (by decide : 0<2)]
        simp only [hs]
        refine ⟨congrArg some hhalf,?_⟩
        intro bits heq
        have hx:=Option.some.inj heq
        rw [←hx]
        exact ⟨by omega,by omega⟩
      · simp only [hs,ite_false,Option.map_none]
        exact ⟨True.intro,by intro bits heq;cases heq⟩

def produce {width : Nat} (hw : 0<width) (state : State width) (metadata : Metadata width) (raw : Word width) :=
  (select state metadata).bind (fun bits=>candidate hw bits (sample hw raw))

theorem produced_rep {width : Nat} (hw : 0<width) (state : State width) (metadata : Metadata width) (raw : Word width) :
    ProvidedRep (produce hw state metadata raw) := by
  unfold produce
  cases he : select state metadata with
  | none => exact True.intro
  | some bits => exact candidate_rep hw bits (sample hw raw)

theorem produce_matches_target {width : Nat} (hw : 0<width) (limit : Nat) (state : State width)
    (metadata : Metadata width) (raw : Word width) (ho : Owned limit state) (hr : Rep state metadata) :
    ((produce hw state metadata raw).map (fun pair=>pair.2.capacity.val))=wanted state := by
  have hs:=selection_correct limit state metadata ho hr
  unfold produce
  cases he : select state metadata with
  | none => simpa only [he,Option.bind_none,Option.map_none] using hs.1
  | some bits =>
    have hg:=hs.2 bits he
    have ht:=hs.1
    rw [he] at ht
    change ((candidate hw bits (sample hw raw)).map (fun pair=>pair.2.capacity.val))=wanted state
    unfold candidate WordHashSeededRequest.make
    rw [dite_eq_left hg]
    exact ht

def after {width : Nat} (metadata : Metadata width)
    (made : Option (Params width × WordHashWordPreparation.Request width))
    (creation : Option (Bool × WordHashArenaEpoch.Descriptor width)) : Metadata width :=
  match creation with
  | none => metadata
  | some (lane,_) => match made with
    | none => metadata
    | some (next,_) => write metadata lane next

def OptionalRep {width : Nat} (metadata : Metadata width) : Option (State width) → Prop
  | none => True
  | some state => Rep state metadata

theorem raw_prepare_rep {width : Nat} (limit : Nat) (state : State width) (metadata : Metadata width)
    (made : Option (Params width × WordHashWordPreparation.Request width))
    (ho : Owned limit state) (hm : Rep state metadata) (hp : ProvidedRep made) :
    OptionalRep (after metadata made (WordHashArenaEpoch.prepareBirth limit state (made.map (fun pair=>WordHashWordPreparation.decode pair.2))))
      (WordHashArenaController.prepare limit state (made.map (fun pair=>WordHashWordPreparation.decode pair.2))) := by
  have hown:=normalize_owned limit state ho
  have hmeta:=normalize_rep state metadata hm
  unfold WordHashArenaEpoch.prepareBirth WordHashArenaController.prepare
  dsimp only
  generalize he : normalize state=current at hown hmeta ⊢
  rcases current with ⟨arena,layout,head,count,otherHead,otherCount⟩
  cases layout with
  | active oc nc oh nh os ns => exact hmeta
  | single cap bucketHash slot =>
    let s : State width:=⟨arena,.single cap bucketHash slot,head,count,otherHead,otherCount⟩
    cases ht : WordHashLazySchedule.target count.val cap with
    | none => simpa only [ht,WordHashArenaEpoch.birth,ite_true,after,OptionalRep] using hmeta
    | some destination =>
      simp only [ht]
      cases made with
      | none => exact True.intro
      | some pair =>
        rcases pair with ⟨next,request⟩
        simp only [Option.map_some]
        by_cases hd : request.capacity.val=destination
        · subst destination
          simp only [WordHashWordPreparation.decode,ite_true]
          cases hr : WordHashArena.reserve limit request.capacity.val arena with
          | none => exact True.intro
          | some allocated =>
            rcases allocated with ⟨newArena,newSlot⟩
            have hnew:=WordHashArenaEntry.enter_owned limit s cap bucketHash slot rfl hown
              (WordHashWordPreparation.decode request) newArena newSlot hr
            have hne : slot≠newSlot:=hnew.2.2.2.2.1
            have hb:=WordHashArenaEpoch.birth_enter cap s bucketHash slot newSlot
              (WordHashWordPreparation.decode request) newArena rfl hne
            dsimp only [s] at hb
            dsimp only [WordHashWordPreparation.decode] at hb ⊢
            rw [hb]
            apply normalize_rep
            exact enter_rep s metadata cap bucketHash slot newSlot (WordHashWordPreparation.decode request) newArena next rfl hmeta hp hne
        · simp only [WordHashWordPreparation.decode,hd,ite_false,OptionalRep]

theorem word_prepare_rep {width : Nat} (limit : Word width) (state : State width) (metadata : Metadata width)
    (made : Option (Params width × WordHashWordPreparation.Request width)) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hm : Rep state metadata) (hp : ProvidedRep made) :
    OptionalRep (after metadata made (wordBirth limit state (made.map Prod.snd)))
      (WordHashWordPreparation.prepare limit state (made.map Prod.snd)).1 := by
  rw [word_birth_refinement limit state (made.map Prod.snd) contents ho hv,
    (WordHashWordPreparation.prepare_refinement limit state (made.map Prod.snd) ho contents hv).1]
  simpa only [Option.map_map,Function.comp_def] using raw_prepare_rep limit.val state metadata made ho hm hp

theorem word_execute_rep {width : Nat} (limit : Nat) (state : State width) (metadata : Metadata width)
    (edit : WordHashResizeMode.Edit width) (contents : Nat → Option Nat)
    (ho : Owned limit state) (hv : WordHashResizeMode.Valid (view limit state) contents) (hm : Rep state metadata) :
    Rep (WordHashWordArenaCore.execute limit state edit).state metadata := by
  have he:=congrArg (fun result=>result.2.1) (WordHashWordArenaCore.refinement limit state edit ho contents hv).1
  dsimp only at he
  rw [he]
  exact core_rep limit state metadata edit hm

theorem word_step_rep {width : Nat} (limit : Word width) (state : State width) (metadata : Metadata width)
    (edit : WordHashResizeMode.Edit width) (made : Option (Params width × WordHashWordPreparation.Request width))
    (contents : Nat → Option Nat) (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) (hm : Rep state metadata) (hp : ProvidedRep made) :
    Rep (WordHashWordPreparation.step limit state edit (made.map Prod.snd)).state
      (after metadata made (wordBirth limit state (made.map Prod.snd))) := by
  have ht:=word_prepare_rep limit state metadata made contents ho hv hm hp
  have href:=(WordHashWordPreparation.prepare_refinement limit state (made.map Prod.snd) ho contents hv).1
  cases he : (WordHashWordPreparation.prepare limit state (made.map Prod.snd)).1 with
  | none =>
    have hbirth : wordBirth limit state (made.map Prod.snd)=none:=by
      unfold wordBirth
      rw [he]
      rfl
    simpa only [WordHashWordPreparation.step,he,hbirth,after] using hm
  | some prepared =>
    have hraw : WordHashArenaController.prepare limit.val state ((made.map Prod.snd).map WordHashWordPreparation.decode)=some prepared:=href.symm.trans he
    have hdomain:=WordHashArenaController.prepare_sound limit.val state ho contents hv hb _ prepared hraw
    simp only [he,OptionalRep] at ht
    simpa only [WordHashWordPreparation.step,he] using word_execute_rep limit.val prepared _ edit contents hdomain.1 hdomain.2.1 ht

def step {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (metadata : Metadata width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width) : WordHashWordArenaCore.Outcome width × Metadata width :=
  let made:=produce hw state metadata raw
  let supply:=made.map Prod.snd
  (WordHashWordPreparation.step limit state edit supply,after metadata made (wordBirth limit state supply))

theorem step_rep {width : Nat} (hw : 0<width) (limit : Word width) (state : State width) (metadata : Metadata width)
    (edit : WordHashResizeMode.Edit width) (raw : Word width) (contents : Nat → Option Nat)
    (ho : Owned limit.val state) (hv : WordHashResizeMode.Valid (view limit.val state) contents)
    (hb : WordHashCapacity.Budget (view limit.val state)) (hm : Rep state metadata) :
    Rep (step hw limit state metadata edit raw).1.state (step hw limit state metadata edit raw).2 :=
  word_step_rep limit state metadata edit (produce hw state metadata raw) contents ho hv hb hm (produced_rep hw state metadata raw)

end DynamicLexBFS.WordHashSeedProducer
