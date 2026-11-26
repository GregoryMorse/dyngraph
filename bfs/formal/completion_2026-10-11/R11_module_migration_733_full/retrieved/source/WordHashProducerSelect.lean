module
public import WordHashProducerWords

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashProducerSelect
open WordHashLookupPacket WordHashWordProgram WordHashWordFields WordHashArenaMode WordHashSeedMetadata

def select {width : Nat} (state : State width) (fixed : WordHashSeedFixed.Fixed width) : Option (Word width) × Nat :=
  let normalized:=WordHashWordArenaCore.normalize state
  let current:=normalized.1
  let base:=normalized.2+12
  match current.layout with
  | .active _ _ _ _ _ _ => (none,base+2)
  | .single cap _ slot =>
    let metadata:=if slot then fixed.second else fixed.first
    let context : Context width:=⟨metadata.bits,word width cap,word width 0,current.count⟩
    let machine:=WordHashWordErase.entry (singleState current) (word width 0) current.count (word width 0) (word width 0)
    let same:=test context machine (.equal (.metadata .live) (.metadata .capacity))
    if same.1 then
      let next:=evaluate context machine (.add (.metadata .start) (.literal 1))
      (some next.1,base+same.2+1+next.2+4)
    else
      let low:=test context machine (.less (.metadata .capacity) (.literal 8))
      if low.1 then (none,base+same.2+1+low.2+1+2) else
        let quarter:=WordHashMultiplyShift.high context.capacity 2
        let dense:=test {context with initialized:=quarter.1} machine (.less (.metadata .initialized) (.metadata .live))
        if dense.1 then (none,base+same.2+1+low.2+1+quarter.2+dense.2+1+2) else
          let next:=evaluate context machine (.subtract (.metadata .start) (.literal 1))
          (some next.1,base+same.2+1+low.2+1+quarter.2+dense.2+1+next.2+4)

theorem select_work {width : Nat} (state : State width) (fixed : WordHashSeedFixed.Fixed width) :
    (select state fixed).2≤96 := by
  have hn:=(WordHashWordArenaCore.normalize_refinement state).2
  unfold select
  dsimp only
  split
  · dsimp only;omega
  · rename_i cap bucketHash slot hlayout
    by_cases hg : (WordHashWordArenaCore.normalize state).1.count.val=(word width cap).val
    · simp [test,evaluate,contextGet,hg];omega
    · by_cases hl : (word width cap).val<(word width 8).val
      · simp [test,evaluate,contextGet,hg,hl];omega
      · by_cases hd : (word width ((word width cap).val/4)).val<(WordHashWordArenaCore.normalize state).1.count.val
        · simp [test,evaluate,contextGet,WordHashMultiplyShift.high,hg,hl,hd];omega
        · simp [test,evaluate,contextGet,WordHashMultiplyShift.high,hg,hl,hd];omega

theorem select_refinement {width : Nat} (limit : Nat) (state : State width) (fixed : WordHashSeedFixed.Fixed width)
    (ho : Owned limit state) (hm : Rep state (WordHashSeedFixed.read fixed)) :
    (select state fixed).1=(WordHashSeedProducer.select state (WordHashSeedFixed.read fixed)).map (word width) := by
  have hn:=normalize_owned limit state ho
  have hr:=normalize_rep state (WordHashSeedFixed.read fixed) hm
  unfold select WordHashSeedProducer.select
  dsimp only
  rw [(WordHashWordArenaCore.normalize_refinement state).1]
  generalize he : normalize state=current at hn hr ⊢
  rcases current with ⟨arena,layout,head,count,otherHead,otherCount⟩
  cases layout with
  | active oc nc oh nh os ns => rfl
  | single cap bucketHash slot =>
    let current : State width:=⟨arena,.single cap bucketHash slot,head,count,otherHead,otherCount⟩
    change DescriptorRep (WordHashSeedFixed.read fixed slot) cap bucketHash at hr
    have hc:=WordHashSeedProducer.single_capacity_bound limit current cap bucketHash slot rfl hn
    have hcap : cap<2^width:=by have h:=hn.2.1;omega
    have height : 8<2^width:=by
      have hfour : 4≤cap:=by rw [hr.2.2.2.1];exact Nat.pow_le_pow_right (by decide : 0<2) hr.1
      have h:=hn.2.1
      omega
    have hcapword:=word_value width cap hcap
    have h8:=word_value width 8 height
    have h1:=word_value width 1 (by omega)
    have hquarter : (WordHashMultiplyShift.high (word width cap) 2).1.val=cap/4:=by
      rw [(WordHashMultiplyShift.high_value _ _).1,hcapword]
    dsimp only
    simp only [test,evaluate,contextGet,hcapword,h8,h1,hquarter]
    simp only [WordHashSeedFixed.read]
    by_cases hg : count.val=cap
    · simp [hg]
    · by_cases hl : cap<8
      · have hs : ¬(8≤cap ∧ 4*count.val≤cap):=by omega
        simp [hg,hl,hs]
      · by_cases hd : cap/4<count.val
        · have hs : ¬(8≤cap ∧ 4*count.val≤cap):=by omega
          simp [hg,hl,hd,hs]
        · have hs : 8≤cap ∧ 4*count.val≤cap:=by omega
          simp [hg,hl,hd,hs]

def produce {width : Nat} (hw : 0<width) (state : State width) (fixed : WordHashSeedFixed.Fixed width) (raw : Word width) :
    Option (Params width × WordHashWordPreparation.Request width) × Nat :=
  let chosen:=select state fixed
  match chosen.1 with
  | none => (none,chosen.2+4)
  | some bits =>
    let made:=WordHashProducerWords.candidate hw bits raw
    (made.1,chosen.2+2+made.2+4)

theorem produce_work {width : Nat} (hw : 0<width) (state : State width) (fixed : WordHashSeedFixed.Fixed width) (raw : Word width) :
    (produce hw state fixed raw).2≤134 := by
  have hs:=select_work state fixed
  unfold produce
  dsimp only
  split
  · omega
  · rename_i bits hb
    have hc:=(WordHashProducerWords.candidate_refinement hw bits raw).2
    dsimp only
    omega

theorem produce_refinement {width : Nat} (hw : 0<width) (limit : Nat) (state : State width)
    (fixed : WordHashSeedFixed.Fixed width) (raw : Word width) (ho : Owned limit state)
    (hm : Rep state (WordHashSeedFixed.read fixed)) :
    (produce hw state fixed raw).1=WordHashSeedProducer.produce hw state (WordHashSeedFixed.read fixed) raw := by
  have hs:=select_refinement limit state fixed ho hm
  have hb:=(WordHashSeedProducer.selection_correct limit state (WordHashSeedFixed.read fixed) ho hm).2
  unfold produce WordHashSeedProducer.produce
  dsimp only
  rw [hs]
  cases he : WordHashSeedProducer.select state (WordHashSeedFixed.read fixed) with
  | none => rfl
  | some bits =>
    simp only [Option.map_some,Option.bind_some]
    have good:=hb bits he
    have hwv:=word_value width bits (Nat.lt_trans good.2 Nat.lt_two_pow_self)
    exact (WordHashProducerWords.candidate_refinement hw (word width bits) raw).1.trans (by rw [hwv])

end DynamicLexBFS.WordHashProducerSelect
