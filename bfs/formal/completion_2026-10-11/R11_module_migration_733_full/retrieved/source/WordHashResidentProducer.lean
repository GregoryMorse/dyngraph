module
public import WordHashResidentPreparation

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashResidentProducer
open WordHashLookupPacket WordHashFlatControl WordHashSeedMetadata
open WordHashWordProgram (Context Machine)

abbrev Made (width : Nat) := Params width × Word width

def project {width : Nat} (value : Params width × WordHashWordPreparation.Request width) : Made width :=
  (value.1,value.2.capacity)

-- The executable candidate contains only word metadata and capacity, not a
-- function-valued hash request. Its reference request is proof-only.
def candidate {width : Nat} (bits raw : Word width) : Option (Made width) × Nat :=
  if 2≤bits.val ∧ bits.val<width then
    let sampled:=WordHashWordResizeTarget.half raw
    let salt:=WordHashProducerWords.odd sampled.1
    let capacity:=WordHashProducerWords.left (word width 1) bits
    (some (⟨bits,salt.1⟩,capacity.1),8+sampled.2+salt.2+capacity.2+8)
  else (none,8)

theorem candidate_projection {width : Nat} (hw : 0<width) (bits raw : Word width) :
    (candidate bits raw).1=((WordHashProducerWords.candidate hw bits raw).1.map project) := by
  unfold candidate WordHashProducerWords.candidate
  split
  ·
    have h : word width (WordHashProducerWords.seed hw raw).val=(WordHashWordResizeTarget.half raw).1:=
      Fin.ext (word_value width _ (WordHashWordResizeTarget.half raw).1.isLt)
    simp only [Option.map_some,project,h]
  · rfl

theorem candidate_work {width : Nat} (bits raw : Word width) : (candidate bits raw).2≤32 := by
  unfold candidate
  split <;> dsimp only [WordHashWordResizeTarget.half,WordHashProducerWords.odd,WordHashProducerWords.left] <;> omega

def select {width : Nat} (heap : Word width → Word width) (frame : Frame width) : Option (Word width) × Nat :=
  let normalized:=WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame
  let current:=normalized.1
  let base:=normalized.2+12
  if current.tag.val=1 then (none,base+2) else
    let bits:=if unflag current.source then current.secondBits else current.firstBits
    let context : Context width:=⟨bits,current.oldCapacity,word width 0,current.count⟩
    let machine:=WordHashWordErase.entry ⟨heap,current.head,current.count⟩ (word width 0) current.count (word width 0) (word width 0)
    let same:=WordHashWordProgram.test context machine (.equal (.metadata .live) (.metadata .capacity))
    if same.1 then
      let next:=WordHashWordProgram.evaluate context machine (.add (.metadata .start) (.literal 1))
      (some next.1,base+same.2+1+next.2+4)
    else
      let low:=WordHashWordProgram.test context machine (.less (.metadata .capacity) (.literal 8))
      if low.1 then (none,base+same.2+1+low.2+1+2) else
        let quarter:=WordHashMultiplyShift.high context.capacity 2
        let dense:=WordHashWordProgram.test {context with initialized:=quarter.1} machine (.less (.metadata .initialized) (.metadata .live))
        if dense.1 then (none,base+same.2+1+low.2+1+quarter.2+dense.2+1+2) else
          let next:=WordHashWordProgram.evaluate context machine (.subtract (.metadata .start) (.literal 1))
          (some next.1,base+same.2+1+low.2+1+quarter.2+dense.2+1+next.2+4)

theorem select_projection {width : Nat} (hw : 0<width) (state : WordHashArenaMode.State width)
    (fixed : WordHashSeedFixed.Fixed width) :
    (select state.arena.memory (encode state fixed)).1=(WordHashProducerSelect.select state fixed).1 := by
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h1:=word_value width 1 (Nat.one_lt_two_pow_iff.mpr (by omega : width≠0))
  unfold select WordHashProducerSelect.select
  dsimp only
  rw [WordHashResidentLifecycle.normalize_encoded hw,(WordHashWordArenaCore.normalize_refinement state).1]
  rw [←WordHashResidentPreparation.normalize_memory state]
  generalize he : WordHashArenaMode.normalize state=current
  cases hl : current.layout with
  | active oc nc oh nh os ns => simp only [WordHashFlatControl.encode,hl,h1,ite_true]
  | single cap hash slot =>
    cases slot <;>
      by_cases hg : current.count.val=(word width cap).val <;>
      by_cases hlo : (word width cap).val<(word width 8).val <;>
      by_cases hd : (word width ((word width cap).val/4)).val<current.count.val <;>
      simp [WordHashFlatControl.encode,hl,h0,h1,flag,unflag,WordHashWordProgram.test,WordHashWordProgram.evaluate,
        WordHashWordProgram.contextGet,WordHashMultiplyShift.high,hg,hlo,hd]

theorem select_work {width : Nat} (heap : Word width → Word width) (frame : Frame width) :
    (select heap frame).2≤100 := by
  have hn:=WordHashResidentLifecycle.normalize_work (WordHashResidentPreparation.emptyContext width) frame
  unfold select
  dsimp only
  split
  · omega
  · by_cases hg : (WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame).1.count.val=
        (WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame).1.oldCapacity.val
    · simp [WordHashWordProgram.test,WordHashWordProgram.evaluate,WordHashWordProgram.contextGet,hg];omega
    · by_cases hlo : (WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame).1.oldCapacity.val<(word width 8).val
      · simp [WordHashWordProgram.test,WordHashWordProgram.evaluate,WordHashWordProgram.contextGet,hg,hlo];omega
      · by_cases hd : (word width ((WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame).1.oldCapacity.val/4)).val<
            (WordHashResidentIR.run (WordHashResidentPreparation.emptyContext width) WordHashResidentLifecycle.normalizeCode frame).1.count.val
        · simp [WordHashWordProgram.test,WordHashWordProgram.evaluate,WordHashWordProgram.contextGet,WordHashMultiplyShift.high,hg,hlo,hd];omega
        · simp [WordHashWordProgram.test,WordHashWordProgram.evaluate,WordHashWordProgram.contextGet,WordHashMultiplyShift.high,hg,hlo,hd];omega

def produce {width : Nat} (heap : Word width → Word width) (frame : Frame width) (raw : Word width) : Option (Made width) × Nat :=
  let chosen:=select heap frame
  match chosen.1 with
  | none => (none,chosen.2+4)
  | some bits =>
    let made:=candidate bits raw
    (made.1,chosen.2+2+made.2+4)

theorem produce_projection {width : Nat} (hw : 0<width) (state : WordHashArenaMode.State width)
    (fixed : WordHashSeedFixed.Fixed width) (raw : Word width) :
    (produce state.arena.memory (encode state fixed) raw).1=
      ((WordHashProducerSelect.produce hw state fixed raw).1.map project) := by
  unfold produce WordHashProducerSelect.produce
  dsimp only
  rw [select_projection hw]
  cases hs : (WordHashProducerSelect.select state fixed).1 with
  | none => rfl
  | some bits => exact candidate_projection hw bits raw

theorem produce_work {width : Nat} (heap : Word width → Word width) (frame : Frame width) (raw : Word width) :
    (produce heap frame raw).2≤144 := by
  have hs:=select_work heap frame
  unfold produce
  dsimp only
  split
  · omega
  · rename_i bits hbits
    have hc:=candidate_work bits raw
    dsimp only
    omega

end DynamicLexBFS.WordHashResidentProducer
