module
public import WordHashFramedErase

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashBankBackend
open WordHashLookupPacket WordHashWordProgram WordHashControlFrames WordHashFlatControl
open WordHashSeedMetadata (DescriptorRep)

-- Executable fields only: no correctness, future-state or work-bound fields.
structure Program (width : Nat) where
  put : Word width → Frame width → Bool → (Word width → Word width) → Packet width →
    Word width → Word width → WordHashWordLookupLoop.Outcome width
  erase : Word width → Frame width → Bool → (Word width → Word width) → Packet width →
    Word width → WordHashWordErase.Outcome width × Nat

def At {width : Nat} (program : Program width) (charge : Nat) (limit : Word width)
    (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key value : Word width) (cap : Nat) (bucketHash : Word width → Fin cap) : Prop :=
  let base:=WordHashFramedBank.start limit frame destination
  let data:=bank frame destination heap
  let p:=program.put limit frame destination heap scratch key value
  let p0:=WordHashWordSlotPut.execute base cap data bucketHash key value
  let e:=program.erase limit frame destination heap scratch key
  let e0:=WordHashWordSlotTrace.erase base cap data bucketHash key
  (p.machine=p0.machine ∧ p.remaining=p0.remaining ∧ p.frames=p0.frames ∧ p.work≤p0.work+charge) ∧
  (e.1.bank=e0.bank ∧ e.1.frames=e0.frames ∧ e.1.visits=e0.visits ∧ e.1.work≤e0.work+charge*e.2 ∧
    e.2=(WordHashWordEraseSites.events base cap data.headCount data.liveCount bucketHash
      (WordHashWordErase.entry data (word width (bucketHash key).val) data.liveCount key (word width 0))).length)

def Law {width : Nat} (program : Program width) (charge : Nat) : Prop :=
  ∀ (limit : Word width) (frame : Frame width) (destination : Bool) (heap : Word width → Word width)
    (scratch : Packet width) (key value : Word width) (cap : Nat) (bucketHash : Word width → Fin cap),
    14<2^width → 1+7*limit.val<2^width → (capacity frame destination).val=cap →
    DescriptorRep (metadata frame destination) cap bucketHash →
    At program charge limit frame destination heap scratch key value cap bucketHash

def framed (width : Nat) : Program width := ⟨WordHashFramedBank.put,WordHashFramedErase.erase⟩

theorem framed_law (width : Nat) : Law (framed width) 144 := by
  intro limit frame destination heap scratch key value cap bucketHash hw hb hc hm
  have hp:=WordHashFramedBank.put_refinement limit frame destination heap scratch key value cap bucketHash hw hb hc hm
  have he:=WordHashFramedErase.erase_refinement limit frame destination heap scratch key cap bucketHash hw hb hc hm
  have hpm:=congrArg WordHashWordLookupLoop.Outcome.machine hp.1
  have hpr:=congrArg WordHashWordLookupLoop.Outcome.remaining hp.1
  have hpf:=congrArg WordHashWordLookupLoop.Outcome.frames hp.1
  dsimp only [At,framed]
  exact ⟨⟨hpm,hpr,hpf,by have h:=hp.2;omega⟩,he⟩

theorem initialized_backend {width : Nat} (hw : 0<width) (limit : Word width)
    (heap : Word width → Word width) (initialRaw : Word width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val heap (WordHashSeededRequest.initialHash (WordHashSeedMetadata.sample hw initialRaw))=some state ∧
      let out:=WordHashSharedHistory.run hw limit state (WordHashSeedFixed.initialFixed hw (WordHashSeedMetadata.sample hw initialRaw)) inputs
      ∀ destination descriptor scratch key value,WordHashFramedBank.descriptorAt out.state destination=some descriptor →
        At (framed width) 144 limit (WordHashFlatControl.encode out.state out.fixed) destination out.state.arena.memory scratch
          key value descriptor.cap descriptor.hash := by
  obtain ⟨state,hi,hstate,hfixed,hrep,hhash,hcost⟩:=
    WordHashSharedHistory.initialized_shared_controller hw limit heap initialRaw inputs hl hspace
  dsimp only at hrep ⊢
  refine ⟨state,hi,?_⟩
  intro destination descriptor scratch key value hd
  have hc:=WordHashFramedBank.encoded_descriptor hw _ _ destination descriptor hrep hd
  exact framed_law width limit _ destination _ scratch key value descriptor.cap descriptor.hash
    (by omega) (by omega) hc.1 hc.2

end DynamicLexBFS.WordHashBankBackend
