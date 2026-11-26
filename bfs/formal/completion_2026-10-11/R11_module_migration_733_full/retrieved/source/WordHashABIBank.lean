module
public import WordHashABICallSetup

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashABIBank
open WordHashLookupPacket WordHashWordProgram WordHashWordFields WordHashControlFrames WordHashFlatControl
open WordHashSeedMetadata (DescriptorRep)
open WordHashScalarLanguage (Reg)

def start {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) : Nat :=
  WordHashArena.base limit.val (unflag (slot frame destination))

theorem context_environment {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool) :
    contextSpec limit frame destination=environment width (start limit frame destination)
      (capacity frame destination).val (head frame destination) (live frame destination) := by
  have hc : word width (capacity frame destination).val=capacity frame destination:=
    Fin.ext (word_value width _ (capacity frame destination).isLt)
  unfold contextSpec environment start
  rw [hc]

structure Ready (width : Nat) where
  context : Context width
  machine : Machine width
  work : Nat

def hashed {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) (reg : Reg) : Ready width :=
  let assembled:=WordHashABICallSetup.assemble limit frame destination heap scratch fuel value next
  let ready:=WordHashHashWork.prepare assembled.metadata reg assembled.machine
  ⟨assembled.context,ready.1,assembled.work+ready.2⟩

theorem hashed_refinement {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (fuel value next : Word width) (reg : Reg)
    (cap : Nat) (bucketHash : Word width → Fin cap) (key : Word width)
    (hwidth : 14<2^width) (hbase : 1+7*limit.val<2^width) (hc : (capacity frame destination).val=cap)
    (hr : DescriptorRep (metadata frame destination) cap bucketHash)
    (hk : WordHashScalarLanguage.get (WordHashWordErase.entry (bank frame destination heap) (word width 0) fuel value next).packet reg=key) :
    (hashed limit frame destination heap scratch fuel value next reg).context=
        environment width (start limit frame destination) cap (head frame destination) (live frame destination) ∧
      (hashed limit frame destination heap scratch fuel value next reg).machine=
        WordHashWordErase.entry (bank frame destination heap) (word width (bucketHash key).val) fuel value next ∧
      (hashed limit frame destination heap scratch fuel value next reg).work=
        (WordHashABICallSetup.assemble limit frame destination heap scratch fuel value next).work+12 ∧
      (hashed limit frame destination heap scratch fuel value next reg).work≤110 := by
  have ha:=WordHashABICallSetup.assemble_refinement limit frame destination heap scratch fuel value next hwidth hbase
  have hp:=WordHashHashWork.prepared (metadata frame destination) reg
    (WordHashWordErase.entry (bank frame destination heap) (word width 0) fuel value next) cap bucketHash hr
  rw [hk] at hp
  have he:=context_environment limit frame destination
  rw [hc] at he
  unfold hashed
  dsimp only
  rw [ha.1,ha.2.1,ha.2.2.1,he,hp.1,hp.2]
  exact ⟨rfl,rfl,rfl,by have h:=ha.2.2.2;omega⟩

def put {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key value : Word width) : WordHashWordLookupLoop.Outcome width :=
  let ready:=hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  let out:=WordHashWordPut.execute ready.context value ready.machine
  {out with work:=out.work+ready.work}

theorem put_refinement {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key value : Word width)
    (cap : Nat) (bucketHash : Word width → Fin cap)
    (hwidth : 14<2^width) (hbase : 1+7*limit.val<2^width) (hc : (capacity frame destination).val=cap)
    (hr : DescriptorRep (metadata frame destination) cap bucketHash) :
    let old:=WordHashWordSlotPut.execute (start limit frame destination) cap (bank frame destination heap) bucketHash key value
    put limit frame destination heap scratch key value=
      {old with work:=old.work+(hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value).work} ∧
      (put limit frame destination heap scratch key value).work≤old.work+110 := by
  have hp:=hashed_refinement limit frame destination heap scratch (live frame destination) key (word width 0) .value
    cap bucketHash key hwidth hbase hc hr rfl
  unfold put WordHashWordSlotPut.execute
  dsimp only
  rw [hp.1,hp.2.1]
  dsimp only [bank]
  exact ⟨rfl,by have h:=hp.2.2.2;omega⟩

def query {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) : WordHashWordLookupLoop.Outcome width :=
  let ready:=hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  let out:=WordHashWordQueryProgram.execute ready.context ready.machine
  {out with work:=out.work+ready.work}

theorem query_refinement {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width)
    (cap : Nat) (bucketHash : Word width → Fin cap)
    (hwidth : 14<2^width) (hbase : 1+7*limit.val<2^width) (hc : (capacity frame destination).val=cap)
    (hr : DescriptorRep (metadata frame destination) cap bucketHash) :
    let old:=WordHashWordQueryProgram.execute
      (environment width (start limit frame destination) cap (head frame destination) (live frame destination))
      (WordHashWordErase.entry (bank frame destination heap) (word width (bucketHash key).val) (live frame destination) key (word width 0))
    query limit frame destination heap scratch key=
      {old with work:=old.work+(hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value).work} ∧
      (query limit frame destination heap scratch key).work≤old.work+110 := by
  have hp:=hashed_refinement limit frame destination heap scratch (live frame destination) key (word width 0) .value
    cap bucketHash key hwidth hbase hc hr rfl
  unfold query
  dsimp only
  rw [hp.1,hp.2.1]
  dsimp only [bank]
  exact ⟨rfl,by have h:=hp.2.2.2;omega⟩

def unlink {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) : WordHashWordErase.Outcome width :=
  let ready:=hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value
  let out:=WordHashWordUnlinkBound.executeChain ready.context ready.machine
  ⟨WordHashWordInsert.result out.machine,out.work+34+ready.work,1+out.frames,out.frames-1⟩

theorem unlink_refinement {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width)
    (cap : Nat) (bucketHash : Word width → Fin cap)
    (hwidth : 14<2^width) (hbase : 1+7*limit.val<2^width) (hc : (capacity frame destination).val=cap)
    (hr : DescriptorRep (metadata frame destination) cap bucketHash) :
    let old:=WordHashWordErase.unlink (start limit frame destination) cap bucketHash (bank frame destination heap) key
    unlink limit frame destination heap scratch key=
      {old with work:=old.work+(hashed limit frame destination heap scratch (live frame destination) key (word width 0) .value).work} ∧
      (unlink limit frame destination heap scratch key).work≤old.work+110 := by
  have hp:=hashed_refinement limit frame destination heap scratch (live frame destination) key (word width 0) .value
    cap bucketHash key hwidth hbase hc hr rfl
  unfold unlink WordHashWordErase.unlink
  dsimp only
  rw [hp.1,hp.2.1]
  dsimp only [bank]
  exact ⟨rfl,by have h:=hp.2.2.2;omega⟩

def plant {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (location key value : Word width) : WordHashWordErase.Outcome width :=
  let ready:=hashed limit frame destination heap scratch key value location .fuel
  let out:=run ready.context WordHashWordPlant.code ready.machine
  ⟨WordHashWordInsert.result out.1,out.2+34+ready.work,2,0⟩

theorem plant_refinement {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (location key value : Word width)
    (cap : Nat) (bucketHash : Word width → Fin cap)
    (hwidth : 14<2^width) (hbase : 1+7*limit.val<2^width) (hc : (capacity frame destination).val=cap)
    (hr : DescriptorRep (metadata frame destination) cap bucketHash) :
    let old:=WordHashWordErase.plant (start limit frame destination) cap bucketHash (bank frame destination heap) location key value
    plant limit frame destination heap scratch location key value=
      {old with work:=old.work+(hashed limit frame destination heap scratch key value location .fuel).work} ∧
      (plant limit frame destination heap scratch location key value).work≤old.work+110 := by
  have hp:=hashed_refinement limit frame destination heap scratch key value location .fuel
    cap bucketHash key hwidth hbase hc hr rfl
  unfold plant WordHashWordErase.plant
  dsimp only
  rw [hp.1,hp.2.1]
  dsimp only [bank]
  exact ⟨rfl,by have h:=hp.2.2.2;omega⟩

def close {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) : WordHashWordErase.Outcome width :=
  let assembled:=WordHashABICallSetup.assemble limit frame destination heap scratch (live frame destination) (word width 0) (word width 0)
  let out:=run assembled.context WordHashWordPlant.closeCode assembled.machine
  ⟨WordHashWordInsert.result out.1,out.2+34+assembled.work,2,0⟩

theorem close_refinement {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (hwidth : 14<2^width) (hbase : 1+7*limit.val<2^width) :
    let old:=WordHashWordErase.close (start limit frame destination) (capacity frame destination).val (bank frame destination heap)
    close limit frame destination heap scratch=
      {old with work:=old.work+(WordHashABICallSetup.assemble limit frame destination heap scratch (live frame destination) (word width 0) (word width 0)).work} ∧
      (close limit frame destination heap scratch).work≤old.work+98 := by
  have ha:=WordHashABICallSetup.assemble_refinement limit frame destination heap scratch (live frame destination) (word width 0) (word width 0) hwidth hbase
  have he:=context_environment limit frame destination
  unfold close WordHashWordErase.close
  dsimp only
  rw [ha.1,ha.2.2.1,he]
  dsimp only [bank]
  exact ⟨rfl,by have h:=ha.2.2.2;omega⟩

def Clients {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (location key value : Word width)
    (cap : Nat) (bucketHash : Word width → Fin cap) : Prop :=
  let base:=start limit frame destination
  let data:=bank frame destination heap
  let ctx:=environment width base cap data.headCount data.liveCount
  let putOld:=WordHashWordSlotPut.execute base cap data bucketHash key value
  let queryOld:=WordHashWordQueryProgram.execute ctx
    (WordHashWordErase.entry data (word width (bucketHash key).val) data.liveCount key (word width 0))
  let unlinkOld:=WordHashWordErase.unlink base cap bucketHash data key
  let plantOld:=WordHashWordErase.plant base cap bucketHash data location key value
  let closeOld:=WordHashWordErase.close base cap data
  ((put limit frame destination heap scratch key value).machine=putOld.machine ∧
    (put limit frame destination heap scratch key value).work≤putOld.work+110) ∧
  ((query limit frame destination heap scratch key).machine=queryOld.machine ∧
    (query limit frame destination heap scratch key).work≤queryOld.work+110) ∧
  ((unlink limit frame destination heap scratch key).bank=unlinkOld.bank ∧
    (unlink limit frame destination heap scratch key).work≤unlinkOld.work+110) ∧
  ((plant limit frame destination heap scratch location key value).bank=plantOld.bank ∧
    (plant limit frame destination heap scratch location key value).work≤plantOld.work+110) ∧
  ((close limit frame destination heap scratch).bank=closeOld.bank ∧
    (close limit frame destination heap scratch).work≤closeOld.work+98)

theorem all_refinements {width : Nat} (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (location key value : Word width)
    (cap : Nat) (bucketHash : Word width → Fin cap)
    (hwidth : 14<2^width) (hbase : 1+7*limit.val<2^width) (hc : (capacity frame destination).val=cap)
    (hr : DescriptorRep (metadata frame destination) cap bucketHash) :
    Clients limit frame destination heap scratch location key value cap bucketHash := by
  have hp:=put_refinement limit frame destination heap scratch key value cap bucketHash hwidth hbase hc hr
  have hq:=query_refinement limit frame destination heap scratch key cap bucketHash hwidth hbase hc hr
  have hu:=unlink_refinement limit frame destination heap scratch key cap bucketHash hwidth hbase hc hr
  have ht:=plant_refinement limit frame destination heap scratch location key value cap bucketHash hwidth hbase hc hr
  have he:=close_refinement limit frame destination heap scratch hwidth hbase
  rw [hc] at he
  have hpm:=congrArg WordHashWordLookupLoop.Outcome.machine hp.1
  have hqm:=congrArg WordHashWordLookupLoop.Outcome.machine hq.1
  have hum:=congrArg WordHashWordErase.Outcome.bank hu.1
  have htm:=congrArg WordHashWordErase.Outcome.bank ht.1
  have hem:=congrArg WordHashWordErase.Outcome.bank he.1
  exact ⟨⟨hpm,hp.2⟩,⟨hqm,hq.2⟩,⟨hum,hu.2⟩,⟨htm,ht.2⟩,⟨hem,he.2⟩⟩

def descriptorAt {width : Nat} (state : WordHashArenaMode.State width) (destination : Bool) : Option (WordHashArenaEpoch.Descriptor width) :=
  match state.layout,destination with
  | .single cap bucketHash _,false => some ⟨cap,bucketHash⟩
  | .single _ _ _,true => none
  | .active oc _ oh _ _ _,false => some ⟨oc,oh⟩
  | .active _ nc _ nh _ _,true => some ⟨nc,nh⟩

theorem encoded_descriptor {width : Nat} (hw : 0<width) (state : WordHashArenaMode.State width)
    (fixed : WordHashSeedFixed.Fixed width) (destination : Bool) (descriptor : WordHashArenaEpoch.Descriptor width)
    (hr : WordHashSeedMetadata.Rep state (WordHashSeedFixed.read fixed)) (hd : descriptorAt state destination=some descriptor) :
    (capacity (WordHashFlatControl.encode state fixed) destination).val=descriptor.cap ∧
      DescriptorRep (metadata (WordHashFlatControl.encode state fixed) destination) descriptor.cap descriptor.hash := by
  cases hl : state.layout with
  | single cap bucketHash slot =>
    have hm : DescriptorRep (WordHashSeedFixed.read fixed slot) cap bucketHash:=by
      simpa only [WordHashSeedMetadata.Rep,hl] using hr
    unfold descriptorAt at hd
    rw [hl] at hd
    cases destination with
    | false =>
      have he : (⟨cap,bucketHash⟩ : WordHashArenaEpoch.Descriptor width)=descriptor:=Option.some.inj hd
      cases he
      have hc : cap<2^width:=by rw [hm.2.2.2.1];exact Nat.pow_lt_pow_right (by decide : 1<2) hm.2.1
      simp [WordHashControlFrames.capacity,WordHashControlFrames.metadata,WordHashControlFrames.slot,
        WordHashFlatControl.encode,hl,unflag_flag width hw]
      exact ⟨word_value width cap hc,hm⟩
    | true => cases hd
  | active oc nc oh nh os ns =>
    have hm : DescriptorRep (WordHashSeedFixed.read fixed os) oc oh ∧ DescriptorRep (WordHashSeedFixed.read fixed ns) nc nh:=by
      simpa only [WordHashSeedMetadata.Rep,hl] using hr
    unfold descriptorAt at hd
    rw [hl] at hd
    cases destination with
    | false =>
      have he : (⟨oc,oh⟩ : WordHashArenaEpoch.Descriptor width)=descriptor:=Option.some.inj hd
      cases he
      have hc : oc<2^width:=by rw [hm.1.2.2.2.1];exact Nat.pow_lt_pow_right (by decide : 1<2) hm.1.2.1
      simp [WordHashControlFrames.capacity,WordHashControlFrames.metadata,WordHashControlFrames.slot,
        WordHashFlatControl.encode,hl,unflag_flag width hw]
      exact ⟨word_value width oc hc,hm.1⟩
    | true =>
      have he : (⟨nc,nh⟩ : WordHashArenaEpoch.Descriptor width)=descriptor:=Option.some.inj hd
      cases he
      have hc : nc<2^width:=by rw [hm.2.2.2.2.1];exact Nat.pow_lt_pow_right (by decide : 1<2) hm.2.2.1
      simp [WordHashControlFrames.capacity,WordHashControlFrames.metadata,WordHashControlFrames.slot,
        WordHashFlatControl.encode,hl,unflag_flag width hw]
      exact ⟨word_value width nc hc,hm.2⟩

theorem initialized_framed_banks {width : Nat} (hw : 0<width) (limit : Word width)
    (heap : Word width → Word width) (initialRaw : Word width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val heap (WordHashSeededRequest.initialHash (WordHashSeedMetadata.sample hw initialRaw))=some state ∧
      let out:=WordHashSharedHistory.run hw limit state (WordHashSeedFixed.initialFixed hw (WordHashSeedMetadata.sample hw initialRaw)) inputs
      ∀ destination descriptor scratch location key value,descriptorAt out.state destination=some descriptor →
        Clients limit (WordHashFlatControl.encode out.state out.fixed) destination out.state.arena.memory scratch
          location key value descriptor.cap descriptor.hash := by
  obtain ⟨state,hi,hstate,hfixed,hrep,hhash,hcost⟩:=
    WordHashSharedHistory.initialized_shared_controller hw limit heap initialRaw inputs hl hspace
  dsimp only at hrep ⊢
  refine ⟨state,hi,?_⟩
  intro destination descriptor scratch location key value hd
  let out:=WordHashSharedHistory.run hw limit state
    (WordHashSeedFixed.initialFixed hw (WordHashSeedMetadata.sample hw initialRaw)) inputs
  let frame:=WordHashFlatControl.encode out.state out.fixed
  have hc:=encoded_descriptor hw out.state out.fixed destination descriptor hrep hd
  exact all_refinements limit frame destination out.state.arena.memory scratch location key value descriptor.cap descriptor.hash
    (by omega) (by omega) hc.1 hc.2

-- Two direct input-port reads and frame-register writes, with one link.
def refreshCode (destination : Bool) : WordHashMachineABI.Code :=
  .sequence (.setFrame (if destination then .otherHead else .head) (.input .start))
    (.setFrame (if destination then .otherCount else .count) (.input .capacity))

def refresh {width : Nat} (frame : Frame width) (destination : Bool) (bank : WordHashHeapPut.State width)
    (scratch : Packet width) : Frame width × Nat :=
  let initial : WordHashMachineABI.Machine width:=
    ⟨⟨bank.headCount,bank.liveCount,scratch.pc,scratch.fuel⟩,
      ⟨scratch.pc,scratch.fuel,scratch.cursor,scratch.query⟩,⟨scratch.key,scratch.value⟩,scratch,frame,bank.memory⟩
  let out:=WordHashMachineABI.run (refreshCode destination) initial
  (out.1.frame,out.2)

theorem refresh_refinement {width : Nat} (frame : Frame width) (destination : Bool)
    (bank : WordHashHeapPut.State width) (scratch : Packet width) :
    (refresh frame destination bank scratch).1=WordHashFrameCounters.update frame destination bank ∧
      (refresh frame destination bank scratch).2=5 := by cases destination <;> exact ⟨rfl,rfl⟩

end DynamicLexBFS.WordHashABIBank
