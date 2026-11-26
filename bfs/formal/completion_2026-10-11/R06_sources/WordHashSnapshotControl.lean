import WordHashSnapshotErase

set_option autoImplicit false

namespace DynamicLexBFS.WordHashSnapshotControl
open WordHashLookupPacket WordHashWordProgram WordHashControlFrames WordHashFlatControl WordHashFrameCounters
open WordHashBankBackend (Program Law)
open WordHashSeedMetadata (DescriptorRep)
open WordHashHeapMigration (State oldState newState installOld installNew)
open WordHashWordBankCalls (flatten)

-- Use the proved snapshot equation at this boundary rather than repeatedly
-- normalizing fifteen register writes while comparing migration states.
attribute [local irreducible] WordHashFrameReadProgram.refresh

-- The template contains fixed slot/capacity/seed words. Every call refreshes its
-- counters from the actual incoming bank, using the checked IR store program.
def put {width : Nat} (program : Program width) (limit : Word width) (template : Frame width)
    (destination : Bool) (data : WordHashHeapPut.State width) (scratch : Packet width)
    (key value : Word width) : WordHashWordLookupLoop.Outcome width :=
  let current:=WordHashFrameReadProgram.refresh template destination data scratch
  let out:=program.put limit current.1 destination data.memory scratch key value
  {out with work:=out.work+current.2}

def erase {width : Nat} (program : Program width) (limit : Word width) (template : Frame width)
    (destination : Bool) (data : WordHashHeapPut.State width) (scratch : Packet width)
    (key : Word width) : WordHashWordErase.Outcome width × Nat :=
  let current:=WordHashFrameReadProgram.refresh template destination data scratch
  let out:=program.erase limit current.1 destination data.memory scratch key
  ({out.1 with work:=out.1.work+current.2},out.2)

theorem sites_positive {width : Nat} (base cap : Nat) (data : WordHashHeapPut.State width)
    (bucketHash : Word width → Fin cap) (key : Word width) :
    1≤(WordHashWordEraseSites.events base cap data.headCount data.liveCount bucketHash
      (WordHashWordErase.entry data (word width (bucketHash key).val) data.liveCount key (word width 0))).length := by
  unfold WordHashWordEraseSites.events
  dsimp only
  split
  · change 1≤1;decide
  · split
    · change 1≤1;decide
    · split
      · change 1≤2;decide
      · change 1≤4;decide

theorem put_refinement {width : Nat} (program : Program width) (hlaw : Law program 204)
    (limit : Word width) (template : Frame width) (destination : Bool) (data : WordHashHeapPut.State width)
    (scratch : Packet width) (key value : Word width) (cap : Nat) (bucketHash : Word width → Fin cap)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width) (hc : (capacity template destination).val=cap)
    (hm : DescriptorRep (metadata template destination) cap bucketHash) :
    let actual:=put program limit template destination data scratch key value
    let old:=WordHashWordSlotPut.execute (WordHashFramedBank.start limit template destination) cap data bucketHash key value
    actual.machine=old.machine ∧ actual.remaining=old.remaining ∧ actual.frames=old.frames ∧ actual.work≤old.work+272 := by
  have hs:=static_fields template destination destination data
  have h:=hlaw limit (update template destination data) destination data.memory scratch key value cap bucketHash
    hw hb (by rw [hs.2.1];exact hc) (by rw [hs.2.2];exact hm)
  have hr:=WordHashFrameReadProgram.refresh_refinement template destination data scratch hw
  have hstart : WordHashFramedBank.start limit (update template destination data) destination=WordHashFramedBank.start limit template destination:=by
    unfold WordHashFramedBank.start;rw [hs.1]
  dsimp only [WordHashBankBackend.At] at h
  rw [hstart,bank_updated] at h
  unfold put
  dsimp only
  rw [hr.1,hr.2]
  exact ⟨h.1.1,h.1.2.1,h.1.2.2.1,by have hh:=h.1.2.2.2;omega⟩

theorem erase_refinement {width : Nat} (program : Program width) (hlaw : Law program 204)
    (limit : Word width) (template : Frame width) (destination : Bool) (data : WordHashHeapPut.State width)
    (scratch : Packet width) (key : Word width) (cap : Nat) (bucketHash : Word width → Fin cap)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width) (hc : (capacity template destination).val=cap)
    (hm : DescriptorRep (metadata template destination) cap bucketHash) :
    let actual:=erase program limit template destination data scratch key
    let old:=WordHashWordSlotTrace.erase (WordHashFramedBank.start limit template destination) cap data bucketHash key
    actual.1.bank=old.bank ∧ actual.1.frames=old.frames ∧ actual.1.visits=old.visits ∧ actual.1.work≤old.work+272*actual.2 ∧
      actual.2=(WordHashWordEraseSites.events (WordHashFramedBank.start limit template destination) cap data.headCount data.liveCount bucketHash
        (WordHashWordErase.entry data (word width (bucketHash key).val) data.liveCount key (word width 0))).length := by
  have hs:=static_fields template destination destination data
  have h:=hlaw limit (update template destination data) destination data.memory scratch key (word width 0) cap bucketHash
    hw hb (by rw [hs.2.1];exact hc) (by rw [hs.2.2];exact hm)
  have hr:=WordHashFrameReadProgram.refresh_refinement template destination data scratch hw
  have hstart : WordHashFramedBank.start limit (update template destination data) destination=WordHashFramedBank.start limit template destination:=by
    unfold WordHashFramedBank.start;rw [hs.1]
  dsimp only [WordHashBankBackend.At] at h
  rw [hstart,bank_updated] at h
  have positive:=sites_positive (WordHashFramedBank.start limit template destination) cap data bucketHash key
  unfold erase
  dsimp only
  rw [hr.1,hr.2]
  exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,by have hh:=h.2.2.2.2.1;have hn:=h.2.2.2.2.2;omega,h.2.2.2.2.2⟩

structure Outcome (width : Nat) where
  state : State width
  accepted : Bool
  work : Nat
  hashes : Nat
  transfers : Nat

def dual {width : Nat} (program : Program width) (limit : Word width) (template : Frame width)
    (state : State width) (scratch : Packet width) (key value : Word width) : Outcome width :=
  let placed:=put program limit template true (newState state) scratch key value
  let common:=30+placed.work+4
  match WordHashWordPut.value placed with
  | none => ⟨{state with memory:=placed.machine.memory},false,common+8,1,0⟩
  | some stored =>
    let both:=installNew state stored
    let removed:=erase program limit template false (oldState both) scratch key
    ⟨installOld both removed.1.bank,true,common+4+30+removed.1.work+4+8,1+removed.2,0⟩

theorem value_machine {width : Nat} (a b : WordHashWordLookupLoop.Outcome width) (h : a.machine=b.machine) :
    WordHashWordPut.value a=WordHashWordPut.value b := by
  unfold WordHashWordPut.value
  rw [h]

theorem dual_refinement {width : Nat} (program : Program width) (hlaw : Law program 204)
    (limit : Word width) (template : Frame width) (state : State width) (scratch : Packet width)
    (key value : Word width) (oc nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width)
    (hoc : (capacity template false).val=oc) (hnc : (capacity template true).val=nc)
    (hom : DescriptorRep (metadata template false) oc oh) (hnm : DescriptorRep (metadata template true) nc nh) :
    let old:=WordHashWordDual.put (WordHashFramedBank.start limit template false) oc
      (WordHashFramedBank.start limit template true) nc state oh nh key value
    let actual:=dual program limit template state scratch key value
    actual.state=old.state ∧ actual.accepted=old.accepted ∧ actual.transfers=0 ∧
      actual.hashes=(flatten (WordHashWordMigrationCalls.dual false true (WordHashFramedBank.start limit template false) oc
        (WordHashFramedBank.start limit template true) nc state oh nh key value)).length ∧
      actual.work≤old.work+272*actual.hashes := by
  have hp:=put_refinement program hlaw limit template true (newState state) scratch key value nc nh hw hb hnc hnm
  have hv:=value_machine _ _ hp.1
  unfold dual WordHashWordDual.put WordHashWordMigrationCalls.dual
  dsimp only
  rw [hv]
  cases ha : WordHashWordPut.value (WordHashWordSlotPut.execute (WordHashFramedBank.start limit template true) nc (newState state) nh key value) with
  | none =>
    dsimp only [WordHashWordSlotPut.execute,newState] at ha hp ⊢
    simp only [ha,flatten,List.flatMap_cons,List.flatMap_nil,WordHashWordBankCalls.expand,List.length_cons,List.length_nil,List.append_nil]
    rw [hp.1]
    refine ⟨?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | (have hh:=hp.2.2.2;omega)
  | some stored =>
    dsimp only [WordHashWordSlotPut.execute,newState] at ha hp ⊢
    simp only [ha]
    have he:=erase_refinement program hlaw limit template false (oldState (installNew state stored)) scratch key oc oh hw hb hoc hom
    dsimp only at he
    rw [he.1,he.2.2.2.2]
    simp only [flatten,List.flatMap_cons,List.flatMap_nil,WordHashWordBankCalls.expand,List.length_cons,List.length_nil,
      List.length_append,List.append_nil,WordHashWordSlotTrace.erase,WordHashWordBankCalls.input]
    dsimp only [newState,oldState,WordHashWordSlotTrace.erase] at he ⊢
    refine ⟨?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro | (have hh:=hp.2.2.2;have hh':=he.2.2.2.1;omega)

def Refines {width : Nat} (out : Outcome width) (state : State width) (accepted : Bool)
    (work transfers sites : Nat) : Prop :=
  out.state=state ∧ out.accepted=accepted ∧ out.transfers=transfers ∧
    out.hashes=sites ∧ out.work≤work+272*sites

def transfer {width : Nat} (program : Program width) (limit : Word width) (template : Frame width)
    (state : State width) (scratch : Packet width) : Outcome width :=
  let ctx:=WordHashWordFields.environment width (WordHashFramedBank.start limit template false)
    (capacity template false).val state.oldHead state.oldCount
  let loaded:=run ctx WordHashWordRecordLoad.loadCode (WordHashWordTransfer.tailInput state)
  let checked:=test ctx loaded.1 WordHashWordTransfer.missing
  let base:=32+loaded.2+checked.2+1
  if checked.1 then ⟨{state with memory:=loaded.1.memory},false,base+8,0,0⟩ else
    let changed:=dual program limit template {state with memory:=loaded.1.memory} scratch loaded.1.packet.key loaded.1.packet.value
    ⟨changed.state,changed.accepted,base+4+changed.work+2+8,changed.hashes,0⟩

theorem transfer_refinement {width : Nat} (program : Program width) (hlaw : Law program 204)
    (limit : Word width) (template : Frame width) (state : State width) (scratch : Packet width)
    (oc nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width)
    (hoc : (capacity template false).val=oc) (hnc : (capacity template true).val=nc)
    (hom : DescriptorRep (metadata template false) oc oh) (hnm : DescriptorRep (metadata template true) nc nh) :
    let old:=WordHashWordTransfer.execute (WordHashFramedBank.start limit template false) oc
      (WordHashFramedBank.start limit template true) nc state oh nh
    Refines (transfer program limit template state scratch) old.state old.accepted old.work 0
      (flatten (WordHashWordMigrationCalls.transfer false true (WordHashFramedBank.start limit template false) oc
        (WordHashFramedBank.start limit template true) nc state oh nh)).length := by
  unfold transfer WordHashWordTransfer.execute WordHashWordMigrationCalls.transfer
  dsimp only
  rw [hoc]
  split
  · exact ⟨rfl,rfl,rfl,rfl,by simp [flatten]⟩
  · let loaded:=run (WordHashWordFields.environment width (WordHashFramedBank.start limit template false) oc state.oldHead state.oldCount)
      WordHashWordRecordLoad.loadCode (WordHashWordTransfer.tailInput state)
    have hh:=dual_refinement program hlaw limit template {state with memory:=loaded.1.memory} scratch
      loaded.1.packet.key loaded.1.packet.value oc nc oh nh hw hb hoc hnc hom hnm
    dsimp only [loaded,Refines] at hh ⊢
    exact ⟨hh.1,hh.2.1,rfl,hh.2.2.2.1,by have h:=hh.2.2.2.2;rw [hh.2.2.2.1] at h;omega⟩

def batch {width : Nat} (program : Program width) (limit : Word width) (template : Frame width)
    (remaining : Word width) (state : State width) (scratch : Packet width) : Outcome width :=
  if hz : remaining.val=0 then ⟨state,true,4,0,0⟩ else
    if state.oldCount.val=0 then ⟨state,true,8,0,0⟩ else
      let stepped:=transfer program limit template state scratch
      let tail:=batch program limit template (word width (remaining.val-1)) stepped.state scratch
      ⟨tail.state,true,8+stepped.work+5+2+tail.work+1,stepped.hashes+tail.hashes,tail.transfers+1⟩
termination_by remaining.val
decreasing_by
  rw [word_value width _ (by have h:=remaining.isLt;omega)]
  omega

theorem batch_refinement {width : Nat} (program : Program width) (hlaw : Law program 204)
    (limit : Word width) (template : Frame width) (remaining : Word width) (state : State width) (scratch : Packet width)
    (oc nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width)
    (hoc : (capacity template false).val=oc) (hnc : (capacity template true).val=nc)
    (hom : DescriptorRep (metadata template false) oc oh) (hnm : DescriptorRep (metadata template true) nc nh) :
    let old:=WordHashWordMigrationBatch.execute (WordHashFramedBank.start limit template false) oc
      (WordHashFramedBank.start limit template true) nc oh nh remaining state
    Refines (batch program limit template remaining state scratch) old.state true old.work old.transfers
      (flatten (WordHashWordMigrationCalls.batch false true (WordHashFramedBank.start limit template false) oc
        (WordHashFramedBank.start limit template true) nc oh nh remaining state)).length := by
  generalize heq : remaining.val=n
  induction n using Nat.strongRecOn generalizing remaining state with
  | ind n ih =>
    subst n
    by_cases hz : remaining.val=0
    · rw [batch,dite_eq_left hz,WordHashWordMigrationBatch.execute,dite_eq_left hz,
        WordHashWordMigrationCalls.batch,dite_eq_left hz]
      exact ⟨rfl,rfl,rfl,rfl,by simp [flatten]⟩
    · rw [batch,dite_eq_right hz,WordHashWordMigrationBatch.execute,dite_eq_right hz,
        WordHashWordMigrationCalls.batch,dite_eq_right hz]
      by_cases hc : state.oldCount.val=0
      · simp only [hc,ite_true]
        exact ⟨rfl,rfl,rfl,rfl,by simp [flatten]⟩
      · simp only [hc,ite_false]
        have hs:=transfer_refinement program hlaw limit template state scratch oc nc oh nh hw hb hoc hnc hom hnm
        dsimp only [Refines] at hs
        have hv:=word_value width (remaining.val-1) (by have h:=remaining.isLt;omega)
        have ht:=ih (remaining.val-1) (by omega) (word width (remaining.val-1))
          (WordHashWordTransfer.execute (WordHashFramedBank.start limit template false) oc
            (WordHashFramedBank.start limit template true) nc state oh nh).state hv
        dsimp only [Refines] at ht ⊢
        rw [hs.1]
        simp only [flatten,List.flatMap_append,List.length_append] at hs ht ⊢
        exact ⟨ht.1,True.intro,by omega,by omega,by have h:=hs.2.2.2.2;have h':=ht.2.2.2.2;omega⟩

def scheduledPut {width : Nat} (program : Program width) (limit : Word width) (template : Frame width)
    (state : State width) (scratch : Packet width) (key value : Word width) : Outcome width :=
  let edited:=dual program limit template state scratch key value
  if edited.accepted then
    let migrated:=batch program limit template (word width 4) edited.state scratch
    ⟨migrated.state,true,20+edited.work+migrated.work,edited.hashes+migrated.hashes,migrated.transfers⟩
  else ⟨edited.state,false,14+edited.work,edited.hashes,0⟩

theorem scheduled_put_refinement {width : Nat} (program : Program width) (hlaw : Law program 204)
    (limit : Word width) (template : Frame width) (state : State width) (scratch : Packet width)
    (key value : Word width) (oc nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width)
    (hoc : (capacity template false).val=oc) (hnc : (capacity template true).val=nc)
    (hom : DescriptorRep (metadata template false) oc oh) (hnm : DescriptorRep (metadata template true) nc nh) :
    let old:=WordHashWordMigrationBatch.scheduledPut (WordHashFramedBank.start limit template false) oc
      (WordHashFramedBank.start limit template true) nc state oh nh key value
    Refines (scheduledPut program limit template state scratch key value) old.result.state old.accepted old.result.work old.result.transfers
      (flatten (WordHashWordScheduleCalls.put false true (WordHashFramedBank.start limit template false) oc
        (WordHashFramedBank.start limit template true) nc state oh nh key value)).length := by
  have hd:=dual_refinement program hlaw limit template state scratch key value oc nc oh nh hw hb hoc hnc hom hnm
  unfold scheduledPut WordHashWordMigrationBatch.scheduledPut WordHashWordScheduleCalls.put
  dsimp only
  rw [hd.2.1,hd.1]
  split
  · have ht:=batch_refinement program hlaw limit template (word width 4)
      (WordHashWordDual.put (WordHashFramedBank.start limit template false) oc
        (WordHashFramedBank.start limit template true) nc state oh nh key value).state scratch oc nc oh nh hw hb hoc hnc hom hnm
    dsimp only [Refines] at ht ⊢
    simp only [flatten,List.flatMap_append,List.length_append] at hd ht ⊢
    exact ⟨ht.1,True.intro,ht.2.2.1,by omega,by have h:=hd.2.2.2.2;have h':=ht.2.2.2.2;rw [hd.2.2.2.1] at h;omega⟩
  · dsimp only [Refines]
    exact ⟨rfl,rfl,rfl,hd.2.2.2.1,by have h:=hd.2.2.2.2;rw [hd.2.2.2.1] at h;omega⟩

def eraseBoth {width : Nat} (program : Program width) (limit : Word width) (template : Frame width)
    (state : State width) (scratch : Packet width) (key : Word width) : Outcome width :=
  let first:=erase program limit template false (oldState state) scratch key
  let both:=installOld state first.1.bank
  let second:=erase program limit template true (newState both) scratch key
  ⟨installNew both second.1.bank,true,30+first.1.work+4+30+second.1.work+4+8,first.2+second.2,0⟩

theorem erase_both_refinement {width : Nat} (program : Program width) (hlaw : Law program 204)
    (limit : Word width) (template : Frame width) (state : State width) (scratch : Packet width)
    (key : Word width) (oc nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width)
    (hoc : (capacity template false).val=oc) (hnc : (capacity template true).val=nc)
    (hom : DescriptorRep (metadata template false) oc oh) (hnm : DescriptorRep (metadata template true) nc nh) :
    let old:=WordHashWordEraseSchedule.erase (WordHashFramedBank.start limit template false) oc
      (WordHashFramedBank.start limit template true) nc state oh nh key
    Refines (eraseBoth program limit template state scratch key) old.state true old.work 0
      (flatten (WordHashWordScheduleCalls.erase false true (WordHashFramedBank.start limit template false) oc
        (WordHashFramedBank.start limit template true) nc state oh nh key)).length := by
  have hf:=erase_refinement program hlaw limit template false (oldState state) scratch key oc oh hw hb hoc hom
  dsimp only at hf
  unfold eraseBoth WordHashWordEraseSchedule.erase WordHashWordScheduleCalls.erase
  dsimp only
  rw [hf.1,hf.2.2.2.2]
  have hs:=erase_refinement program hlaw limit template true
    (newState (installOld state (WordHashWordSlotTrace.erase (WordHashFramedBank.start limit template false) oc (oldState state) oh key).bank))
    scratch key nc nh hw hb hnc hnm
  dsimp only at hs
  rw [hs.1,hs.2.2.2.2]
  simp only [Refines,flatten,List.flatMap_cons,List.flatMap_nil,WordHashWordBankCalls.expand,
    WordHashWordBankCalls.input,List.length_append,List.append_nil,WordHashWordSlotTrace.erase]
  dsimp only [oldState,newState,WordHashWordSlotTrace.erase] at hf hs ⊢
  refine ⟨?_,?_,?_,?_,?_⟩ <;> first | rfl | exact True.intro |
    (have h:=hf.2.2.2.1;have h':=hs.2.2.2.1;omega)

def scheduledErase {width : Nat} (program : Program width) (limit : Word width) (template : Frame width)
    (state : State width) (scratch : Packet width) (key : Word width) : Outcome width :=
  let edited:=eraseBoth program limit template state scratch key
  let migrated:=batch program limit template (word width 4) edited.state scratch
  ⟨migrated.state,true,16+edited.work+migrated.work,edited.hashes+migrated.hashes,migrated.transfers⟩

theorem scheduled_erase_refinement {width : Nat} (program : Program width) (hlaw : Law program 204)
    (limit : Word width) (template : Frame width) (state : State width) (scratch : Packet width)
    (key : Word width) (oc nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width)
    (hoc : (capacity template false).val=oc) (hnc : (capacity template true).val=nc)
    (hom : DescriptorRep (metadata template false) oc oh) (hnm : DescriptorRep (metadata template true) nc nh) :
    let old:=WordHashWordEraseSchedule.scheduledErase (WordHashFramedBank.start limit template false) oc
      (WordHashFramedBank.start limit template true) nc state oh nh key
    Refines (scheduledErase program limit template state scratch key) old.state true old.work old.transfers
      (flatten (WordHashWordScheduleCalls.scheduledErase false true (WordHashFramedBank.start limit template false) oc
        (WordHashFramedBank.start limit template true) nc state oh nh key)).length := by
  have hd:=erase_both_refinement program hlaw limit template state scratch key oc nc oh nh hw hb hoc hnc hom hnm
  dsimp only [Refines] at hd
  unfold scheduledErase WordHashWordEraseSchedule.scheduledErase WordHashWordScheduleCalls.scheduledErase
  dsimp only
  rw [hd.1]
  have ht:=batch_refinement program hlaw limit template (word width 4)
    (WordHashWordEraseSchedule.erase (WordHashFramedBank.start limit template false) oc
      (WordHashFramedBank.start limit template true) nc state oh nh key).state scratch oc nc oh nh hw hb hoc hnc hom hnm
  dsimp only [Refines] at ht ⊢
  simp only [flatten,List.flatMap_append,List.length_append] at hd ht ⊢
  exact ⟨ht.1,True.intro,ht.2.2.1,by omega,by have h:=hd.2.2.2.2;have h':=ht.2.2.2.2;omega⟩

def Schedules {width : Nat} (program : Program width) (limit : Word width) (template : Frame width)
    (state : State width) (oc nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc) : Prop :=
  ∀ scratch key value,
    let ob:=WordHashFramedBank.start limit template false
    let nb:=WordHashFramedBank.start limit template true
    let p:=WordHashWordMigrationBatch.scheduledPut ob oc nb nc state oh nh key value
    let e:=WordHashWordEraseSchedule.scheduledErase ob oc nb nc state oh nh key
    Refines (scheduledPut program limit template state scratch key value) p.result.state p.accepted p.result.work p.result.transfers
      (flatten (WordHashWordScheduleCalls.put false true ob oc nb nc state oh nh key value)).length ∧
    Refines (scheduledErase program limit template state scratch key) e.state true e.work e.transfers
      (flatten (WordHashWordScheduleCalls.scheduledErase false true ob oc nb nc state oh nh key)).length

theorem framed_schedules {width : Nat} (limit : Word width) (template : Frame width) (state : State width)
    (oc nc : Nat) (oh : Word width → Fin oc) (nh : Word width → Fin nc)
    (hw : 14<2^width) (hb : 1+7*limit.val<2^width)
    (hoc : (capacity template false).val=oc) (hnc : (capacity template true).val=nc)
    (hom : DescriptorRep (metadata template false) oc oh) (hnm : DescriptorRep (metadata template true) nc nh) :
    Schedules (WordHashSnapshotErase.program width) limit template state oc nc oh nh := by
  intro scratch key value
  exact ⟨scheduled_put_refinement _ (WordHashSnapshotErase.program_law width) limit template state scratch key value oc nc oh nh hw hb hoc hnc hom hnm,
    scheduled_erase_refinement _ (WordHashSnapshotErase.program_law width) limit template state scratch key oc nc oh nh hw hb hoc hnc hom hnm⟩

theorem initialized_migration {width : Nat} (hw : 0<width) (limit : Word width)
    (heap : Word width → Word width) (initialRaw : Word width) (inputs : List (WordHashSeedProducerHistory.Input width))
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val heap (WordHashSeededRequest.initialHash (WordHashSeedMetadata.sample hw initialRaw))=some state ∧
      let out:=WordHashSharedHistory.run hw limit state (WordHashSeedFixed.initialFixed hw (WordHashSeedMetadata.sample hw initialRaw)) inputs
      ∀ oc nc oh nh os ns,out.state.layout=.active oc nc oh nh os ns →
        Schedules (WordHashSnapshotErase.program width) limit (WordHashFlatControl.encode out.state out.fixed)
          (WordHashArenaMode.dualState out.state) oc nc oh nh := by
  obtain ⟨state,hi,hstate,hfixed,hrep,hhash,hcost⟩:=
    WordHashSharedHistory.initialized_shared_controller hw limit heap initialRaw inputs hl hspace
  dsimp only at hrep ⊢
  refine ⟨state,hi,?_⟩
  intro oc nc oh nh os ns hmode
  have ho:=WordHashFramedBank.encoded_descriptor hw _ _ false (⟨oc,oh⟩ : WordHashArenaEpoch.Descriptor width) hrep
    (by simp only [WordHashFramedBank.descriptorAt,hmode])
  have hn:=WordHashFramedBank.encoded_descriptor hw _ _ true (⟨nc,nh⟩ : WordHashArenaEpoch.Descriptor width) hrep
    (by simp only [WordHashFramedBank.descriptorAt,hmode])
  exact framed_schedules limit _ _ oc nc oh nh (by omega) (by omega) ho.1 hn.1 ho.2 hn.2

end DynamicLexBFS.WordHashSnapshotControl
