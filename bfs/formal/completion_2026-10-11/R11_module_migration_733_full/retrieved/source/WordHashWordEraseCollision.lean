module
public import WordHashWordCollisionWork
public import WordHashWordEraseSites
public import WordHashBucketMean
public import WordHashScalarMean

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordEraseCollision
open WordHashLookupPacket WordHashWordProgram WordHashWordFields
open WordHashWordCollisionWork (collisions)

def tailCollisions {width : Nat} (start cap : Nat) (bank : WordHashHeapPut.State width)
    (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width)) : Nat :=
  (((WordHashHeapBank.load bank.memory start cap bank.liveCount bank.liveCount).map WordHashSlotPayload.payload).map
    (fun entry=>collisions hash records entry.1)).getD 0

theorem tail_reference {width : Nat} (leftStart rightStart cap : Nat)
    (left right : WordHashHeapPut.State width) (leftHash rightHash : Word width → Fin cap)
    (leftNames rightNames : List (WordHashGlobalBuild.Entry width))
    (hl : WordHashLazyAPI.Rep leftHash cap leftNames (WordHashHeapPut.view leftStart cap left))
    (hr : WordHashLazyAPI.Rep rightHash cap rightNames (WordHashHeapPut.view rightStart cap right))
    (hc : WordHashSlotPayload.Coupled (WordHashLazyBank.project cap (WordHashHeapPut.view leftStart cap left))
      (WordHashLazyBank.project cap (WordHashHeapPut.view rightStart cap right))) :
    tailCollisions leftStart cap left leftHash leftNames=tailCollisions rightStart cap right leftHash rightNames := by
  have ht:=WordHashWordSlotTrace.heap_tail_equal leftStart rightStart cap left right leftHash rightHash leftNames rightNames hl hr hc
  have hp:=WordHashCollisionCandidates.lazy_keys_perm cap leftHash rightHash leftNames rightNames _ _ hl hr hc
  have hf : (fun entry : WordHashGlobalBuild.Entry width=>collisions leftHash leftNames entry.1)=
      (fun entry : WordHashGlobalBuild.Entry width=>collisions leftHash rightNames entry.1) :=by
    funext entry
    exact WordHashCollisionCandidates.collisions_perm (WordHashLogicalRecords.hashView leftHash) entry.1.val _ _ hp
  unfold tailCollisions
  rw [ht,hf]

theorem erase_charge {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project state.memory start cap initialized live))
    (hhash : state.packet.query=word width (hash state.packet.value).val) (hf : start+7*cap<2^width) :
    WordHashWordEraseSites.charge (WordHashWordEraseSites.events start cap initialized live hash state)≤
      65536*(1+collisions hash records state.packet.value+
        tailCollisions start cap ⟨state.memory,initialized,live⟩ hash records) := by
  have hw:=hr.width_bound
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h1:=word_value width 1 (by omega)
  have hq:=WordHashWordCollisionWork.query_work start cap initialized live state hash records hr hhash hf
  have hquery:=WordHashWordQueryProgram.represented_query start cap initialized live state hash records hr hhash hf
  dsimp only at hquery
  let input : Machine width:=
    {(WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine with
      packet:={(WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine.packet with cursor:=live}}
  have hm : input.memory=state.memory:=hquery.2.2.2.1
  have hc : input.packet.cursor=live:=rfl
  have hload:=WordHashWordRecordLoad.load_refinement start cap initialized live input hf (by omega)
  dsimp only [WordHashWordRecordLoad.expected] at hload
  rw [hm,hc] at hload
  have ht : test (environment width start cap initialized live)
      (WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine WordHashWordErase.missing=
      (decide ((WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).answerTag.val=0),3) :=by
    simp only [WordHashWordErase.missing,test,evaluate,WordHashScalarLanguage.get,h0,hquery.1]
  unfold WordHashWordEraseSites.events
  dsimp only
  rw [ht]
  by_cases hz : (WordHashHeapBank.lookup state.memory start cap initialized live hash state.packet.value).answerTag.val=0
  · simp only [hz,decide_true,ite_true,WordHashWordEraseSites.charge,List.map,List.sum_cons,List.sum_nil]
    omega
  · simp only [hz,decide_false,Bool.false_eq_true,ite_false]
    cases hl : WordHashHeapBank.load state.memory start cap live live with
    | none =>
      rw [hl] at hload
      dsimp only at hload
      have hmissing : test (environment width start cap initialized live)
          (run (environment width start cap initialized live) WordHashWordRecordLoad.loadCode input).1 WordHashWordErase.loadMissing=(true,3) :=by
        simp only [hload,WordHashWordErase.loadMissing,test,evaluate,WordHashScalarLanguage.get,h0,decide_true]
      dsimp only [input] at hmissing
      simp only [hmissing,ite_true,WordHashWordEraseSites.charge,List.map,List.sum_cons,List.sum_nil]
      omega
    | some node =>
      rw [hl] at hload
      dsimp only at hload
      have hmissing : test (environment width start cap initialized live)
          (run (environment width start cap initialized live) WordHashWordRecordLoad.loadCode input).1 WordHashWordErase.loadMissing=(false,3) :=by
        simp only [hload,WordHashWordErase.loadMissing,test,evaluate,WordHashScalarLanguage.get,h0,h1,Nat.one_ne_zero,decide_false]
      dsimp only [input] at hmissing
      dsimp only [input] at hload
      have hfirst:=WordHashWordCollisionWork.unlink_work start cap ⟨state.memory,initialized,live⟩ hash records state.packet.value hr hf
      have htwo:=WordHashWordCollisionWork.two_unlink_work start cap ⟨state.memory,initialized,live⟩ hash records state.packet.value node.key hr hf
      have hplant:=WordHashWordCollisionWork.plant_work start cap
        (WordHashWordErase.unlink start cap hash (WordHashWordErase.unlink start cap hash ⟨state.memory,initialized,live⟩ state.packet.value).bank node.key).bank
        hash (evaluate (environment width start cap initialized live)
          (WordHashWordQueryProgram.execute (environment width start cap initialized live) state).machine
          (.subtract (.register .cursor) (.literal 1))).1 node.key node.value hf (by omega)
      rw [hmissing]
      simp only [Bool.false_eq_true,ite_false,hload,tailCollisions,hl,Option.map_some,Option.getD_some,WordHashSlotPayload.payload]
      split <;> simp only [WordHashWordEraseSites.charge,List.map,List.sum_cons,List.sum_nil] <;> omega

theorem erase_work {width : Nat} (start cap : Nat) (initialized live : Word width) (state : Machine width)
    (hash : Word width → Fin cap) (records : List (WordHashGlobalBuild.Entry width))
    (hr : WordHashLazyAPI.Rep hash cap records (WordHashHeapBank.project state.memory start cap initialized live))
    (hhash : state.packet.query=word width (hash state.packet.value).val) (hf : start+7*cap<2^width) :
    (WordHashWordErase.execute start cap initialized live hash state).work≤
      256+65536*(1+collisions hash records state.packet.value+
        tailCollisions start cap ⟨state.memory,initialized,live⟩ hash records) := by
  have he:=erase_charge start cap initialized live state hash records hr hhash hf
  have hw:=WordHashWordEraseSites.work_covered start cap initialized live hash state (by have h:=hr.width_bound;omega)
  omega

theorem coupled_reference_work {width : Nat} (leftStart rightStart cap : Nat)
    (left right : WordHashHeapPut.State width) (leftHash rightHash : Word width → Fin cap)
    (leftNames rightNames : List (WordHashGlobalBuild.Entry width)) (key : Word width)
    (hl : WordHashLazyAPI.Rep leftHash cap leftNames (WordHashHeapPut.view leftStart cap left))
    (hr : WordHashLazyAPI.Rep rightHash cap rightNames (WordHashHeapPut.view rightStart cap right))
    (hc : WordHashSlotPayload.Coupled (WordHashLazyBank.project cap (WordHashHeapPut.view leftStart cap left))
      (WordHashLazyBank.project cap (WordHashHeapPut.view rightStart cap right))) (hf : leftStart+7*cap<2^width) :
    (WordHashWordSlotTrace.erase leftStart cap left leftHash key).work≤
      256+65536*(1+collisions leftHash rightNames key+tailCollisions rightStart cap right leftHash rightNames) := by
  have he:=erase_work leftStart cap left.headCount left.liveCount
    (WordHashWordErase.entry left (word width (leftHash key).val) left.liveCount key (word width 0)) leftHash leftNames hl rfl hf
  have hp:=WordHashCollisionCandidates.coupled_candidate_collisions cap leftHash rightHash leftNames rightNames _ _ hl hr hc
    (WordHashLogicalRecords.hashView leftHash) key.val
  change collisions leftHash leftNames key=collisions leftHash rightNames key at hp
  have ht:=tail_reference leftStart rightStart cap left right leftHash rightHash leftNames rightNames hl hr hc
  change (WordHashWordSlotTrace.erase leftStart cap left leftHash key).work≤
    256+65536*(1+collisions leftHash leftNames key+tailCollisions leftStart cap left leftHash leftNames) at he
  rw [hp,ht] at he
  exact he

open WeightedPrimitiveCost

theorem weighted_collision_sum {σ : Type} (hash : σ → Nat → Nat) (weight : σ → Nat) (seeds : List σ)
    (names : List Nat) (query cap bound : Nat)
    (hu : ∀ name∈names,name≠query → cap*weighted weight (WordHashBucketMean.collision hash query name) seeds≤bound) :
    cap*weighted weight (fun seed=>WordHashCollisionCandidates.collisions (hash seed) query names) seeds≤names.length*bound := by
  induction names with
  | nil => simp only [WordHashCollisionCandidates.collisions,weighted_zero,List.length_nil,Nat.mul_zero,Nat.zero_mul];exact Nat.le_refl _
  | cons name rest ih =>
    have hr:=ih (fun other ho=>hu other (List.mem_cons_of_mem _ ho))
    by_cases he : name=query
    · have hf : (fun seed=>WordHashCollisionCandidates.collisions (hash seed) query (name::rest))=
          (fun seed=>WordHashCollisionCandidates.collisions (hash seed) query rest) :=by
        funext seed;simp [WordHashCollisionCandidates.collisions,he]
      rw [hf]
      exact Nat.le_trans hr (Nat.mul_le_mul_right bound (by simp))
    · have hf : (fun seed=>WordHashCollisionCandidates.collisions (hash seed) query (name::rest))=
          (fun seed=>WordHashBucketMean.collision hash query name seed+WordHashCollisionCandidates.collisions (hash seed) query rest) :=by
        funext seed;simp [WordHashCollisionCandidates.collisions,WordHashBucketMean.collision,he]
      rw [hf,weighted_add,Nat.mul_add]
      have hp:=hu name List.mem_cons_self he
      simpa only [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm] using Nat.add_le_add hp hr

theorem collision_mean {σ : Type} (hash : σ → Nat → Nat) (weight : σ → Nat) (seeds : List σ)
    (names : List Nat) (query cap factor : Nat) (hb : 0<cap) (hl : names.length≤cap)
    (hu : ∀ name∈names,name≠query → cap*weighted weight (WordHashBucketMean.collision hash query name) seeds≤factor*mass weight seeds) :
    weighted weight (fun seed=>WordHashCollisionCandidates.collisions (hash seed) query names) seeds≤factor*mass weight seeds := by
  have h:=weighted_collision_sum hash weight seeds names query cap (factor*mass weight seeds) hu
  have hs:=Nat.mul_le_mul_right (factor*mass weight seeds) hl
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h hs) hb

theorem erase_mean {σ : Type} {width : Nat} (start referenceStart cap : Nat)
    (hash : σ → Word width → Fin cap) (banks : σ → WordHashHeapPut.State width)
    (records : σ → List (WordHashGlobalBuild.Entry width))
    (reference : WordHashHeapPut.State width) (referenceHash : Word width → Fin cap)
    (referenceNames : List (WordHashGlobalBuild.Entry width)) (key : Word width)
    (weight : σ → Nat) (seeds : List σ) (factor : Nat)
    (href : WordHashLazyAPI.Rep referenceHash cap referenceNames (WordHashHeapPut.view referenceStart cap reference))
    (hr : ∀ seed∈seeds,WordHashLazyAPI.Rep (hash seed) cap (records seed) (WordHashHeapPut.view start cap (banks seed)))
    (hc : ∀ seed∈seeds,WordHashSlotPayload.Coupled (WordHashLazyBank.project cap (WordHashHeapPut.view start cap (banks seed)))
      (WordHashLazyBank.project cap (WordHashHeapPut.view referenceStart cap reference)))
    (hf : start+7*cap<2^width)
    (hu : ∀ query : Word width,∀ name∈WordHashArrayKeys.keys referenceNames,name≠query.val →
      cap*weighted weight (WordHashBucketMean.collision (fun seed=>WordHashLogicalRecords.hashView (hash seed)) query.val name) seeds≤factor*mass weight seeds) :
    weighted weight (fun seed=>(WordHashWordSlotTrace.erase start cap (banks seed) (hash seed) key).work) seeds≤
      (256+65536*(1+2*factor))*mass weight seeds := by
  have hb : 0<cap:=by have h:=(referenceHash (word width 0)).isLt;omega
  have hlrec : referenceNames.length≤cap:=by rw [←href.model.count_eq];exact href.model.count_le
  have hl : (WordHashArrayKeys.keys referenceNames).length≤cap:=by
    simpa only [WordHashArrayKeys.keys,WordHashLogicalRecords.logical,List.length_map] using hlrec
  have hm : ∀ query : Word width,weighted weight (fun seed=>collisions (hash seed) referenceNames query) seeds≤factor*mass weight seeds :=by
    intro query
    exact collision_mean (fun seed=>WordHashLogicalRecords.hashView (hash seed)) weight seeds _ query.val cap factor hb hl (hu query)
  have ht : weighted weight (fun seed=>tailCollisions referenceStart cap reference (hash seed) referenceNames) seeds≤factor*mass weight seeds :=by
    cases hs : WordHashHeapBank.load reference.memory referenceStart cap reference.liveCount reference.liveCount with
    | none =>
      simp only [tailCollisions,hs,Option.map_none,Option.getD_none]
      rw [weighted_zero];exact Nat.zero_le _
    | some node =>
      simpa only [tailCollisions,hs,Option.map_some,Option.getD_some,WordHashSlotPayload.payload] using hm node.key
  have h:=weighted_mono weight
    (fun seed=>(WordHashWordSlotTrace.erase start cap (banks seed) (hash seed) key).work)
    (fun seed=>256+65536*(1+collisions (hash seed) referenceNames key+tailCollisions referenceStart cap reference (hash seed) referenceNames)) seeds
    (by intro seed hs;exact coupled_reference_work start referenceStart cap (banks seed) reference (hash seed) referenceHash (records seed) referenceNames key (hr seed hs) href (hc seed hs) hf)
  rw [weighted_add,weighted_constant,WordHashScalarMean.weighted_scale,weighted_add,weighted_add,weighted_constant] at h
  have hq:=hm key
  simp only [Nat.one_mul] at h
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul]
  omega

theorem put_mean {σ : Type} {width : Nat} (start referenceStart cap : Nat)
    (hash : σ → Word width → Fin cap) (banks : σ → WordHashHeapPut.State width)
    (records : σ → List (WordHashGlobalBuild.Entry width))
    (reference : WordHashHeapPut.State width) (referenceHash : Word width → Fin cap)
    (referenceNames : List (WordHashGlobalBuild.Entry width)) (key value : Word width)
    (weight : σ → Nat) (seeds : List σ) (factor : Nat)
    (href : WordHashLazyAPI.Rep referenceHash cap referenceNames (WordHashHeapPut.view referenceStart cap reference))
    (hr : ∀ seed∈seeds,WordHashLazyAPI.Rep (hash seed) cap (records seed) (WordHashHeapPut.view start cap (banks seed)))
    (hc : ∀ seed∈seeds,WordHashSlotPayload.Coupled (WordHashLazyBank.project cap (WordHashHeapPut.view start cap (banks seed)))
      (WordHashLazyBank.project cap (WordHashHeapPut.view referenceStart cap reference)))
    (hf : start+7*cap<2^width)
    (hu : ∀ name∈WordHashArrayKeys.keys referenceNames,name≠key.val →
      cap*weighted weight (WordHashBucketMean.collision (fun seed=>WordHashLogicalRecords.hashView (hash seed)) key.val name) seeds≤factor*mass weight seeds) :
    weighted weight (fun seed=>(WordHashWordSlotPut.execute start cap (banks seed) (hash seed) key value).work) seeds≤
      (4096*(1+factor))*mass weight seeds := by
  have hb : 0<cap:=by have h:=(referenceHash (word width 0)).isLt;omega
  have hlrec : referenceNames.length≤cap:=by rw [←href.model.count_eq];exact href.model.count_le
  have hl : (WordHashArrayKeys.keys referenceNames).length≤cap:=by
    simpa only [WordHashArrayKeys.keys,WordHashLogicalRecords.logical,List.length_map] using hlrec
  have hm:=collision_mean (fun seed=>WordHashLogicalRecords.hashView (hash seed)) weight seeds _ key.val cap factor hb hl hu
  change weighted weight (fun seed=>collisions (hash seed) referenceNames key) seeds≤factor*mass weight seeds at hm
  have h:=weighted_mono weight
    (fun seed=>(WordHashWordSlotPut.execute start cap (banks seed) (hash seed) key value).work)
    (fun seed=>4096*(1+collisions (hash seed) referenceNames key)) seeds (by
      intro seed hs
      have he:=WordHashWordCollisionWork.put_work start cap (banks seed).headCount (banks seed).liveCount value
        (WordHashWordErase.entry (banks seed) (word width ((hash seed) key).val) (banks seed).liveCount key (word width 0))
        (hash seed) (records seed) (hr seed hs) rfl hf
      have hp:=WordHashCollisionCandidates.coupled_candidate_collisions cap (hash seed) referenceHash (records seed) referenceNames _ _
        (hr seed hs) href (hc seed hs) (WordHashLogicalRecords.hashView (hash seed)) key.val
      change collisions (hash seed) (records seed) key=collisions (hash seed) referenceNames key at hp
      change (WordHashWordSlotPut.execute start cap (banks seed) (hash seed) key value).work≤4096*(1+collisions (hash seed) (records seed) key) at he
      rw [hp] at he;exact he)
  rw [WordHashScalarMean.weighted_scale,weighted_add,weighted_constant] at h
  simp only [Nat.one_mul] at h
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul]
  omega

end DynamicLexBFS.WordHashWordEraseCollision
