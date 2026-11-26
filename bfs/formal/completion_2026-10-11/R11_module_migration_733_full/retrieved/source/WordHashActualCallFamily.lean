module
public import WordHashActualCallSafety

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashActualCallFamily
open WordHashLookupPacket WordHashWordBankCalls WordHashSeedMetadata
open WordHashWordCallEpochHistory (Entry Matched)
open WordHashWordCallContext (Related)
open WordHashResizeMode (Edit)

def calls {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) : List (Word width) → List (Entry width)
  | [] => []
  | initialRaw::draws =>
    ((WordHashArenaInitialized.initial limit.val memory (WordHashSeededRequest.initialHash (sample hw initialRaw))).map
      (fun state=>WordHashActualCallSkeleton.entries hw limit state initialRaw edits draws)).getD []

theorem calls_of_initial {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (initialRaw : Word width) (draws : List (Word width)) (state : WordHashArenaMode.State width)
    (hi : WordHashArenaInitialized.initial limit.val memory (WordHashSeededRequest.initialHash (sample hw initialRaw))=some state) :
    calls hw limit memory edits (initialRaw::draws)=WordHashActualCallSkeleton.entries hw limit state initialRaw edits draws := by
  unfold calls
  dsimp only
  rw [hi]
  rfl

theorem charge_projection {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (world : List (Word width)) :
    WordHashActualRawLaw.bankCharge hw limit memory edits world=
      ((calls hw limit memory edits world).map (fun entry=>work entry.2)).sum := by
  cases world with
  | nil => rfl
  | cons initialRaw draws =>
    unfold calls WordHashActualRawLaw.bankCharge
    dsimp only
    cases hi : WordHashArenaInitialized.initial limit.val memory (WordHashSeededRequest.initialHash (sample hw initialRaw)) with
    | none => rfl
    | some state =>
      simp only [Option.map_some,Option.getD_some]
      have hp:=WordHashActualCallSkeleton.entries_projection hw limit state initialRaw edits draws
      dsimp only [WordHashActualCallSkeleton.requests] at hp
      rw [←hp]
      simp only [charge,List.map_map,Function.comp_def]

theorem calls_safe {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (world : List (Word width)) (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∀ entry∈calls hw limit memory edits world,entry.2.start+7*entry.2.cap<2^width := by
  cases world with
  | nil => intro entry he;cases he
  | cons initialRaw draws =>
    obtain ⟨state,hi,hs⟩:=WordHashActualCallSafety.initialized_safe hw limit memory initialRaw edits draws hl hspace
    rw [calls_of_initial hw limit memory edits initialRaw draws state hi]
    intro entry he
    have hm : entry.2∈(WordHashActualCallSkeleton.entries hw limit state initialRaw edits draws).map Prod.snd:=
      List.mem_map.mpr ⟨entry,he,rfl⟩
    rw [WordHashActualCallSkeleton.entries_projection hw limit state initialRaw edits draws] at hm
    exact hs entry.2 hm

theorem matched_calls {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (li ri : Word width) (left right : List (Word width))
    (hl : left.length=edits.length) (hr : right.length=edits.length)
    (hlimit : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    Matched (calls hw limit memory edits (li::left)) (calls hw limit memory edits (ri::right)) := by
  obtain ⟨ls,rs,hli,hri,hm⟩:=WordHashActualCallSkeleton.initialized_matched hw limit memory memory li ri edits left right hl hr hlimit hspace
  rw [calls_of_initial hw limit memory edits li left ls hli,calls_of_initial hw limit memory edits ri right rs hri]
  exact hm

theorem calls_count {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (initialRaw : Word width) (draws : List (Word width)) (hlen : draws.length=edits.length)
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    (calls hw limit memory edits (initialRaw::draws)).length≤10*edits.length := by
  obtain ⟨state,hi,ho,hv,hb⟩:=WordHashArenaInitialized.initial_correct limit.val memory
    (WordHashSeededRequest.initialHash (sample hw initialRaw)) hl hspace
  rw [calls_of_initial hw limit memory edits initialRaw draws state hi]
  exact WordHashActualEpochCoordinates.initialized_entry_count hw limit memory initialRaw state edits draws hlen hl hspace hi

theorem calls_coordinates {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (initialRaw : Word width) (draws : List (Word width)) (hlen : draws.length=edits.length)
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∀ entry∈calls hw limit memory edits (initialRaw::draws),∃ spec,
      ((initialRaw::draws).map (sample hw))[entry.1]?=some spec.2 ∧ WordHashSeededRequest.Matches spec ⟨entry.2.cap,entry.2.hash⟩ := by
  obtain ⟨state,hi,hc⟩:=WordHashActualEpochCoordinates.initialized_call_coordinates hw limit memory initialRaw edits draws hlen hl hspace
  rw [calls_of_initial hw limit memory edits initialRaw draws state hi]
  exact hc

theorem indexed_context {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (li ri : Word width) (left right : List (Word width))
    (hl : left.length=edits.length) (hr : right.length=edits.length) (hlimit : 4≤limit.val) (hspace : 14*limit.val+7<2^width)
    (index : Nat) (reference : Entry width) (he : (calls hw limit memory edits (ri::right))[index]?=some reference) :
    ∃ actual,(calls hw limit memory edits (li::left))[index]?=some actual ∧ actual.1=reference.1 ∧ Related actual.2 reference.2 := by
  have hm:=matched_calls hw limit memory edits li ri left right hl hr hlimit hspace
  have hn:=WordHashActualCallSkeleton.matched_length _ _ hm
  have hb : index<(calls hw limit memory edits (li::left)).length:=by
    rw [hn];exact (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨a,r,ha,hre,hepoch,hrel⟩:=WordHashActualCallSkeleton.matched_index _ _ hm index hb
  have er : r=reference:=Option.some.inj (hre.symm.trans he)
  subst r
  exact ⟨a,ha,hepoch,hrel⟩

def hashAt {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (world : List (Word width)) (index : Nat) (key : Word width) : Nat :=
  (((calls hw limit memory edits world)[index]?).map (fun entry=>(entry.2.hash key).val)).getD 0

theorem indexed_hash_coordinate {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (li ri : Word width) (left right : List (Word width))
    (hl : left.length=edits.length) (hr : right.length=edits.length) (hlimit : 4≤limit.val) (hspace : 14*limit.val+7<2^width)
    (index : Nat) (reference : Entry width) (spec : WordHashSeededRequest.Spec width)
    (he : (calls hw limit memory edits (ri::right))[index]?=some reference)
    (hm : WordHashSeededRequest.Matches spec ⟨reference.2.cap,reference.2.hash⟩)
    (selected : WordHashMultiplyShift.Seed width)
    (hselected : ((li::left).map (sample hw))[reference.1]?=some selected) (key : Word width) :
    hashAt hw limit memory edits (li::left) index key=
      (((2*selected.val+1)*key.val)%(2^width))/(2^(width-spec.1)) := by
  obtain ⟨a,ha,hepoch,hrel⟩:=indexed_context hw limit memory edits li ri left right hl hr hlimit hspace index reference he
  obtain ⟨actualSpec,hcoord,hmatch⟩:=calls_coordinates hw limit memory edits li left hl hlimit hspace a (List.mem_of_getElem? ha)
  rw [hepoch] at hcoord
  have hs : actualSpec.2=selected:=Option.some.inj (hcoord.symm.trans hselected)
  have hb:=WordHashActualEpochCoordinates.matches_bits actualSpec spec _ _ hmatch hm hrel.2.2.1
  obtain ⟨good,hcap,hhash⟩:=hmatch
  have hv:=hhash key
  dsimp only [WordHashMultiplyShift.hash,WordHashMultiplyShift.multiplier] at hv
  rw [hs,hb] at hv
  unfold hashAt
  rw [ha]
  exact hv

theorem reference_records {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (initialRaw : Word width) (draws : List (Word width)) (hlen : draws.length=edits.length)
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) (index : Nat) (reference : Entry width)
    (he : (calls hw limit memory edits (initialRaw::draws))[index]?=some reference) :
    ∃ records,WordHashLazyAPI.Rep reference.2.hash reference.2.cap records
      (WordHashHeapPut.view reference.2.start reference.2.cap reference.2.bank) := by
  have hm:=matched_calls hw limit memory edits initialRaw initialRaw draws draws hlen hlen hl hspace
  have hb:=(List.getElem?_eq_some_iff.mp he).1
  obtain ⟨l,r,hle,hre,hepoch,hrel⟩:=WordHashActualCallSkeleton.matched_index _ _ hm index hb
  have hel : l=reference:=Option.some.inj (hle.symm.trans he)
  have her : r=reference:=Option.some.inj (hre.symm.trans he)
  rw [hel,her] at hrel
  obtain ⟨_,_,_,_,_,ln,rn,hln,hrn,hcouple⟩:=hrel
  exact ⟨rn,hrn⟩

def tailCollisions {width : Nat} (reference : Call width) (actual : Call width)
    (records : List (WordHashGlobalBuild.Entry width)) : Nat :=
  ((((WordHashHeapBank.load reference.bank.memory reference.start reference.cap reference.bank.liveCount reference.bank.liveCount).map
    WordHashSlotPayload.payload).map (fun entry=>WordHashWordCollisionWork.collisions actual.hash records entry.1))).getD 0

def envelope {width : Nat} (actual reference : Call width) (records : List (WordHashGlobalBuild.Entry width)) : Nat :=
  256+65536*(1+WordHashWordCollisionWork.collisions actual.hash records reference.key+tailCollisions reference actual records)

theorem related_work_bound {width : Nat} (actual reference : Call width) (records : List (WordHashGlobalBuild.Entry width))
    (hr : Related actual reference)
    (href : WordHashLazyAPI.Rep reference.hash reference.cap records (WordHashHeapPut.view reference.start reference.cap reference.bank))
    (hf : actual.start+7*actual.cap<2^width) : work actual≤envelope actual reference records := by
  rcases actual with ⟨al,ab,ac,ah,ast,ak,ao⟩
  rcases reference with ⟨rl,rb,rc,rh,rst,rk,ro⟩
  rcases hr with ⟨hl,hb,hcap,hkey,hop,an,rn,ha,hr,hcouple⟩
  dsimp only at hl hb hcap hkey hop ha hr hcouple href hf ⊢
  subst rl;subst rb;subst rc;subst rk;subst ro
  cases ao with
  | put value =>
    have he:=WordHashWordCollisionWork.put_work ab ac ast.headCount ast.liveCount value
      (WordHashWordErase.entry ast (word width (ah ak).val) ast.liveCount ak (word width 0)) ah an ha rfl hf
    have hc:=WordHashCollisionCandidates.coupled_candidate_collisions ac ah rh an records _ _ ha href hcouple
      (WordHashLogicalRecords.hashView ah) ak.val
    change WordHashWordCollisionWork.collisions ah an ak=WordHashWordCollisionWork.collisions ah records ak at hc
    change (WordHashWordSlotPut.execute ab ac ast ah ak value).work≤4096*(1+WordHashWordCollisionWork.collisions ah an ak) at he
    rw [hc] at he
    dsimp only [work,envelope]
    omega
  | erase =>
    exact WordHashWordEraseCollision.coupled_reference_work ab ab ac ast rst ah rh an records ak ha href hcouple hf

theorem actual_indexed_envelope {width : Nat} (hw : 0<width) (limit : Word width) (memory : Word width → Word width)
    (edits : List (Edit width)) (li ri : Word width) (left right : List (Word width))
    (hl : left.length=edits.length) (hr : right.length=edits.length) (hlimit : 4≤limit.val) (hspace : 14*limit.val+7<2^width)
    (index : Nat) (reference : Entry width) (records : List (WordHashGlobalBuild.Entry width))
    (he : (calls hw limit memory edits (ri::right))[index]?=some reference)
    (href : WordHashLazyAPI.Rep reference.2.hash reference.2.cap records
      (WordHashHeapPut.view reference.2.start reference.2.cap reference.2.bank)) :
    ∃ actual,(calls hw limit memory edits (li::left))[index]?=some actual ∧
      actual.1=reference.1 ∧ Related actual.2 reference.2 ∧ work actual.2≤envelope actual.2 reference.2 records := by
  have hm:=matched_calls hw limit memory edits li ri left right hl hr hlimit hspace
  have hn:=WordHashActualCallSkeleton.matched_length _ _ hm
  have hb : index<(calls hw limit memory edits (li::left)).length:=by
    rw [hn];exact (List.getElem?_eq_some_iff.mp he).1
  obtain ⟨a,r,ha,hre,hepoch,hrel⟩:=WordHashActualCallSkeleton.matched_index _ _ hm index hb
  have er : r=reference:=Option.some.inj (hre.symm.trans he)
  subst r
  have hf:=calls_safe hw limit memory edits (li::left) hlimit hspace a (List.mem_of_getElem? ha)
  exact ⟨a,ha,hepoch,hrel,related_work_bound a.2 reference.2 records hrel href hf⟩

end DynamicLexBFS.WordHashActualCallFamily
