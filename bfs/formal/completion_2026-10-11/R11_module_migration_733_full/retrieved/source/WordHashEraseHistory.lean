module
public import WordHashEraseAPI
public import WordHashCertificateCell

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashEraseHistory
open WordHashLookupPacket WordHashGlobalBuild WordHashBoundedMap WordHashMixedHistory

theorem logical_pair (width : Nat) (records : List (Entry width)) (pair : Entry width) :
    (pair.1.val,pair.2.val)∈WordHashLogicalRecords.logical records ↔ pair∈records := by
  constructor
  · intro hp
    obtain ⟨entry,he,hpair⟩:=List.mem_map.mp hp
    have hk : entry.1=pair.1 := Fin.ext (congrArg Prod.fst hpair)
    have hv : entry.2=pair.2 := Fin.ext (congrArg Prod.snd hpair)
    have heq : entry=pair := Prod.ext hk hv
    rw [heq] at he;exact he
  · intro hp;exact List.mem_map.mpr ⟨pair,hp,rfl⟩

theorem records_nodup (width : Nat) (records : List (Entry width))
    (hn : (WordHashArrayKeys.keys records).Nodup) : records.Nodup := by
  have hkeys : (records.map (fun entry => entry.1.val)).Nodup := by
    simpa only [WordHashArrayKeys.keys,WordHashLogicalRecords.logical,List.map_map,Function.comp_def] using hn
  exact List.Pairwise.of_map (fun entry : Entry width => entry.1.val)
    (by intro left right hne he;subst right;exact hne rfl) hkeys

theorem perm_of_view (width : Nat) (left right : List (Entry width))
    (hl : (WordHashArrayKeys.keys left).Nodup) (hr : (WordHashArrayKeys.keys right).Nodup)
    (hv : view left=view right) : left.Perm right := by
  have hleft:=records_nodup width left hl
  have hright:=records_nodup width right hr
  apply List.perm_iff_count.mpr
  intro pair
  have hmem : pair∈left ↔ pair∈right := by
    rw [←logical_pair width left pair,←logical_pair width right pair,
      ←WordHashLogicalRecords.lookup_member _ pair.1.val pair.2.val hl,
      ←WordHashLogicalRecords.lookup_member _ pair.1.val pair.2.val hr]
    change view left pair.1.val=some pair.2.val ↔ view right pair.1.val=some pair.2.val
    rw [hv]
  rw [hleft.count,hright.count]
  simp only [hmem]

theorem perm_keys (width : Nat) (left right : List (Entry width)) (hp : left.Perm right) :
    (WordHashArrayKeys.keys left).Perm (WordHashArrayKeys.keys right) := by
  simpa only [WordHashArrayKeys.keys,WordHashLogicalRecords.logical,List.map_map,Function.comp_def] using
    hp.map (fun entry => entry.1.val)

theorem perm_view (width : Nat) (left right : List (Entry width)) (hp : left.Perm right)
    (hn : (WordHashArrayKeys.keys left).Nodup) : view left=view right := by
  have hr : (WordHashArrayKeys.keys right).Nodup := hn.perm (perm_keys width left right hp)
  funext query
  cases hs : view left query with
  | some value =>
    have hm:= (WordHashLogicalRecords.lookup_member _ query value hn).mp hs
    have hperm:=hp.map (fun entry => (entry.1.val,entry.2.val))
    exact ((WordHashLogicalRecords.lookup_member _ query value hr).mpr (hperm.mem_iff.mp hm)).symm
  | none =>
    cases ht : view right query with
    | none => rfl
    | some value =>
      have hm:= (WordHashLogicalRecords.lookup_member _ query value hr).mp ht
      have hperm:=hp.map (fun entry => (entry.1.val,entry.2.val))
      have he: view left query=some value := (WordHashLogicalRecords.lookup_member _ query value hn).mpr (hperm.mem_iff.mpr hm)
      rw [hs] at he;cases he

theorem perm_put (width : Nat) (left right : List (Entry width)) (hp : left.Perm right)
    (hv : view left=view right) (key value : Word width) :
    (putRecords left key value).Perm (putRecords right key value) := by
  simp only [putRecords,hv]
  cases view right key.val with
  | none => exact hp.cons _
  | some previous => exact hp.map _

theorem perm_source_put (width capacity : Nat) (left right : List (Entry width))
    (hp : left.Perm right) (hv : view left=view right) (key value : Nat) :
    (sourcePut capacity left key value).1=(sourcePut capacity right key value).1 ∧
    (sourcePut capacity left key value).2.Perm (sourcePut capacity right key value).2 := by
  have hl:=hp.length_eq
  by_cases hf : key<2^width ∧ value<2^width
  · by_cases hs : view right key≠none ∨ right.length<capacity
    · simp only [sourcePut,hf,hv,hl,hs,ite_true]
      exact ⟨rfl,perm_put width left right hp hv _ _⟩
    · simp only [sourcePut,hf,hv,hl,hs,ite_false];exact ⟨rfl,hp⟩
  · simp only [sourcePut,hf,ite_false];exact ⟨True.intro,hp⟩

theorem perm_source_step (width capacity : Nat) (left right : List (Entry width))
    (hp : left.Perm right) (hn : (WordHashArrayKeys.keys left).Nodup)
    (request : WordHashMixedHistory.Request) :
    (sourceStep capacity request left).1=(sourceStep capacity request right).1 ∧
    (sourceStep capacity request left).2.Perm (sourceStep capacity request right).2 := by
  have hv:=perm_view width left right hp hn
  cases request with
  | query key => simp only [sourceStep,hv];exact ⟨True.intro,hp⟩
  | put key value => exact perm_source_put width capacity left right hp hv key value
  | fresh key value =>
    cases hs : view right key with
    | none => simpa only [sourceStep,hv,hs] using perm_source_put width capacity left right hp hv key value
    | some value => simp only [sourceStep,hv,hs];exact ⟨True.intro,hp⟩
  | overwrite key value =>
    by_cases hf : key<2^width ∧ value<2^width
    · simp only [sourceStep,sourceOverwrite,hf];exact ⟨rfl,hp.map _⟩
    · simp only [sourceStep,sourceOverwrite,hf,ite_false];exact ⟨True.intro,hp⟩

def Represents {width buckets : Nat} (hash : Word width → Fin buckets) (capacity : Nat)
    (records : List (Entry width)) (stored : WordHashGlobalTable.Table width) : Prop :=
  ∃ physical,WordHashDenseBank.Rep hash capacity physical stored ∧ physical.Perm records

theorem query_represents (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : Represents hash capacity records stored) : WordHashBoundedAPI.lookupNat stored hash=view records := by
  obtain ⟨physical,hphysical,hperm⟩:=hr
  have hv:=perm_view width physical records hperm hphysical.2.2.1
  funext query
  rw [WordHashBoundedAPI.query width capacity buckets hash physical stored hphysical query,hv]

inductive Action where
  | legacy (request : WordHashMixedHistory.Request)
  | erase (key : Nat)

def nativeStep {width buckets : Nat} (hash : Word width → Fin buckets)
    (action : Action) (stored : WordHashGlobalTable.Table width) : Reply × WordHashGlobalTable.Table width :=
  match action with
  | .legacy request => WordHashMixedHistory.step hash request stored
  | .erase key => WordHashEraseAPI.eraseNat stored hash key

def logicalStep {width : Nat} (capacity : Nat) (action : Action)
    (records : List (Entry width)) : Reply × List (Entry width) :=
  match action with
  | .legacy request => WordHashMixedHistory.sourceStep capacity request records
  | .erase key => if key<2^width then (.done,WordHashEraseState.eraseRecords (word width key) records)
                  else (.reject .outOfRange,records)

theorem step_correct (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : Represents hash capacity records stored) (action : Action) :
    (nativeStep hash action stored).1=(logicalStep capacity action records).1 ∧
    Represents hash capacity (logicalStep capacity action records).2 (nativeStep hash action stored).2 := by
  obtain ⟨physical,hphysical,hperm⟩:=hr
  have hv:=perm_view width physical records hperm hphysical.2.2.1
  cases action with
  | legacy request =>
    have actual:=WordHashMixedHistory.step_correct width capacity buckets hash physical stored hphysical request
    have logical:=perm_source_step width capacity physical records hperm hphysical.2.2.1 request
    exact ⟨actual.1.trans logical.1,_,actual.2,logical.2⟩
  | erase key =>
    by_cases hk : key<2^width
    · obtain ⟨changed,hchanged,hreply,hmap⟩:=WordHashEraseAPI.admitted width capacity buckets hash physical stored hphysical key hk
      have hn : (WordHashArrayKeys.keys records).Nodup := hphysical.2.2.1.perm (perm_keys width physical records hperm)
      have hnew : (WordHashArrayKeys.keys (WordHashEraseState.eraseRecords (word width key) records)).Nodup :=
        WordHashDenseCompact.erase_nodup width records (word width key) hn
      have actualview : WordHashBoundedAPI.lookupNat (WordHashEraseAPI.eraseNat stored hash key).2 hash=view changed := by
        funext query;exact WordHashBoundedAPI.query width capacity buckets hash changed _ hchanged query
      have logicalview : view (WordHashEraseState.eraseRecords (word width key) records)=CertificateCellMap.put (view records) key none := by
        funext query
        have he:=WordHashDenseCompact.lookup_erase width records (word width key) query
        rw [word_value width key hk] at he
        exact he
      rw [hv] at hmap
      have equalview : view changed=view (WordHashEraseState.eraseRecords (word width key) records) :=
        actualview.symm.trans (hmap.trans logicalview.symm)
      have hp:=perm_of_view width changed _ hchanged.2.2.1 hnew equalview
      simp only [nativeStep,logicalStep,hk,ite_true]
      exact ⟨hreply,changed,hchanged,hp⟩
    · simp only [nativeStep,logicalStep,hk,ite_false,WordHashEraseAPI.eraseNat]
      exact ⟨True.intro,physical,hphysical,hperm⟩

def execute {width buckets : Nat} (hash : Word width → Fin buckets) :
    List Action → WordHashGlobalTable.Table width → List Reply × WordHashGlobalTable.Table width
  | [],stored => ([],stored)
  | action::rest,stored =>
    let first:=nativeStep hash action stored
    let remaining:=execute hash rest first.2
    (first.1::remaining.1,remaining.2)

def logicalRun {width : Nat} (capacity : Nat) :
    List Action → List (Entry width) → List Reply × List (Entry width)
  | [],records => ([],records)
  | action::rest,records =>
    let first:=logicalStep capacity action records
    let remaining:=logicalRun capacity rest first.2
    (first.1::remaining.1,remaining.2)

theorem history (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (actions : List Action) (records : List (Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : Represents hash capacity records stored) :
    (execute hash actions stored).1=(logicalRun capacity actions records).1 ∧
    Represents hash capacity (logicalRun capacity actions records).2 (execute hash actions stored).2 ∧
    WordHashBoundedAPI.lookupNat (execute hash actions stored).2 hash=view (logicalRun capacity actions records).2 := by
  induction actions generalizing records stored with
  | nil => exact ⟨rfl,hr,query_represents width capacity buckets hash records stored hr⟩
  | cons action rest ih =>
    have first:=step_correct width capacity buckets hash records stored hr action
    have tail:=ih (logicalStep capacity action records).2 (nativeStep hash action stored).2 first.2
    refine ⟨?_,tail.2⟩
    change (nativeStep hash action stored).1::(execute hash rest (nativeStep hash action stored).2).1=
      (logicalStep capacity action records).1::(logicalRun capacity rest (logicalStep capacity action records).2).1
    rw [first.1,tail.1]

theorem constructed_history (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (actions : List Action) (records : List (Entry width)) (hw : 18<2^width)
    (hp : 5*(capacity+1)+1<2^width) (hl : records.length≤capacity)
    (hn : (WordHashArrayKeys.keys records).Nodup) :
    let initial:=WordHashReservedTable.table width capacity buckets hash records
    (execute hash actions initial).1=(logicalRun capacity actions records.reverse).1 ∧
    Represents hash capacity (logicalRun capacity actions records.reverse).2 (execute hash actions initial).2 ∧
    WordHashBoundedAPI.lookupNat (execute hash actions initial).2 hash=view (logicalRun capacity actions records.reverse).2 :=
  history width capacity buckets hash actions records.reverse _
    ⟨records.reverse,WordHashDenseBank.initial width capacity buckets hash records hw hp hl hn,List.Perm.refl _⟩

theorem constructed_prefixes (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (actions : List Action) (records : List (Entry width)) (hw : 18<2^width)
    (hp : 5*(capacity+1)+1<2^width) (hl : records.length≤capacity)
    (hn : (WordHashArrayKeys.keys records).Nodup) :
    ∀ length,let initial:=WordHashReservedTable.table width capacity buckets hash records
      (execute hash (actions.take length) initial).1=(logicalRun capacity (actions.take length) records.reverse).1 ∧
      Represents hash capacity (logicalRun capacity (actions.take length) records.reverse).2 (execute hash (actions.take length) initial).2 ∧
      WordHashBoundedAPI.lookupNat (execute hash (actions.take length) initial).2 hash=view (logicalRun capacity (actions.take length) records.reverse).2 := by
  intro length
  exact constructed_history width capacity buckets hash (actions.take length) records hw hp hl hn

-- Same scalar-cell IR contract, now admitting None erasure instead of False.
-- Structured heap/done writes still belong to the separate R08 obligation.
def cellSet {width buckets : Nat} (hash : Word width → Fin buckets) (stored : WordHashGlobalTable.Table width)
    (key : Nat) : Option Nat → WordHashGlobalTable.Table width
  | none => (WordHashEraseAPI.eraseNat stored hash key).2
  | some value => WordHashCertificateCell.cellSet hash stored key (some value)

def WriteReady {width buckets : Nat} (hash : Word width → Fin buckets) (stored : WordHashGlobalTable.Table width)
    (key : Nat) : Option Nat → Prop
  | none => key<2^width
  | some value => WordHashCertificateCell.WriteReady hash stored key (some value)

theorem cell_write (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (stored : WordHashGlobalTable.Table width) (key : Nat) (value : Option Nat)
    (hg : WordHashCertificateCell.Good hash capacity stored) (hs : WriteReady hash stored key value) :
    WordHashCertificateCell.contents hash (cellSet hash stored key value)=
      {WordHashCertificateCell.contents hash stored with cell:=CertificateCellMap.put (WordHashCertificateCell.contents hash stored).cell key value} ∧
    WordHashCertificateCell.Good hash capacity (cellSet hash stored key value) := by
  cases value with
  | some value => exact WordHashCertificateCell.write width capacity buckets hash stored key (some value) hg hs
  | none =>
    obtain ⟨records,hr⟩:=hg
    obtain ⟨changed,hchanged,_,hmap⟩:=WordHashEraseAPI.admitted width capacity buckets hash records stored hr key hs
    have hold : WordHashBoundedAPI.lookupNat stored hash=view records := by
      funext query;exact WordHashBoundedAPI.query width capacity buckets hash records stored hr query
    refine ⟨?_,changed,hchanged⟩
    change WordCertificateBackend.Contents.mk (fun _ => none)
      (WordHashBoundedAPI.lookupNat (WordHashEraseAPI.eraseNat stored hash key).2 hash) (fun _ => none)=
      WordCertificateBackend.Contents.mk (fun _ => none)
        (CertificateCellMap.put (WordHashBoundedAPI.lookupNat stored hash) key none) (fun _ => none)
    rw [hmap,hold]

def cellOps {width buckets : Nat} (hash : Word width → Fin buckets) :
    WordCertificateReachable.Ops Nat (WordHashGlobalTable.Table width) :=
  {WordHashCertificateCell.ops hash with cellSet:=cellSet hash}

def cellContract {width buckets : Nat} (hash : Word width → Fin buckets) (capacity : Nat) :
    WordCertificateReachable.Contract (cellOps hash) where
  Good:=WordHashCertificateCell.Good hash capacity
  heapReadReady:=fun _ _ => True
  heapWriteReady:=fun _ _ _ => False
  cellReadReady:=fun _ _ => True
  cellWriteReady:=WriteReady hash
  doneWriteReady:=fun _ _ _ => False
  heap_lookup:=by intro _ _ _ _;rfl
  cell_lookup:=by intro _ _ _ _;rfl
  heap_set:=by intro _ _ _ _ impossible;cases impossible
  cell_set:=by intro stored key value hg hs;exact cell_write _ _ _ hash stored key value hg hs
  done_set:=by intro _ _ _ _ impossible;cases impossible

theorem history_layout (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (actions : List Action) (records : List (Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : Represents hash capacity records stored) :
    (execute hash actions stored).2.count.val=(logicalRun capacity actions records).2.length ∧
    (execute hash actions stored).2.data.size/4=capacity ∧
    (logicalRun capacity actions records).2.length≤capacity := by
  obtain ⟨physical,hphysical,hperm⟩:=(history width capacity buckets hash actions records stored hr).2.1
  have hl:=WordHashBoundedAPI.layout width capacity buckets hash physical _ hphysical
  rw [hperm.length_eq] at hl
  exact hl

theorem erase_room (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : WordHashDenseBank.Rep hash capacity records stored) (key : Nat) (hk : key<2^width)
    (hm : view records key≠none) :
    (WordHashEraseAPI.eraseNat stored hash key).2.count.val+1=stored.count.val ∧
    (WordHashEraseAPI.eraseNat stored hash key).2.data.size=stored.data.size := by
  have hmem : key∈WordHashArrayKeys.keys records := by
    cases ha : view records key with
    | none => exact False.elim (hm ha)
    | some value =>
      have hp:=(WordHashLogicalRecords.lookup_member _ key value hr.2.2.1).mp ha
      exact List.mem_map.mpr ⟨(key,value),hp,rfl⟩
  have len:=WordHashDenseCompact.erase_length width records (word width key) hr.2.2.1
    (by rw [word_value width key hk];exact hmem)
  have step:=step_correct width capacity buckets hash records stored ⟨records,hr,List.Perm.refl _⟩ (.erase key)
  simp only [nativeStep,logicalStep,hk,ite_true] at step
  obtain ⟨physical,hphysical,hperm⟩:=step.2
  have old:=WordHashBoundedAPI.layout width capacity buckets hash records stored hr
  have changed:=WordHashBoundedAPI.layout width capacity buckets hash physical _ hphysical
  have hc : (WordHashEraseAPI.eraseNat stored hash key).2.count.val=
      (WordHashEraseState.eraseRecords (word width key) records).length := changed.1.trans hperm.length_eq
  refine ⟨by rw [hc,old.1];exact len,?_⟩
  rcases hr with ⟨_,_,_,before,hbefore,hb,_⟩
  rcases hphysical with ⟨_,_,_,after,hafter,ha,_⟩
  rw [hafter,hbefore]
  change (WordHashPackedArray.pack width after.data).size=(WordHashPackedArray.pack width before.data).size
  rw [WordHashPackedArray.size,WordHashPackedArray.size,ha.data_size,hb.data_size]

theorem erase_reinsert (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (stored : WordHashGlobalTable.Table width)
    (hr : WordHashDenseBank.Rep hash capacity records stored) (key value : Nat)
    (hk : key<2^width) (hv : value<2^width) (hm : view records key≠none) :
    ∃ changed updated,WordHashBoundedAPI.putNat (WordHashEraseAPI.eraseNat stored hash key).2 hash key value=.ok updated ∧
      WordHashDenseBank.Rep hash capacity changed updated ∧
      WordHashBoundedAPI.lookupNat updated hash=CertificateCellMap.put (view records) key (some value) := by
  obtain ⟨erased,herased,_,heffect⟩:=WordHashEraseAPI.admitted width capacity buckets hash records stored hr key hk
  have room:=erase_room width capacity buckets hash records stored hr key hk hm
  have old:=WordHashBoundedAPI.layout width capacity buckets hash records stored hr
  have changed:=WordHashBoundedAPI.layout width capacity buckets hash erased _ herased
  have less : erased.length<capacity := by have bound:=old.2.2;rw [old.1,changed.1] at room;omega
  obtain ⟨updated,hput,hrep,hmap⟩:=WordHashBoundedAPI.correct width capacity buckets hash erased _ herased key value ⟨hk,hv,Or.inr less⟩
  have hview : view erased=CertificateCellMap.put (view records) key none := by
    have actual : WordHashBoundedAPI.lookupNat (WordHashEraseAPI.eraseNat stored hash key).2 hash=view erased := by
      funext query;exact WordHashBoundedAPI.query width capacity buckets hash erased _ herased query
    exact actual.symm.trans heffect
  refine ⟨_,updated,hput,hrep,?_⟩
  rw [hmap,hview]
  funext query
  by_cases he : query=key <;> simp only [CertificateCellMap.put,he,ite_true,ite_false]

end DynamicLexBFS.WordHashEraseHistory
