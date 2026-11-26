module
public import WordHashPackedWrite

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashFlatBuild
open WordHashLookupPacket WordHashGlobalTable

def seed (width capacity buckets : Nat) : Table width :=
  ⟨Array.replicate buckets (word width 0),Array.replicate (4*capacity) (word width 0),word width 0⟩

def add {width buckets : Nat} (hash : Word width → Fin buckets) (stored : Table width)
    (entry : WordHashGlobalBuild.Entry width) : Table width :=
  let index := hash entry.1
  let next := WordHashGlobalLookup.head stored hash entry.1
  let record : WordHashLookupPacketExec.Record width := ⟨entry.1,entry.2,next⟩
  let count := word width (stored.count.val+1)
  ⟨stored.heads.setIfInBounds index.val count,
    WordHashPackedWrite.write width stored.data stored.count (some record),count⟩

def build {width buckets : Nat} (hash : Word width → Fin buckets) :
    List (WordHashGlobalBuild.Entry width) → Table width → Table width
  | [],stored => stored
  | entry::rest,stored => build hash rest (add hash stored entry)

def create (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) : Table width :=
  build hash records (seed width capacity buckets)

theorem blank (width capacity : Nat) :
    WordHashPackedArray.pack width (Array.replicate capacity (none : Option (WordHashLookupPacketExec.Record width)))=
      Array.replicate (4*capacity) (word width 0) := by
  apply Array.ext
  · simp only [WordHashPackedArray.size,Array.size_replicate]
  · intro position hp hq
    have he : position=4*(position/4)+position%4 := by omega
    have ho : position%4<4 := by omega
    have hr : position/4<capacity := by simp only [Array.size_replicate] at hq;omega
    have hc := WordHashPackedArray.pack_cell width
      (Array.replicate capacity (none : Option (WordHashLookupPacketExec.Record width))) (position/4) (position%4) ho
    rw [←he] at hc
    simp only [Array.getElem?_replicate,hr,ite_true,Option.getD_some,WordHashPackedArray.field] at hc
    simpa only [Array.getElem?_eq_getElem hp,Option.getD_some,Array.getElem_replicate] using hc

theorem seed_equivalent (width capacity buckets : Nat) :
    seed width capacity buckets=finish width (WordHashGlobalBuild.seed width capacity buckets) := by
  dsimp only [seed,finish,WordHashGlobalBuild.seed]
  rw [blank]

theorem add_equivalent (width buckets : Nat) (hash : Word width → Fin buckets)
    (state : WordHashGlobalBuild.State width) (entry : WordHashGlobalBuild.Entry width)
    (hi : state.count<state.data.size) (hw : 4*state.data.size<2^width) :
    add hash (finish width state) entry=finish width (WordHashGlobalBuild.add hash state entry) := by
  have hn : state.count<2^width := by omega
  have hv : (word width state.count).val=state.count := word_value width _ hn
  dsimp only [add,finish]
  rw [hv]
  have hr := WordHashPackedWrite.word_refinement width state.data (word width state.count)
    (some (WordHashLookupPacketExec.Record.mk entry.1 entry.2 (WordHashGlobalBuild.head state (hash entry.1))))
    (by rw [hv];exact hi) hw
  rw [hv] at hr
  change Table.mk (state.heads.setIfInBounds (hash entry.1).val (word width (state.count+1)))
    (WordHashPackedWrite.write width (WordHashPackedArray.pack width state.data) (word width state.count)
      (some (WordHashLookupPacketExec.Record.mk entry.1 entry.2 (WordHashGlobalBuild.head state (hash entry.1)))))
    (word width (state.count+1)) = _
  rw [hr]
  rfl

theorem build_equivalent (width buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : WordHashGlobalBuild.State width)
    (hc : state.count+records.length≤state.data.size) (hw : 4*state.data.size<2^width) :
    build hash records (finish width state)=finish width (WordHashGlobalTable.build hash records state) := by
  induction records generalizing state with
  | nil => rfl
  | cons entry rest ih =>
    have hi : state.count<state.data.size := by simp only [List.length_cons] at hc;omega
    have hn : (WordHashGlobalBuild.add hash state entry).count+rest.length≤
        (WordHashGlobalBuild.add hash state entry).data.size := by
      change state.count+1+rest.length≤(state.data.setIfInBounds state.count _).size
      rw [Array.size_setIfInBounds]
      simp only [List.length_cons] at hc;omega
    have hf : 4*(WordHashGlobalBuild.add hash state entry).data.size<2^width := by
      simpa only [WordHashGlobalBuild.add,Array.size_setIfInBounds] using hw
    rw [build,WordHashGlobalTable.build,add_equivalent width buckets hash state entry hi hw]
    exact ih (WordHashGlobalBuild.add hash state entry) hn hf

theorem create_equivalent (width buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (hw : 4*records.length<2^width) :
    create width records.length buckets hash records=table width buckets hash records := by
  dsimp only [create,table,WordHashGlobalTable.create]
  rw [seed_equivalent]
  exact build_equivalent width buckets hash records (WordHashGlobalBuild.seed width records.length buckets)
    (by simp only [WordHashGlobalBuild.seed,Array.size_replicate];omega)
    (by simpa only [WordHashGlobalBuild.seed,Array.size_replicate] using hw)

theorem result (width buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (query : Word width)
    (hw : 18<2^width) (hc : 5*(records.length+1)+1<2^width)
    (hn : ((WordHashLogicalRecords.logical records).map Prod.fst).Nodup) :
    (decode (WordHashGlobalLookup.lookup (create width records.length buckets hash records) hash query)).answer=
      WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query.val ∧
    (decode (WordHashGlobalLookup.lookup (create width records.length buckets hash records) hash query)).pc=.done := by
  rw [create_equivalent width buckets hash records (by omega)]
  exact WordHashGlobalLookup.result width buckets hash records query hw hc hn

theorem build_append (width buckets : Nat) (hash : Word width → Fin buckets)
    (first second : List (WordHashGlobalBuild.Entry width)) (stored : Table width) :
    build hash (first++second) stored=build hash second (build hash first stored) := by
  induction first generalizing stored with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.cons_append,build]
    exact ih (add hash stored entry)

theorem fresh_insert_result (width buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (entry : WordHashGlobalBuild.Entry width)
    (query : Word width) (hw : 18<2^width) (hc : 5*(records.length+2)+1<2^width)
    (hn : ((WordHashLogicalRecords.logical records).map Prod.fst).Nodup)
    (ha : entry.1.val∉(WordHashLogicalRecords.logical records).map Prod.fst) :
    let inserted := add hash (create width (records.length+1) buckets hash records) entry
    (decode (WordHashGlobalLookup.lookup inserted hash query)).answer=
      WordHashBucketLookup.lookup (WordHashLogicalRecords.logical (records++[entry])) query.val ∧
    (decode (WordHashGlobalLookup.lookup inserted hash query)).pc=.done := by
  have ht : create width (records.length+1) buckets hash (records++[entry])=
      add hash (create width (records.length+1) buckets hash records) entry := by
    dsimp only [create]
    rw [build_append]
    rfl
  have hm : (WordHashLogicalRecords.logical (records++[entry])).map Prod.fst=
      (WordHashLogicalRecords.logical records).map Prod.fst++[entry.1.val] := by
    simp only [WordHashLogicalRecords.logical,List.map_append,List.map_cons,List.map_nil]
  have hn' : ((WordHashLogicalRecords.logical (records++[entry])).map Prod.fst).Nodup := by
    rw [hm]
    refine List.nodup_append.mpr ⟨hn,by simp,?_⟩
    intro key hk other ho he
    have ho' : other=entry.1.val := List.mem_singleton.mp ho
    rw [ho'] at he
    exact ha (he ▸ hk)
  dsimp only
  rw [←ht]
  simpa only [List.length_append,List.length_singleton] using
    result width buckets hash (records++[entry]) query hw
      (by simp only [List.length_append,List.length_singleton];omega) hn'

end DynamicLexBFS.WordHashFlatBuild
