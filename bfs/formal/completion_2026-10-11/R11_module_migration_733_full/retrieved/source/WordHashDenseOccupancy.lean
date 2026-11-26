module
public import WordHashPackedErase
public import WordHashDenseBank

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashDenseOccupancy
open WordHashLookupPacket WordHashLinkedLookup

theorem chain_member (heap : Heap) (address : Nat) (records : List WordHashBucketLookup.Entry)
    (hc : Chain heap address records) (key : Nat) (hk : key ∈ records.map Prod.fst) :
    ∃ cursor node,heap cursor=some node ∧ node.key=key := by
  induction hc with
  | nil => cases hk
  | cons address node rest hn hs ht ih =>
    rcases List.mem_cons.mp hk with hk | hk
    · exact ⟨address,node,hs,hk.symm⟩
    · exact ih hk

theorem entry_stored (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : WordHashGlobalBuild.State width)
    (hm : WordHashGlobalBuild.Model hash capacity records state)
    (entry : WordHashGlobalBuild.Entry width) (he : entry ∈ records) :
    ∃ cursor node,WordHashSharedHeap.heap state.data cursor=some node ∧ node.key=entry.1.val := by
  have hb : (entry.1.val,entry.2.val) ∈ WordHashGlobalBuild.bucket hash records (hash entry.1) := by
    apply List.mem_map.mpr
    exact ⟨entry,List.mem_filter.mpr ⟨he,by simp⟩,rfl⟩
  exact chain_member _ _ _ (hm.chains (hash entry.1)) entry.1.val
    (List.mem_map.mpr ⟨_,hb,rfl⟩)

theorem key_stored (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : WordHashGlobalBuild.State width)
    (hm : WordHashGlobalBuild.Model hash capacity records state)
    (key : Nat) (hk : key ∈ WordHashArrayKeys.keys records) :
    ∃ index record,(state.data[index]?).getD none=some record ∧ record.key.val=key ∧ index<state.count := by
  have hk' : key ∈ records.map (fun entry => entry.1.val) := by
    simpa only [WordHashArrayKeys.keys,WordHashLogicalRecords.logical,List.map_map,Function.comp_def] using hk
  obtain ⟨entry,he,hkey⟩:=List.mem_map.mp hk'
  obtain ⟨cursor,node,hs,hn⟩:=entry_stored width capacity buckets hash records state hm entry he
  have hz : cursor≠0 := by
    intro hz;subst cursor
    simp only [WordHashSharedHeap.heap,ite_true] at hs;cases hs
  simp only [WordHashSharedHeap.heap,hz,ite_false] at hs
  cases hr : (state.data[cursor-1]?).getD none with
  | none => simp only [hr,Option.map_none] at hs;cases hs
  | some record =>
    simp only [hr,Option.map_some] at hs
    have hv:=Option.some.inj hs
    have hbound : cursor-1<state.count := by
      by_cases hi : cursor-1<state.count
      · exact hi
      · have hb : state.count≤cursor-1 := by omega
        have hu:=hm.unused (cursor-1) hb
        rw [hr] at hu;cases hu
    refine ⟨cursor-1,record,hr,?_,hbound⟩
    have heq : record.key.val=node.key := congrArg Node.key hv
    exact heq.trans (hn.trans hkey)

theorem mapped_nodup (names : List Nat) (slot : Nat → Nat) (hn : names.Nodup)
    (hi : ∀ left ∈ names,∀ right ∈ names,slot left=slot right → left=right) :
    (names.map slot).Nodup := by
  induction names with
  | nil => exact List.nodup_nil
  | cons name rest ih =>
    have hp:=List.nodup_cons.mp hn
    refine List.nodup_cons.mpr ⟨?_,ih hp.2 ?_⟩
    · intro hm
      obtain ⟨other,ho,he⟩:=List.mem_map.mp hm
      have heq:=hi other (List.mem_cons_of_mem _ ho) name List.mem_cons_self he
      exact hp.1 (heq ▸ ho)
    · intro left hl right hr he
      exact hi left (List.mem_cons_of_mem _ hl) right (List.mem_cons_of_mem _ hr) he

theorem finite_full (names : List Nat) (slot : Nat → Nat) (hn : names.Nodup)
    (hb : ∀ key ∈ names,slot key<names.length)
    (hi : ∀ left ∈ names,∀ right ∈ names,slot left=slot right → left=right)
    (index : Nat) (hx : index<names.length) :
    ∃ key ∈ names,slot key=index := by
  have hu:=mapped_nodup names slot hn hi
  by_cases hm : index ∈ names.map slot
  · exact List.mem_map.mp hm
  · have hs : names.map slot ⊆ (List.range names.length).erase index := by
      intro value hv
      obtain ⟨key,hk,he⟩:=List.mem_map.mp hv
      have hn : value≠index := by
        intro heq;apply hm;exact List.mem_map.mpr ⟨key,hk,he.trans heq⟩
      exact (List.mem_erase_of_ne hn).mpr (List.mem_range.mpr (he ▸ hb key hk))
    have hl:=hu.length_le_of_subset hs
    have hmrange : index ∈ List.range names.length := List.mem_range.mpr hx
    rw [List.length_map,List.length_erase,ite_eq_left hmrange,List.length_range] at hl
    omega

theorem occupied (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : WordHashGlobalBuild.State width)
    (hm : WordHashGlobalBuild.Model hash capacity records state)
    (hn : (WordHashArrayKeys.keys records).Nodup) (index : Nat) (hi : index<state.count) :
    ∃ record,(state.data[index]?).getD none=some record := by
  classical
  let names:=WordHashArrayKeys.keys records
  have hl : names.length=state.count := by
    simp only [names,WordHashArrayKeys.keys,WordHashLogicalRecords.logical,List.length_map]
    exact hm.count_eq.symm
  have witnesses : ∀ key ∈ names,∃ index record,
      (state.data[index]?).getD none=some record ∧ record.key.val=key ∧ index<state.count :=
    fun key hk => key_stored width capacity buckets hash records state hm key hk
  let slot : Nat → Nat := fun key => if hk : key ∈ names then Classical.choose (witnesses key hk) else 0
  have chosen : ∀ key ∈ names,∃ record,
      (state.data[slot key]?).getD none=some record ∧ record.key.val=key ∧ slot key<state.count := by
    intro key hk
    simpa only [slot,dite_eq_left hk] using Classical.choose_spec (witnesses key hk)
  have hb : ∀ key ∈ names,slot key<names.length := by
    intro key hk;rw [hl];exact (chosen key hk).choose_spec.2.2
  have hinj : ∀ left ∈ names,∀ right ∈ names,slot left=slot right → left=right := by
    intro left hleft right hright he
    obtain ⟨lr,hlr,hkl,_⟩:=chosen left hleft
    obtain ⟨rr,hrr,hkr,_⟩:=chosen right hright
    rw [he] at hlr
    have hv:=Option.some.inj (hlr.symm.trans hrr)
    exact hkl.symm.trans ((congrArg (fun record => record.key.val) hv).trans hkr)
  obtain ⟨key,hkey,hslot⟩:=finite_full names slot hn hb hinj index (by rw [hl];exact hi)
  obtain ⟨record,hrecord,_,_⟩:=chosen key hkey
  exact ⟨record,hslot ▸ hrecord⟩

theorem last (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : WordHashGlobalBuild.State width)
    (hm : WordHashGlobalBuild.Model hash capacity records state)
    (hn : (WordHashArrayKeys.keys records).Nodup) (hp : 0<state.count) :
    ∃ record,(state.data[state.count-1]?).getD none=some record :=
  occupied width capacity buckets hash records state hm hn (state.count-1) (by omega)

end DynamicLexBFS.WordHashDenseOccupancy
