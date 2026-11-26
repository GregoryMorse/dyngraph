module
public import WordHashTypedValue

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashValueInvariant
open WordHashLookupPacket

theorem back_key (width : Nat) (state : WordHashGlobalBuild.State width) (index : Nat)
    (stored : WordHashLookupPacketExec.Record width) (value : Word width)
    (hi : index<state.data.size) (hs : (state.data[index]?).getD none=some stored)
    (row : Nat) (current : WordHashLookupPacketExec.Record width)
    (hc : ((state.data.setIfInBounds index (some {stored with value:=value}))[row]?).getD none=some current) :
    ∃ old,(state.data[row]?).getD none=some old ∧ current.key.val=old.key.val := by
  by_cases he : row=index
  · subst row
    rw [Array.getElem?_setIfInBounds_self_of_lt hi,Option.getD_some] at hc
    have hv := Option.some.inj hc;subst current
    exact ⟨stored,hs,rfl⟩
  · rw [Array.getElem?_setIfInBounds_ne (Ne.symm he)] at hc
    exact ⟨current,hc,rfl⟩

theorem keys_model (width : Nat) (state : WordHashGlobalBuild.State width) (names : List Nat)
    (index : Nat) (stored : WordHashLookupPacketExec.Record width) (value : Word width)
    (hm : WordHashArrayKeys.Model state names) (hi : index<state.data.size)
    (hs : (state.data[index]?).getD none=some stored) :
    WordHashArrayKeys.Model {state with data:=state.data.setIfInBounds index (some {stored with value:=value})} names := by
  constructor
  · intro row current hc
    obtain ⟨old,ho,hkey⟩ := back_key width state index stored value hi hs row current hc
    rw [hkey]
    exact hm.present row old ho
  · intro first second left right hl hr he
    obtain ⟨oldLeft,hleft,hkl⟩ := back_key width state index stored value hi hs first left hl
    obtain ⟨oldRight,hright,hkr⟩ := back_key width state index stored value hi hs second right hr
    exact hm.unique first second oldLeft oldRight hleft hright (hkl.symm.trans (he.trans hkr))

theorem slot_lt_count (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : WordHashGlobalBuild.State width)
    (hm : WordHashGlobalBuild.Model hash capacity records state) (index : Nat)
    (stored : WordHashLookupPacketExec.Record width) (hs : (state.data[index]?).getD none=some stored) :
    index<state.count := by
  by_cases hn : index<state.count
  · exact hn
  · have he := hm.unused index (by omega)
    rw [hs] at he
    cases he

theorem model (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : WordHashGlobalBuild.State width)
    (index : Nat) (stored : WordHashLookupPacketExec.Record width) (key value : Word width)
    (hm : WordHashGlobalBuild.Model hash capacity records state)
    (hk : WordHashArrayKeys.Model state (WordHashArrayKeys.keys records))
    (hs : (state.data[index]?).getD none=some stored) (he : stored.key=key) :
    let changed := {state with data:=state.data.setIfInBounds index (some {stored with value:=value})}
    WordHashGlobalBuild.Model hash capacity (records.map (WordHashTypedValue.replace key value)) changed ∧
      WordHashArrayKeys.Model changed (WordHashArrayKeys.keys (records.map (WordHashTypedValue.replace key value))) := by
  have hcount := slot_lt_count width capacity buckets hash records state hm index stored hs
  have hle := hm.count_le
  have hi : index<state.data.size := by rw [hm.data_size];omega
  have htarget : WordHashSharedHeap.heap state.data (index+1)=some (WordHashSharedHeap.node stored) := by
    have hz : index+1≠0 := by omega
    simp only [WordHashSharedHeap.heap,hz,ite_false,Nat.add_sub_cancel,hs,Option.map_some]
  have hu : WordHashChainValue.Unique (WordHashSharedHeap.heap state.data) := by
    intro first second left right hleft hright heq
    exact WordHashArrayKeys.heap_unique width state _ hk first second left right hleft hright heq
  have hheap := WordHashValueStore.heap_change width state.data index stored value hi
  have hkey : (WordHashSharedHeap.node stored).key=key.val := congrArg Fin.val he
  dsimp only
  constructor
  · refine ⟨hm.heads_size,?_,?_,hm.count_le,hm.heads_bound,?_,?_⟩
    · simpa only [Array.size_setIfInBounds] using hm.data_size
    · simpa only [List.length_map] using hm.count_eq
    · intro row hrow
      change state.count≤row at hrow
      have hn : index≠row := by omega
      change ((state.data.setIfInBounds index (some {stored with value:=value}))[row]?).getD none=none
      rw [Array.getElem?_setIfInBounds_ne hn]
      exact hm.unused row hrow
    · intro bucket
      change WordHashLinkedLookup.Chain
        (WordHashSharedHeap.heap (state.data.setIfInBounds index (some {stored with value:=value})))
        (WordHashGlobalBuild.head state bucket).val
        (WordHashGlobalBuild.bucket hash (records.map (WordHashTypedValue.replace key value)) bucket)
      rw [WordHashTypedValue.bucket,hheap]
      have hc := WordHashChainValue.chain (WordHashSharedHeap.heap state.data) (index+1)
        (WordHashSharedHeap.node stored) value.val hu htarget (WordHashGlobalBuild.head state bucket).val
        (WordHashGlobalBuild.bucket hash records bucket) (hm.chains bucket)
      rw [hkey] at hc
      exact hc
  · rw [WordHashTypedValue.keys]
    exact keys_model width state _ index stored value hk hi hs

end DynamicLexBFS.WordHashValueInvariant
