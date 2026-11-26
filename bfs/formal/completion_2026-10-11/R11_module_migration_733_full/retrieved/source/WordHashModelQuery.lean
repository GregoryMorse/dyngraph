module
public import WordHashValueInvariant

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashModelQuery
open WordHashLookupPacket

theorem result (width capacity buckets : Nat) (hash : Word width → Fin buckets)
    (records : List (WordHashGlobalBuild.Entry width)) (state : WordHashGlobalBuild.State width)
    (hm : WordHashGlobalBuild.Model hash capacity records state) (query : Word width)
    (hw : 18<2^width) (hp : 5*(capacity+1)+1<2^width) :
    (decode (WordHashReservedLookup.lookup (WordHashGlobalTable.finish width state) hash query)).answer=
      WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query.val ∧
    (decode (WordHashReservedLookup.lookup (WordHashGlobalTable.finish width state) hash query)).pc=.done := by
  have hn := hm.count_le
  have hl : records.length≤capacity := by rw [←hm.count_eq];exact hn
  have hcount : (WordHashGlobalTable.finish width state).count.val=records.length := by
    change (word width state.count).val=records.length
    rw [word_value width _ (by omega),hm.count_eq]
  have hsize : (WordHashGlobalTable.finish width state).data.size=4*capacity := by
    change (WordHashPackedArray.pack width state.data).size=4*capacity
    rw [WordHashPackedArray.size,hm.data_size]
  have hcapacity : (WordHashGlobalTable.finish width state).data.size/4<2^width := by
    rw [hsize,Nat.mul_div_cancel_left _ (by decide : 0<4)];omega
  have hbudget : 5*((WordHashGlobalTable.finish width state).count.val+1)+1<2^width := by
    rw [hcount];omega
  have hfuel : (WordHashGlobalLookup.fuel (WordHashGlobalTable.finish width state)).val=records.length+1 := by
    dsimp only [WordHashGlobalLookup.fuel]
    rw [hcount,word_value width _ (by omega : records.length+1<2^width)]
  have hf : (WordHashGlobalBuild.bucket hash records (hash query)).length≤
      (WordHashGlobalLookup.fuel (WordHashGlobalTable.finish width state)).val := by
    have h := WordHashGlobalBuild.bucket_length width buckets hash records (hash query)
    rw [hfuel];omega
  have hdata : 4*state.data.size<2^width := by rw [hm.data_size];omega
  have hc : WordHashLinkedLookup.Chain
      (WordHashLookupPacketExec.heapView (WordHashPackedArray.read width (WordHashGlobalTable.finish width state).data))
      (WordHashGlobalLookup.head (WordHashGlobalTable.finish width state) hash query).val
      (WordHashGlobalBuild.bucket hash records (hash query)) := by
    exact WordHashLookupArray.chain_transport width _ _ _ _ (WordHashSharedHeap.heap_fits width state.data)
      (WordHashGlobalBuild.head state (hash query)).isLt
      (fun address ha => WordHashSharedHeap.packed_view width state.data address ha (by omega) hdata)
      (hm.chains (hash query))
  have hr := WordHashValueResult.query_result width buckets (WordHashGlobalTable.finish width state) hash query _
    hw hbudget hcapacity hc hf
  rw [WordHashLogicalRecords.bucket_query,WordHashBucketLookup.lookup_bucket] at hr
  exact hr

end DynamicLexBFS.WordHashModelQuery
