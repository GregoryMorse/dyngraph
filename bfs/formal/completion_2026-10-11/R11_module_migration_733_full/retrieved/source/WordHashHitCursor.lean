module
public import WordHashReservedMetrics

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashHitCursor
open WordHashLookupMachine WordHashLinkedLookup WordHashLookupPacket

theorem machine_hit (heap : Heap) (address query fuel value : Nat)
    (hit : (run (5*fuel+1) heap (initial fuel address query)).answer=some value) :
    ∃ node,heap (run (5*fuel+1) heap (initial fuel address query)).cursor=some node ∧
      node.key=query ∧ node.value=value := by
  induction fuel generalizing address with
  | zero => simp [run,initial,WordHashLookupMachine.step] at hit
  | succ fuel ih =>
    have hb : 5*(fuel+1)+1=5+(5*fuel+1) := by omega
    rw [hb,run_add] at hit ⊢
    by_cases ha : address=0
    · subst address
      simp [run,initial,WordHashLookupMachine.step] at hit
    · cases hh : heap address with
      | none => simp [run,initial,WordHashLookupMachine.step,ha,hh] at hit
      | some node =>
        by_cases he : node.key=query
        · have hs : run 5 heap (initial (fuel+1) address query)=
              Registers.mk .done (fuel+1) address query (some node) (some node.value) := by
            simp [run,initial,WordHashLookupMachine.step,ha,hh,he]
          have hd := run_done (5*fuel+1) heap
            (Registers.mk .done (fuel+1) address query (some node) (some node.value)) rfl
          rw [hs,hd] at hit ⊢
          exact ⟨node,hh,he,Option.some.inj hit⟩
        · have hs : run 5 heap (initial (fuel+1) address query)=initial fuel node.next query := by
            simp [run,initial,WordHashLookupMachine.step,ha,hh,he]
          rw [hs] at hit ⊢
          exact ih node.next hit

theorem packet_hit (width : Nat) (heap : WordHashLookupPacketExec.Heap width)
    (fuel address query : Word width) (value : Nat) (hw : 7<2^width) :
    let packet := WordHashLookupPacketExec.run (5*fuel.val+1) heap
      (encode width (initial fuel.val address.val query.val))
    (decode packet).answer=some value →
      ∃ node,WordHashLookupPacketExec.heapView heap (decode packet).cursor=some node ∧
        node.key=query.val ∧ node.value=value := by
  have hs : Fits width (initial fuel.val address.val query.val) :=
    ⟨fuel.isLt,address.isLt,query.isLt,(by intro node he;cases he),(by intro returned he;cases he)⟩
  dsimp only
  rw [WordHashLookupPacketExec.refinement width _ heap _ hw,decode_encode width _ hw hs]
  exact machine_hit (WordHashLookupPacketExec.heapView heap) address.val query.val fuel.val value

theorem stored_hit (width buckets : Nat) (stored : WordHashGlobalTable.Table width)
    (hash : Word width → Fin buckets) (query : Word width) (value : Nat)
    (hw : 18<2^width) (hc : 5*(stored.count.val+1)+1<2^width) (hp : stored.data.size/4<2^width) :
    let packet := WordHashReservedLookup.lookup stored hash query
    (decode packet).answer=some value →
      ∃ record,WordHashPackedArray.read width stored.data packet.cursor=some record ∧
        record.key=query ∧ record.value.val=value := by
  have hb : (WordHashGlobalLookup.budget stored).val=5*(WordHashGlobalLookup.fuel stored).val+1 := by
    dsimp only [WordHashGlobalLookup.budget,WordHashGlobalLookup.fuel]
    rw [word_value width _ hc,word_value width _ (by omega : stored.count.val+1<2^width)]
  dsimp only
  rw [WordHashReservedLookup.packet_equivalent width buckets stored hash query hw hp,hb]
  intro hit
  let heap := WordHashPackedArray.read width stored.data
  let packet := WordHashLookupPacketExec.run (5*(WordHashGlobalLookup.fuel stored).val+1) heap
    (encode width (initial (WordHashGlobalLookup.fuel stored).val
      (WordHashGlobalLookup.head stored hash query).val query.val))
  have hm := packet_hit width heap (WordHashGlobalLookup.fuel stored)
    (WordHashGlobalLookup.head stored hash query) query value (by omega) hit
  obtain ⟨node,hn,hk,hv⟩ := hm
  change (heap (word width packet.cursor.val)).map
    (fun record => Node.mk record.key.val record.value.val record.next.val)=some node at hn
  rw [WordHashLookupPacketExec.cursor_word] at hn
  cases hr : heap packet.cursor with
  | none => simp only [hr,Option.map_none] at hn;cases hn
  | some record =>
    simp only [hr,Option.map_some] at hn
    have he := Option.some.inj hn
    rw [←he] at hk hv
    exact ⟨record,hr,Fin.ext hk,hv⟩

theorem cursor_valid (width : Nat) (data : Array (Word width)) (cursor : Word width)
    (record : WordHashLookupPacketExec.Record width)
    (hr : WordHashPackedArray.read width data cursor=some record) :
    0<cursor.val ∧ cursor.val≤data.size/4 := by
  by_cases hb : cursor.val=0 ∨ data.size/4<cursor.val
  · simp only [WordHashPackedArray.read,hb,ite_true] at hr;cases hr
  · omega

end DynamicLexBFS.WordHashHitCursor
