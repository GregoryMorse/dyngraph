module
public import WordHashWordPreparation

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashSlotPayload
open WordHashLookupPacket WordHashGlobalBuild

def payload {width : Nat} (record : WordHashLookupPacketExec.Record width) : Entry width :=
  (record.key,record.value)

def observe {width : Nat} (state : State width) (row : Nat) : Option (Entry width) :=
  ((state.data[row]?).getD none).map payload

def Coupled {width : Nat} (left right : State width) : Prop :=
  left.count=right.count ∧ left.data.size=right.data.size ∧ ∀ row,observe left row=observe right row

theorem typed_payload_image (width fuel : Nat)
    (data : Array (Option (WordHashLookupPacketExec.Record width))) (address key : Word width)
    (row : Nat) (current : WordHashLookupPacketExec.Record width)
    (hc : ((WordHashPackedErase.typed fuel data address key).2[row]?).getD none=some current) :
    ∃ old,(data[row]?).getD none=some old ∧ payload current=payload old := by
  induction fuel generalizing data address with
  | zero => exact ⟨current,hc,rfl⟩
  | succ fuel ih =>
    by_cases hz : address.val=0
    · simp only [WordHashPackedErase.typed,hz,ite_true] at hc
      exact ⟨current,hc,rfl⟩
    · cases hs : WordHashLookupArray.read data address with
      | none =>
        simp only [WordHashPackedErase.typed,hz,ite_false,hs] at hc
        exact ⟨current,hc,rfl⟩
      | some node =>
        have hb:=WordHashPackedErase.read_some width data address node hs
        have ho : (data[address.val-1]?).getD none=some node :=by
          simpa only [WordHashLookupArray.read,hz,ite_false] using hs
        by_cases he : node.key.val=key.val
        · simp only [WordHashPackedErase.typed,hz,ite_false,hs,he,ite_true] at hc
          by_cases hr : row=address.val-1
          · subst row
            rw [Array.getElem?_setIfInBounds_self_of_lt hb.2,Option.getD_some] at hc
            cases hc
          · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hr)] at hc
            exact ⟨current,hc,rfl⟩
        · by_cases ht : (WordHashPackedErase.typed fuel data node.next key).1.val=node.next.val
          · simp only [WordHashPackedErase.typed,hz,ite_false,hs,he,ht,ite_true] at hc
            exact ih data node.next hc
          · simp only [WordHashPackedErase.typed,hz,ite_false,hs,he,ht,ite_false] at hc
            by_cases hr : row=address.val-1
            · subst row
              have hi : address.val-1<(WordHashPackedErase.typed fuel data node.next key).2.size :=by
                rw [WordHashPackedErase.typed_size];exact hb.2
              rw [Array.getElem?_setIfInBounds_self_of_lt hi,Option.getD_some] at hc
              have hv:=Option.some.inj hc
              subst current
              exact ⟨node,ho,rfl⟩
            · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hr)] at hc
              exact ih data node.next hc

def remove {width : Nat} (key : Word width) : Option (Entry width) → Option (Entry width)
  | none => none
  | some entry => if entry.1.val=key.val then none else some entry

theorem unlink_observe {width buckets : Nat} (capacity : Nat) (hash : Word width → Fin buckets)
    (records : List (Entry width)) (state : State width) (key : Word width)
    (hm : WordHashEraseState.Shape hash capacity records state)
    (hn : (WordHashArrayKeys.keys records).Nodup)
    (hk : WordHashArrayKeys.Model state (WordHashArrayKeys.keys records)) (row : Nat) :
    observe (WordHashEraseState.unlink hash state key) row=remove key (observe state row) := by
  cases hs : (state.data[row]?).getD none with
  | none =>
    have hu:=WordHashDenseCompact.unlink_vacant width buckets hash state key row hs
    simp only [observe,hs,hu,Option.map_none,remove]
  | some old =>
    by_cases he : old.key.val=key.val
    · have hu:=WordHashDenseCompact.unlink_cleared width capacity buckets hash records state key hm hk row old hs he
      simp only [observe,hs,hu,Option.map_none,Option.map_some,remove,payload,he,ite_true]
    · obtain ⟨current,hcurrent,_⟩:=WordHashDenseCompact.unlink_survives width capacity buckets hash records state key hm hn hk row old hs he
      obtain ⟨previous,hprevious,hpayload⟩:=typed_payload_image width (state.count+1) state.data (head state (hash key)) key row current hcurrent
      have hp : previous=old :=Option.some.inj (hprevious.symm.trans hs)
      subst previous
      simp only [observe,hs,hcurrent,Option.map_some,remove,payload,he,ite_false] at ⊢
      exact congrArg some hpayload

theorem unlink_coupled {width leftBuckets rightBuckets : Nat} (capacity : Nat)
    (leftHash : Word width → Fin leftBuckets) (rightHash : Word width → Fin rightBuckets)
    (leftRecords rightRecords : List (Entry width)) (left right : State width) (key : Word width)
    (hc : Coupled left right)
    (hl : WordHashEraseState.Shape leftHash capacity leftRecords left)
    (hr : WordHashEraseState.Shape rightHash capacity rightRecords right)
    (hln : (WordHashArrayKeys.keys leftRecords).Nodup) (hrn : (WordHashArrayKeys.keys rightRecords).Nodup)
    (hlk : WordHashArrayKeys.Model left (WordHashArrayKeys.keys leftRecords))
    (hrk : WordHashArrayKeys.Model right (WordHashArrayKeys.keys rightRecords)) :
    Coupled (WordHashEraseState.unlink leftHash left key) (WordHashEraseState.unlink rightHash right key) := by
  refine ⟨hc.1,?_,?_⟩
  · change (WordHashPackedErase.typed _ left.data _ _).2.size=(WordHashPackedErase.typed _ right.data _ _).2.size
    rw [WordHashPackedErase.typed_size,WordHashPackedErase.typed_size]
    exact hc.2.1
  · intro row
    rw [unlink_observe capacity leftHash leftRecords left key hl hln hlk row,
      unlink_observe capacity rightHash rightRecords right key hr hrn hrk row,hc.2.2 row]

theorem seed_coupled (width capacity leftBuckets rightBuckets : Nat) :
    Coupled (seed width capacity leftBuckets) (seed width capacity rightBuckets) := by
  refine ⟨rfl,rfl,?_⟩
  intro row
  rfl

end DynamicLexBFS.WordHashSlotPayload
