module
public import WordHashHeapErase

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashHeapFrame
open WordHashLookupPacket WordHashHeapFields
open WordHashHeapPut (State)

def Keeps {width : Nat} (start cap : Nat) (before after : Word width → Word width) : Prop :=
  ∀ address,address.val<start ∨ start+7*cap≤address.val → after address=before address

theorem keeps_refl {width : Nat} (start cap : Nat) (memory : Word width → Word width) : Keeps start cap memory memory := by
  intro address _;rfl

theorem keeps_trans {width : Nat} (start cap : Nat) (first second third : Word width → Word width)
    (hl : Keeps start cap first second) (hr : Keeps start cap second third) : Keeps start cap first third := by
  intro address ha
  rw [hr address ha,hl address ha]

theorem field_frame {width : Nat} (start cap : Nat) (memory : Word width → Word width)
    (field : Field) (index : Nat) (value : Word width) (hw : start+7*cap≤2^width) :
    Keeps start cap memory (store memory start cap field index value) := by
  by_cases hi : index<span cap field
  · rw [store,ite_eq_left hi]
    intro address ha
    have hf:=field_end cap field
    have hp : (word width (start+offset cap field+index)).val=start+offset cap field+index :=
      word_value width _ (by omega)
    have hne : address≠word width (start+offset cap field+index) := by
      intro he
      have hv:=congrArg Fin.val he
      rw [hp] at hv
      omega
    exact ite_eq_right hne
  · rw [store,ite_eq_right hi];exact keeps_refl start cap memory

theorem record_frame {width : Nat} (start cap : Nat) (memory : Word width → Word width)
    (index : Word width) (record : Option (WordHashLookupPacketExec.Record width)) (hw : start+7*cap≤2^width) :
    Keeps start cap memory (WordHashHeapBank.writeRecord memory start cap index record) := by
  let first:=(word width (4*index.val)).val
  let m0:=store memory start cap .data first (WordHashPackedArray.field width record 0)
  let m1:=store m0 start cap .data (word width (first+1)).val (WordHashPackedArray.field width record 1)
  let m2:=store m1 start cap .data (word width (first+2)).val (WordHashPackedArray.field width record 2)
  have h0:=field_frame start cap memory .data first (WordHashPackedArray.field width record 0) hw
  have h1:=field_frame start cap m0 .data (word width (first+1)).val (WordHashPackedArray.field width record 1) hw
  have h2:=field_frame start cap m1 .data (word width (first+2)).val (WordHashPackedArray.field width record 2) hw
  have h3:=field_frame start cap m2 .data (word width (first+3)).val (WordHashPackedArray.field width record 3) hw
  exact keeps_trans start cap _ _ _ (keeps_trans start cap _ _ _ (keeps_trans start cap _ _ _ h0 h1) h2) h3

theorem fresh_frame {width : Nat} (start cap : Nat) (memory : Word width → Word width)
    (count key value : Word width) (hw : start+7*cap≤2^width) :
    Keeps start cap memory (WordHashHeapHeads.fresh memory start cap count key value).1 := by
  have h0:=field_frame start cap memory .values key.val value hw
  have h1:=field_frame start cap (store memory start cap .values key.val value) .owners count.val key hw
  have h2:=field_frame start cap (store (store memory start cap .values key.val value) start cap .owners count.val key)
    .directory key.val count hw
  exact keeps_trans start cap _ _ _ (keeps_trans start cap _ _ _ h0 h1) h2

theorem head_frame {width : Nat} (start cap : Nat) (memory : Word width → Word width)
    (count key value : Word width) (hw : start+7*cap≤2^width) :
    Keeps start cap memory (WordHashHeapHeads.writeHead memory start cap count key value).1 := by
  by_cases hk : key.val<cap
  · by_cases hm : WordHashHeapHeads.Marked memory start cap count key
    · simp only [WordHashHeapHeads.writeHead,ite_eq_left hk,ite_eq_left hm]
      exact field_frame start cap memory .values key.val value hw
    · by_cases hc : count.val<cap
      · simp only [WordHashHeapHeads.writeHead,ite_eq_left hk,ite_eq_right hm,ite_eq_left hc]
        exact fresh_frame start cap memory count key value hw
      · simp only [WordHashHeapHeads.writeHead,ite_eq_left hk,ite_eq_right hm,ite_eq_right hc]
        exact keeps_refl start cap memory
  · simp only [WordHashHeapHeads.writeHead,ite_eq_right hk];exact keeps_refl start cap memory

theorem store_frame {width : Nat} (start cap : Nat) (state : State width) (index : Word width)
    (record : Option (WordHashLookupPacketExec.Record width)) (hw : start+7*cap≤2^width) :
    Keeps start cap state.memory (WordHashHeapUnlink.store start cap state index record).memory :=
  record_frame start cap state.memory index record hw

theorem set_head_frame {width : Nat} (start cap : Nat) (state : State width) (index value : Word width)
    (hw : start+7*cap≤2^width) : Keeps start cap state.memory (WordHashHeapUnlink.setHead start cap state index value).memory :=
  head_frame start cap state.memory state.headCount index value hw

theorem append_frame {width : Nat} (start cap : Nat) (state : State width) (node : WordHashLookupPacketExec.Record width)
    (hw : start+7*cap≤2^width) : Keeps start cap state.memory (WordHashHeapPut.append start cap state node).memory :=
  record_frame start cap state.memory state.liveCount (some node) hw

theorem add_frame {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key value : Word width) (hw : start+7*cap≤2^width) : Keeps start cap state.memory (WordHashHeapPut.add start cap state hash key value).memory := by
  let node : WordHashLookupPacketExec.Record width:=
    ⟨key,value,WordHashHeapHeads.readHead state.memory start cap state.headCount (word width (hash key).val)⟩
  have ha:=append_frame start cap state node hw
  have hh:=head_frame start cap (WordHashHeapPut.append start cap state node).memory
    (WordHashHeapPut.append start cap state node).headCount (word width (hash key).val) (word width (state.liveCount.val+1)) hw
  exact keeps_trans start cap _ _ _ ha hh

theorem overwrite_frame {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key value : Word width) (hw : start+7*cap≤2^width) : Keeps start cap state.memory (WordHashHeapPut.overwrite start cap state hash key value).memory := by
  unfold WordHashHeapPut.overwrite
  dsimp only
  split
  · exact keeps_refl start cap state.memory
  · split
    · exact keeps_refl start cap state.memory
    · exact record_frame start cap state.memory _ _ hw

theorem put_frame {width : Nat} (start cap : Nat) (state next : State width) (hash : Word width → Fin cap)
    (key value : Word width) (hw : start+7*cap≤2^width) (hp : WordHashHeapPut.put start cap state hash key value=some next) :
    Keeps start cap state.memory next.memory := by
  unfold WordHashHeapPut.put at hp
  split at hp
  · have he:=Option.some.inj hp;subst next
    exact overwrite_frame start cap state hash key value hw
  · split at hp
    · have he:=Option.some.inj hp;subst next
      exact add_frame start cap state hash key value hw
    · cases hp

theorem unlink_frame {width : Nat} (start cap fuel : Nat) (state : State width) (address key : Word width)
    (hw : start+7*cap≤2^width) : Keeps start cap state.memory (WordHashHeapUnlink.unlink start cap fuel state address key).2.memory := by
  induction fuel generalizing state address with
  | zero => exact keeps_refl start cap state.memory
  | succ fuel ih =>
    by_cases hz : address.val=0
    · simp only [WordHashHeapUnlink.unlink,ite_eq_left hz];exact keeps_refl start cap state.memory
    · simp only [WordHashHeapUnlink.unlink,ite_eq_right hz]
      cases hr : WordHashHeapUnlink.load start cap state address with
      | none => exact keeps_refl start cap state.memory
      | some node =>
        by_cases hk : node.key.val=key.val
        · simp only [ite_eq_left hk];exact store_frame start cap state _ none hw
        · simp only [ite_eq_right hk]
          have ht:=ih state node.next
          by_cases he : (WordHashHeapUnlink.unlink start cap fuel state node.next key).1.val=node.next.val
          · simp only [ite_eq_left he];exact ht
          · simp only [ite_eq_right he]
            exact keeps_trans start cap _ _ _ ht (store_frame start cap _ _ _ hw)

theorem chain_frame {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key : Word width) (hw : start+7*cap≤2^width) : Keeps start cap state.memory (WordHashHeapUnlink.eraseChain start cap state hash key).memory := by
  have ht:=unlink_frame start cap (state.liveCount.val+1) state
    (WordHashHeapHeads.readHead state.memory start cap state.headCount (word width (hash key).val)) key hw
  exact keeps_trans start cap _ _ _ ht (set_head_frame start cap _ _ _ hw)

theorem plant_frame {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (slot key value : Word width) (hw : start+7*cap≤2^width) : Keeps start cap state.memory (WordHashHeapErase.plant start cap state hash slot key value).memory := by
  have hs:=store_frame start cap state slot (some ⟨key,value,
    WordHashHeapHeads.readHead state.memory start cap state.headCount (word width (hash key).val)⟩) hw
  exact keeps_trans start cap _ _ _ hs (set_head_frame start cap _ _ _ hw)

theorem staged_frame {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key slot : Word width) (last : WordHashLookupPacketExec.Record width) (hw : start+7*cap≤2^width) :
    Keeps start cap state.memory (WordHashHeapErase.staged start cap state hash key slot last).memory := by
  have h0:=chain_frame start cap state hash key hw
  have h1:=chain_frame start cap (WordHashHeapUnlink.eraseChain start cap state hash key) hash last.key hw
  have h2:=plant_frame start cap (WordHashHeapUnlink.eraseChain start cap (WordHashHeapUnlink.eraseChain start cap state hash key) hash last.key)
    hash slot last.key last.value hw
  exact keeps_trans start cap _ _ _ (keeps_trans start cap _ _ _ h0 h1) h2

theorem drop_frame {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key : Word width) (hw : start+7*cap≤2^width) : Keeps start cap state.memory (WordHashHeapErase.dropLast start cap state hash key).memory :=
  chain_frame start cap state hash key hw

theorem relocate_frame {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key slot : Word width) (last : WordHashLookupPacketExec.Record width) (hw : start+7*cap≤2^width) :
    Keeps start cap state.memory (WordHashHeapErase.relocate start cap state hash key slot last).memory :=
  staged_frame start cap state hash key slot last hw

theorem erase_frame {width : Nat} (start cap : Nat) (state : State width) (hash : Word width → Fin cap)
    (key : Word width) (hw : start+7*cap≤2^width) : Keeps start cap state.memory (WordHashHeapErase.erase start cap state hash key).memory := by
  unfold WordHashHeapErase.erase
  split
  · exact keeps_refl start cap state.memory
  · split
    · exact keeps_refl start cap state.memory
    · split
      · exact drop_frame start cap state hash key hw
      · exact relocate_frame start cap state hash key _ _ hw

theorem kept_slice {width : Nat} (start cap otherStart otherCap offset size : Nat)
    (before after : Word width → Word width) (hf : Keeps start cap before after)
    (hs : offset+size≤7*otherCap) (hw : otherStart+7*otherCap≤2^width)
    (hsep : start+7*cap≤otherStart ∨ otherStart+7*otherCap≤start) :
    WordHashArenaSupply.slice after otherStart offset size=WordHashArenaSupply.slice before otherStart offset size := by
  apply WordHashHeapSlices.cells_ext
  · simp only [WordHashArenaSupply.slice,Array.size_ofFn]
  · intro query
    rw [WordHashHeapSlices.cell_slice,WordHashHeapSlices.cell_slice]
    by_cases hq : query<size
    · rw [ite_eq_left hq,ite_eq_left hq]
      apply hf
      rw [word_value width _ (by omega)]
      omega
    · rw [ite_eq_right hq,ite_eq_right hq]

theorem other_bank_image {width : Nat} (start cap otherStart otherCap : Nat)
    (before after : Word width → Word width) (headCount liveCount : Word width)
    (hf : Keeps start cap before after) (hw : otherStart+7*otherCap≤2^width)
    (hsep : start+7*cap≤otherStart ∨ otherStart+7*otherCap≤start) :
    WordHashHeapBank.project after otherStart otherCap headCount liveCount=
      WordHashHeapBank.project before otherStart otherCap headCount liveCount := by
  unfold WordHashHeapBank.project WordHashHeapHeads.heads window
  rw [kept_slice start cap otherStart otherCap _ _ before after hf (field_end otherCap .values) hw hsep,
    kept_slice start cap otherStart otherCap _ _ before after hf (field_end otherCap .owners) hw hsep,
    kept_slice start cap otherStart otherCap _ _ before after hf (field_end otherCap .directory) hw hsep,
    kept_slice start cap otherStart otherCap _ _ before after hf (field_end otherCap .data) hw hsep]

end DynamicLexBFS.WordHashHeapFrame
