module
public import WordHashLazyRelocate
public import WordHashPackedCompact

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashLazyErase
open WordHashLookupPacket
open WordHashLazyBank (State project load lookup)

def hit {width buckets : Nat} (state : State width) (hash : Word width → Fin buckets)
    (key : Word width) : Option Nat :=
  let packet:=lookup state hash key
  if packet.answerTag.val=0 then none else some (packet.cursor.val-1)

def erase {width buckets : Nat} (state : State width) (hash : Word width → Fin buckets)
    (key : Word width) : State width :=
  match hit state hash key with
  | none => state
  | some slot =>
    match load state state.count with
    | none => state
    | some last =>
      if slot=state.count.val-1 then WordHashLazyCompact.dropLast hash state key
      else WordHashLazyRelocate.relocate hash state key (word width slot) last

theorem hit_valid {width : Nat} (capacity buckets : Nat) (state : State width)
    (hash : Word width → Fin buckets) (records : List (WordHashGlobalBuild.Entry width))
    (hm : WordHashGlobalBuild.Model hash capacity records (project buckets state))
    (hd : state.data.size=4*capacity) (key : Word width)
    (hw : 18<2^width) (hp : 5*(capacity+1)+1<2^width) :
    WordHashDenseCompact.ValidHit records (project buckets state) key (hit state hash key) := by
  have he:=WordHashLazyBank.lookup_refinement capacity buckets state hash key hd hw (by omega)
  have hv:=WordHashPackedCompact.lookup_valid width capacity buckets hash records (project buckets state) hm hw hp key
  unfold WordHashPackedCompact.sourceHit at hv
  rw [←he] at hv
  exact hv

theorem refinement {width : Nat} (capacity buckets : Nat) (state : State width)
    (hash : Word width → Fin buckets) (records : List (WordHashGlobalBuild.Entry width))
    (hs : WordHashLazyHeads.Shape buckets state.heads)
    (hm : WordHashGlobalBuild.Model hash capacity records (project buckets state))
    (hn : (WordHashArrayKeys.keys records).Nodup)
    (hk : WordHashArrayKeys.Model (project buckets state) (WordHashArrayKeys.keys records))
    (hd : state.data.size=4*capacity) (key : Word width)
    (hw : 18<2^width) (hp : 5*(capacity+1)+1<2^width) :
    project buckets (erase state hash key)=WordHashDenseCompact.eraseAt hash (project buckets state) key (hit state hash key) := by
  have hv:=hit_valid capacity buckets state hash records hm hd key hw hp
  cases hh : hit state hash key with
  | none => simp only [erase,hh,WordHashDenseCompact.eraseAt]
  | some slot =>
    have hvalid : ∃ victim,((project buckets state).data[slot]?).getD none=some victim ∧ victim.key.val=key.val := by
      simpa only [hh,WordHashDenseCompact.ValidHit] using hv
    obtain ⟨victim,hvictim,hkey⟩:=hvalid
    have hslot : slot<state.count.val := WordHashValueInvariant.slot_lt_count width capacity buckets hash records _ hm slot victim hvictim
    have hpos : 0<state.count.val := by omega
    obtain ⟨last,hlast⟩:=WordHashDenseOccupancy.last width capacity buckets hash records (project buckets state) hm hn hpos
    have hr : load state state.count=some last := by
      rw [WordHashLazyBank.load_refinement buckets state]
      simp only [WordHashLookupArray.read,show state.count.val≠0 by omega,ite_false]
      exact hlast
    simp only [erase,hh,hr,WordHashDenseCompact.eraseAt,hlast]
    change project buckets (if slot=state.count.val-1 then WordHashLazyCompact.dropLast hash state key
        else WordHashLazyRelocate.relocate hash state key (word width slot) last) =
      if slot=state.count.val-1 then WordHashDenseCompact.dropLast hash (project buckets state) key
      else WordHashDenseCompact.relocate hash (project buckets state) key slot last
    by_cases he : slot=state.count.val-1
    · simp only [he,ite_true]
      have hvlast : victim=last := Option.some.inj ((he ▸ hvictim).symm.trans hlast)
      have hkLast : last.key.val=key.val := hvlast ▸ hkey
      exact WordHashLazyCompact.drop_refinement capacity buckets hash state records key last hs hm hn hk hlast hkLast hd (by omega) (by omega)
    · simp only [he,ite_false]
      have hword : (word width slot).val=slot := word_value width _ (by have hb:=state.count.isLt;omega)
      rw [WordHashLazyRelocate.refinement capacity buckets hash state records key (word width slot) victim last hs hm hn hk
        (by rw [hword];exact hvictim) hkey hlast (by rw [hword];omega) hd (by omega) (by omega),hword]

theorem correct {width : Nat} (capacity buckets : Nat) (state : State width)
    (hash : Word width → Fin buckets) (records : List (WordHashGlobalBuild.Entry width))
    (hs : WordHashLazyHeads.Shape buckets state.heads)
    (hm : WordHashGlobalBuild.Model hash capacity records (project buckets state))
    (hn : (WordHashArrayKeys.keys records).Nodup)
    (hk : WordHashArrayKeys.Model (project buckets state) (WordHashArrayKeys.keys records))
    (hd : state.data.size=4*capacity) (key : Word width)
    (hw : 18<2^width) (hp : 5*(capacity+1)+1<2^width) :
    ∃ changed,WordHashGlobalBuild.Model hash capacity changed (project buckets (erase state hash key)) ∧
      WordHashArrayKeys.Model (project buckets (erase state hash key)) (WordHashArrayKeys.keys changed) ∧
      (WordHashArrayKeys.keys changed).Nodup ∧
      ∀ query,WordHashBucketLookup.lookup (WordHashLogicalRecords.logical changed) query=
        if query=key.val then none else WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query := by
  rw [refinement capacity buckets state hash records hs hm hn hk hd key hw hp]
  exact WordHashDenseCompact.erase_at_correct width capacity buckets hash records _ key _ hm hn hk
    (hit_valid capacity buckets state hash records hm hd key hw hp) (by omega)

theorem metadata {width : Nat} (buckets : Nat) (state : State width) (hash : Word width → Fin buckets)
    (key : Word width) (hs : WordHashLazyHeads.Shape buckets state.heads) :
    (erase state hash key).data.size=state.data.size ∧
      (erase state hash key).count.val≤state.count.val ∧
      WordHashLazyHeads.Shape buckets (erase state hash key).heads := by
  unfold erase
  cases hh : hit state hash key with
  | none => exact ⟨rfl,Nat.le_refl _,hs⟩
  | some slot =>
    cases hr : load state state.count with
    | none => exact ⟨rfl,Nat.le_refl _,hs⟩
    | some last =>
      simp only []
      by_cases he : slot=state.count.val-1
      · rw [ite_eq_left he]
        have hdata:=(WordHashLazyUnlink.chain_layout hash state key).2
        have hcount : (WordHashLazyCompact.dropLast hash state key).count.val=state.count.val-1 :=
          word_value width _ (by have h:=state.count.isLt;omega)
        exact ⟨hdata,by rw [hcount];omega,WordHashLazyCompact.drop_head_shape buckets hash state key hs⟩
      · rw [ite_eq_right he]
        have h:=WordHashLazyRelocate.layout buckets hash state key (word width slot) last hs
        exact ⟨h.2.1,by rw [h.1];omega,h.2.2⟩

theorem queries {width : Nat} (capacity buckets : Nat) (state : State width)
    (hash : Word width → Fin buckets) (records : List (WordHashGlobalBuild.Entry width))
    (hs : WordHashLazyHeads.Shape buckets state.heads)
    (hm : WordHashGlobalBuild.Model hash capacity records (project buckets state))
    (hn : (WordHashArrayKeys.keys records).Nodup)
    (hk : WordHashArrayKeys.Model (project buckets state) (WordHashArrayKeys.keys records))
    (hd : state.data.size=4*capacity) (key query : Word width)
    (hw : 18<2^width) (hp : 5*(capacity+1)+1<2^width) :
    (decode (lookup (erase state hash key) hash query)).answer=
        (if query.val=key.val then none else WordHashBucketLookup.lookup (WordHashLogicalRecords.logical records) query.val) ∧
      (decode (lookup (erase state hash key) hash query)).pc=.done := by
  obtain ⟨changed,hmodel,_,_,heffect⟩:=correct capacity buckets state hash records hs hm hn hk hd key hw hp
  have hdata:=((metadata buckets state hash key hs).1).trans hd
  have hq:=WordHashLazyBank.query_correct capacity buckets _ hash changed hmodel hdata query hw hp
  rw [heffect] at hq
  exact hq

end DynamicLexBFS.WordHashLazyErase
