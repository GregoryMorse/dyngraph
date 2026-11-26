module
public import PaperGroupingWordProgram

@[expose] public section

namespace DynamicLexBFS.PaperGroupingWord
open PaperHashBuckets PaperHashChain PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperIndexedWordFrame PaperGroupingArena PaperGroupingWordModel PaperGroupingWordProgram

def group (width bits : Nat) (xs : List (Nat × Nat)) : Program width (List (Nat × List Nat)) :=
  bind (reset width bits xs) (fun _ =>
    bind (accumulate width bits xs empty) (fun arena =>
      let keys := PaperRecordingGroups.reverseInto arena.keys []
      charge (keys.words+64) (bind (emit width bits arena keys.value) (fun groups =>
        bind (reset width bits xs) (fun _ =>
          bind (release width arena.next) (fun _ => .halt groups 64))))))

theorem keys_domain (xs : List (Nat × Nat)) (k : Nat)
    (hk : k∈(FringeGrouping.accumulate xs FringeGrouping.empty).keys.reverse) : k∈xs.map Prod.snd := by
  have hg : k∈(FringeGrouping.groups xs).map Prod.fst := by
    let s := FringeGrouping.accumulate xs FringeGrouping.empty
    change k∈(s.keys.reverse.map (fun q => (q,(s.bucket q).reverse))).map Prod.fst
    exact List.mem_map.mpr ⟨(k,(s.bucket k).reverse),List.mem_map.mpr ⟨k,hk,rfl⟩,rfl⟩
  exact (FringeGrouping.groups_key_membership xs k).mp hg

theorem group_correct {width : Nat} (bits : Nat) (xs : List (Nat × Nat)) (records : List Entry) (c : Cursor)
    (hw : 2*bits+4≤width) (hx : ∀ z,z∈xs → z.2<2^bits ∧ z.1<2^bits) (hn : xs.length<2^bits) :
    let view := meaning (group width bits xs) c records
    view.answer=(PaperRecordingGroups.group xs).value ∧ Frame bits records view.records ∧
    view.words≤8192*(xs.length+1) ∧ view.calls≤8*(xs.length+1) ∧
    ∀ k,k∈xs.map Prod.snd → lookup view.records (PaperWordKeys.pack bits 8 0 k)=none := by
  let domain := xs.map Prod.snd
  have hd : ∀ k,k∈domain → k<2^bits := by
    intro k hk;obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hk;exact (hx z hz).1
  let first := meaning (reset width bits xs) c records
  have hfirst := reset_rep bits xs records c hw (fun z hz => (hx z hz).1)
  have hf := reset_frame bits xs records c hw (fun z hz => (hx z hz).1)
  have hfc := reset_counts width bits xs records c
  let arena := meaning (accumulate width bits xs empty) first.cursor first.records
  let s := FringeGrouping.accumulate xs FringeGrouping.empty
  have ha := accumulate_correct bits domain xs first.records empty FringeGrouping.empty first.cursor hfirst hd hw
    (fun z hz => ⟨List.mem_map.mpr ⟨z,hz,rfl⟩,(hx z hz).1,(hx z hz).2⟩)
    (by simpa only [PaperGroupingArena.empty,Nat.zero_add] using hn)
  let reversed := PaperRecordingGroups.reverseInto arena.answer.keys []
  have hr := PaperRecordingGroups.reverse_refines arena.answer.keys []
  have hrev : reversed.value=s.keys.reverse := by
    rw [hr.1,List.append_nil,ha.1.keys]
  have hkey : ∀ k,k∈reversed.value → k∈domain := by
    intro k hk;rw [hrev] at hk;exact keys_domain xs k hk
  let emitted := meaning (emit width bits arena.answer reversed.value) arena.cursor arena.records
  have he := emit_correct bits arena.answer reversed.value s.bucket arena.records arena.cursor hw
    (fun k hk => hd k (hkey k hk)) (fun k hk => ha.1.bucket k (hkey k hk))
  have hlen : reversed.value.length≤xs.length := by
    rw [hrev]
    simpa only [FringeGrouping.groups,List.length_map] using FringeGrouping.groups_length_le xs
  have hmass : PaperRecordingGroups.mass s.bucket reversed.value=xs.length := by
    rw [hrev]
    simpa only [FringeGrouping.groups,PaperRecordingGroups.mass,List.map_map,Function.comp_def,List.length_reverse] using FringeGrouping.groups_mass xs
  have hkeylen : arena.answer.keys.length≤xs.length := by
    rw [ha.1.keys]
    have h := hlen
    rw [hrev,List.length_reverse] at h
    exact h
  let last := meaning (reset width bits xs) emitted.cursor emitted.records
  have hlc := reset_counts width bits xs emitted.records emitted.cursor
  have hlf := reset_frame bits xs emitted.records emitted.cursor hw (fun z hz => (hx z hz).1)
  have hwhole : Frame bits records last.records := by
    apply keeps_trans _ records first.records _ hf
    apply keeps_trans _ first.records arena.records _ ha.2.2.2.2
    apply keeps_trans _ arena.records emitted.records _
      (by rw [he.2.1];exact keeps_refl _ _)
    exact hlf
  simp only [group,meaning_bind,meaning_charge,release_meaning,meaning]
  refine ⟨?_,hwhole,?_,?_,?_⟩
  · change emitted.answer=(PaperRecordingGroups.group xs).value
    rw [he.1,hrev,(PaperRecordingGroups.group_refines xs).1] <;> rfl
  · change first.words+(arena.words+(emitted.words+(last.words+(64*(arena.answer.next+1)+64))+(reversed.words+64)))≤8192*(xs.length+1)
    have hfw := hfc.1;have haw := ha.2.2.1;have hew := he.2.2.1;have hlw := hlc.1;have han := ha.2.1
    change first.words=64*(xs.length+1) at hfw
    change arena.words=256*xs.length+64 at haw
    change last.words=64*(xs.length+1) at hlw
    have hrw : reversed.words≤128*arena.answer.keys.length+64 := by
      have h := hr.2
      change reversed.words+reversed.requests≤128*arena.answer.keys.length+64 at h
      omega
    change arena.answer.next=0+xs.length at han
    rw [Nat.zero_add] at han
    change emitted.words=64*PaperRecordingGroups.mass s.bucket reversed.value+192*reversed.value.length+64 at hew
    rw [hmass] at hew
    omega
  · change first.calls+(arena.calls+(emitted.calls+(last.calls+(0+0))))≤8*(xs.length+1)
    have hfc' := hfc.2;have hac := ha.2.2.2.1;have hec := he.2.2.2;have hlc' := hlc.2
    change first.calls=xs.length at hfc'
    change arena.calls=2*xs.length at hac
    change emitted.calls=reversed.value.length at hec
    change last.calls=xs.length at hlc'
    omega
  · intro k hk
    change lookup last.records (PaperWordKeys.pack bits 8 0 k)=none
    rw [reset_lookup bits xs emitted.records emitted.cursor hw (fun z hz => (hx z hz).1) k (hd k hk),ite_eq_left hk]

theorem group_mean {width : Nat} (bits : Nat) (xs : List (Nat × Nat)) (records : List Entry) (c : Cursor)
    (old : PaperAffineHash.Seed width → PaperLinearDictionary.State)
    (hdict : ∀ seed,PaperLinearDictionary.Model seed (old seed) records) (hc : ∀ seed,(old seed).cursor=c)
    (hw : 2*bits+4≤width) (hx : ∀ z,z∈xs → z.2<2^bits ∧ z.1<2^bits) (hn : xs.length<2^bits)
    (hroom : records.length+8*(xs.length+1)<2^(width-2)) :
    let p := group width bits xs
    let spec := meaning p c records
    (∀ seed,PaperLinearDictionary.Model seed (run seed p (old seed)).value.2 spec.records ∧
      (run seed p (old seed)).value.1=(PaperRecordingGroups.group xs).value) ∧
    Frame bits records spec.records ∧
    PaperAffineHash.mean (fun seed => PaperVerifierMeter.units (run seed p (old seed)))≤4194304*(xs.length+1)*PaperAffineHash.samples width := by
  have hg := group_correct bits xs records c hw hx hn
  have ht := PaperRequestMean.correct_mean (by omega : 2≤width) (group width bits xs) old c records hdict hc (by have hb := hg.2.2.2.1;omega)
  refine ⟨fun seed => ⟨(ht.1 seed).1,(ht.1 seed).2.1.trans hg.1⟩,hg.2.1,?_⟩
  have hb : (meaning (group width bits xs) c records).words+262144*((meaning (group width bits xs) c records).calls+1)≤4194304*(xs.length+1) := by
    have hw' := hg.2.2.1;have hc' := hg.2.2.2.1;omega
  exact Nat.le_trans ht.2 (Nat.mul_le_mul_right (PaperAffineHash.samples width) hb)

end DynamicLexBFS.PaperGroupingWord
