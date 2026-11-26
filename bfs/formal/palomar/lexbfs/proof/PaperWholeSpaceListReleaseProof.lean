module
public import PaperWholeSpaceListRelease

@[expose] public section

/-! Space accounting for the outer-list realization used by the certificate.
The live path and occupied dictionary keys have separate invariants. -/
namespace DynamicLexBFS.PaperWholeSpaceListRelease
open PaperHashBuckets PaperHashChain PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperIndexedWordModel PaperWordKeys

theorem release_view {width : Nat} (bits row slot : Nat) (c : Cursor) (records : List Entry) :
    let out := meaning (release width bits row slot) c records
    out.records = after (after records (.erase (getKey width bits row false slot)))
      (.erase (getKey width bits row true slot)) ∧ out.words = 128 ∧ out.calls = 2 :=
  ⟨rfl, rfl, rfl⟩

theorem release_lookup {width : Nat} (bits row slot query : Nat) (c : Cursor)
    (records : List Entry) (hw : 2*bits+3≤width) (hr : row<2^bits) (hs : slot<2^bits) :
    lookup (meaning (release width bits row slot) c records).records query =
      if query = pack bits (tag true) row slot then none
      else if query = pack bits (tag false) row slot then none else lookup records query := by
  rw [(release_view bits row slot c records (width := width)).1]
  change lookup (dropRecords (getKey width bits row true slot).val
    (dropRecords (getKey width bits row false slot).val records)) query = _
  rw [PaperWordStore.lookup_erase, PaperWordStore.lookup_erase,
    key_value bits row true slot hw hr hs, key_value bits row false slot hw hr hs]

theorem default_action (width bits row : Nat) (base : Option Nat) (back : Bool) (slot : Nat) :
    putAction width bits row base back slot (base.getD slot) =
      .erase (getKey width bits row back slot) := by
  unfold putAction stored
  rw [ite_eq_left (show base.getD slot = base.getD slot from rfl)] <;> rfl

theorem release_rep {width : Nat} (bits row slot : Nat) (base : Option Nat) (c : Cursor)
    (records : List Entry) (heap : IndexedLinks.Heap Nat)
    (hm : Rep bits row base records heap) (hc : Closed bits heap)
    (hw : 2*bits+3≤width) (hr : row<2^bits) (hs : slot<2^bits) (hb : base.getD slot < 2^bits) :
    Rep bits row base (meaning (release width bits row slot) c records).records
      (clearFields heap base slot) ∧ Closed bits (clearFields heap base slot) := by
  have hfirst := put_rep bits row base records heap false slot (base.getD slot) hm hw hr hs hb
  have hlast := put_rep bits row base _ _ true slot (base.getD slot) hfirst hw hr hs hb
  refine ⟨?_, set_closed bits _ true slot _ (set_closed bits heap false slot _ hc hb) hb⟩
  rw [(release_view bits row slot c records (width := width)).1]
  simpa only [default_action, clearFields] using hlast

theorem clear_live (heap : IndexedLinks.Heap Nat) (base : Option Nat) (sentinel slot : Nat)
    (xs : List Nat) (hl : IndexedLinks.Rep heap sentinel xs) (hs : slot ∉ sentinel :: xs) :
    IndexedLinks.Rep (clearFields heap base slot) sentinel xs := by
  have hsRev : slot ∉ sentinel :: xs.reverse := by simpa only [List.mem_cons, List.mem_reverse] using hs
  exact ⟨hl.1, IndexedLinks.path_frame heap.next sentinel sentinel slot (base.getD slot) xs hl.2.1 hs,
    IndexedLinks.path_frame heap.prev sentinel sentinel slot (base.getD slot) xs.reverse hl.2.2 hsRev⟩

theorem reuse (heap : IndexedLinks.Heap Nat) (base : Option Nat) (pivot slot : Nat) (h : pivot ≠ slot) :
    IndexedLinks.insertBeforeState (clearFields heap base slot) pivot slot =
      IndexedLinks.insertBeforeState heap pivot slot := by
  have hp : (clearFields heap base slot).prev pivot = heap.prev pivot := by
    change IndexedLinks.write heap.prev slot (base.getD slot) pivot = heap.prev pivot
    exact ite_eq_right h
  unfold IndexedLinks.insertBeforeState
  simp only [hp]
  congr 1
  · funext q
    by_cases hq : q = slot
    · simp only [IndexedLinks.write, hq, ite_true]
    · change IndexedLinks.write (IndexedLinks.write (IndexedLinks.write heap.next slot _) _ _) slot _ q = _
      simp only [IndexedLinks.write, ite_eq_right hq]
  · funext q
    by_cases hq : q = slot
    · simp only [IndexedLinks.write, hq, ite_true]
    · change IndexedLinks.write (IndexedLinks.write (IndexedLinks.write heap.prev slot _) _ _) slot _ q = _
      simp only [IndexedLinks.write, ite_eq_right hq]

theorem unlink_lookup_other {width : Nat} (bits row slot query : Nat) (base : Option Nat)
    (records : List Entry) (heap : IndexedLinks.Heap Nat) (c : Cursor)
    (hm : Rep bits row base records heap) (hc : Closed bits heap)
    (hw : 2*bits+3≤width) (hr : row<2^bits) (hs : slot<2^bits)
    (hp : query ≠ pack bits (tag false) row (heap.prev slot))
    (hn : query ≠ pack bits (tag true) row (heap.next slot)) :
    lookup (meaning (PaperIndexedWordProgram.unlink width bits row base slot) c records).records query =
      lookup records query := by
  rw [(PaperIndexedWordProgram.unlink_meaning bits row base records heap slot c hm hw hr hs).1]
  unfold PaperIndexedWordProgram.unlinkRows
  have hprev : heap.prev slot < 2^bits := hc true slot hs
  have hnext : heap.next slot < 2^bits := hc false slot hs
  rw [put_frame bits row base _ true (heap.next slot) (heap.prev slot) query hw hr hnext hprev hn,
    put_frame bits row base _ false (heap.prev slot) (heap.next slot) query hw hr hprev hnext hp]

theorem stale_front {width : Nat} (bits slot next : Nat) (tail : List Nat) (c : Cursor)
    (records : List Entry) (heap : IndexedLinks.Heap Nat)
    (hm : Rep bits 0 (some 0) records heap) (hc : Closed bits heap)
    (hl : IndexedLinks.Rep heap 0 (slot :: next :: tail))
    (hw : 2*bits+3≤width) (hs : slot<2^bits) :
    lookup (meaning (PaperIndexedWordProgram.unlink width bits 0 (some 0) slot) c records).records
      (pack bits (tag false) 0 slot) = some next := by
  have hr := Nat.two_pow_pos bits
  have links : heap.prev slot = 0 ∧ heap.next slot = next :=
    IndexedLinks.links_at heap 0 slot [] (next :: tail) hl
  have hzero := (List.nodup_cons.mp hl.1).1
  have hslot : slot ≠ 0 := fun h => hzero (by simp [h])
  have hnext : next ≠ 0 := fun h => hzero (by simp [h])
  have old := hm false slot hs
  change (lookup records (pack bits (tag false) 0 slot)).getD 0 = heap.next slot at old
  rw [links.2] at old
  rw [unlink_lookup_other bits 0 slot _ (some 0) records heap c hm hc hw hr hs]
  · cases h : lookup records (pack bits (tag false) 0 slot) with
    | none => exact (hnext (by simpa only [h, Option.getD_none] using old.symm)).elim
    | some v => exact congrArg some (by simpa only [h, Option.getD_some] using old)
  · intro h
    exact hslot ((pack_injective bits _ _ _ _ _ _ hr hs hr (hc true slot hs) h).2.2.trans links.1)
  · intro h
    exact Bool.noConfusion (tag_injective false true
      (pack_injective bits _ _ _ _ _ _ hr hs hr (hc false slot hs) h).1)

theorem certificate_clear_keeps_outer {width : Nat} (bits i slot : Nat) (back : Bool)
    (data : CertificateHeap.Data Nat) (state : CertificateReclaim.Stores Nat) (records doneRecords : List Entry)
    (cc dc : Cursor) (hm : PaperReclaimMeanBase.Rep bits records doneRecords state)
    (hc : PaperCertificateWord.Closed bits state.heap) (hw : 2*bits+3≤width)
    (hsize : 7<2^bits) (hi : i<2^bits) (hs : slot<2^bits)
    (hd : PaperCertificateWord.DataBound bits data) :
    lookup (meaning (PaperReclaimMeanBase.eraseCertificate width bits i data) cc records).records
      (pack bits (tag back) 0 slot) = lookup records (pack bits (tag back) 0 slot) :=
  (PaperReclaimMeanBase.erase_correct bits i data state records doneRecords cc dc hm hc hw hsize hi hd).frame
    _ (PaperMachineFrame.tagged_avoids bits 0 (Nat.two_pow_pos bits) back slot hs)

theorem empty_owned (bits row : Nat) (live : List Nat) : Owned bits row live [] :=
  fun _ _ _ _ => rfl

theorem head_mem (sentinel : Nat) (xs : List Nat) : xs.headD sentinel ∈ sentinel :: xs := by
  cases xs <;> simp

theorem unlink_targets_live (heap : IndexedLinks.Heap Nat) (sentinel slot : Nat)
    (pre post : List Nat) (hl : IndexedLinks.Rep heap sentinel (pre ++ slot :: post)) :
    heap.prev slot ∈ sentinel :: (pre ++ post) ∧ heap.next slot ∈ sentinel :: (pre ++ post) := by
  obtain ⟨hp, hn⟩ := IndexedLinks.links_at heap sentinel slot pre post hl
  rw [hp, hn]
  have hprev := IndexedLinks.last_member sentinel pre
  have hnext := head_mem sentinel post
  simp only [List.mem_cons, List.mem_append] at *
  exact ⟨hprev.imp_right Or.inl, hnext.imp_right Or.inr⟩

theorem detach_not_live (sentinel slot : Nat) (pre post : List Nat)
    (hn : (sentinel :: (pre ++ slot :: post)).Nodup) :
    slot ∉ sentinel :: (pre ++ post) := by
  have hs := (List.nodup_cons.mp hn).1
  have h := (List.nodup_append.mp (List.nodup_cons.mp hn).2)
  have hpre : slot ∉ pre := fun hm => h.2.2 slot hm slot (by simp) rfl
  have hpost := (List.nodup_cons.mp h.2.1).1
  intro hm
  simp only [List.mem_cons, List.mem_append] at hm
  exact hm.elim (fun he => hs (by simp [he])) (fun hmem => hmem.elim hpre hpost)

theorem retire_correct {width : Nat} (bits row sentinel slot : Nat) (base : Option Nat)
    (pre post : List Nat) (records : List Entry) (heap : IndexedLinks.Heap Nat) (c : Cursor)
    (hm : Rep bits row base records heap) (hc : Closed bits heap)
    (hl : IndexedLinks.Rep heap sentinel (pre ++ slot :: post))
    (ho : Owned bits row (sentinel :: (pre ++ slot :: post)) records)
    (hw : 2*bits+3≤width) (hr : row<2^bits) (hs : slot<2^bits) (hb : base.getD slot < 2^bits) :
    let out := meaning (retire width bits row base slot) c records
    let next := clearFields (IndexedLinks.unlinkState heap slot) base slot
    (Rep bits row base out.records next ∧ Closed bits next) ∧
    IndexedLinks.Rep next sentinel (pre ++ post) ∧
    Owned bits row (sentinel :: (pre ++ post)) out.records ∧ out.words = 192 ∧ out.calls = 6 := by
  let old := meaning (PaperIndexedWordProgram.unlink width bits row base slot) c records
  let out := meaning (release width bits row slot) old.cursor old.records
  have hview : meaning (retire width bits row base slot) c records =
      ⟨out.answer, out.records, out.cursor, old.words + out.words, old.calls + out.calls⟩ :=
    meaning_bind _ _ _ _
  rw [hview]
  have hv := PaperIndexedWordProgram.unlink_meaning bits row base records heap slot c hm hw hr hs
  have hraw := PaperIndexedWordProgram.unlink_rep bits row base records heap slot hm hc hw hr hs
  have hold : Rep bits row base old.records (IndexedLinks.unlinkState heap slot) := hv.1.symm ▸ hraw.1
  have hrOut := release_rep bits row slot base old.cursor old.records (IndexedLinks.unlinkState heap slot)
    hold hraw.2 hw hr hs hb
  have hlOut := clear_live (IndexedLinks.unlinkState heap slot) base sentinel slot (pre ++ post)
    (IndexedLinks.unlink_rep heap sentinel slot pre post hl) (detach_not_live sentinel slot pre post hl.1)
  have hcOut := release_view bits row slot old.cursor old.records (width := width)
  have hwords : old.words + out.words = 192 := by
    rw [hcOut.2.1]
    have h : old.words = 64 := hv.2.1
    rw [h]
  have hcalls : old.calls + out.calls = 6 := by
    rw [hcOut.2.2]
    have h : old.calls = 4 := hv.2.2
    rw [h]
  refine ⟨hrOut, hlOut, ?_, hwords, hcalls⟩
  intro back v hvb he
  change lookup out.records (pack bits (tag back) row v) = none
  rw [release_lookup bits row slot _ old.cursor old.records hw hr hs]
  by_cases hslot : v = slot
  · subst v
    cases back <;> simp
  · have hkey (d : Bool) : pack bits (tag back) row v ≠ pack bits (tag d) row slot :=
      fun heq => hslot (pack_injective bits _ _ _ _ _ _ hr hvb hr hs heq).2.2
    rw [ite_eq_right (hkey true), ite_eq_right (hkey false)]
    have targets := unlink_targets_live heap sentinel slot pre post hl
    have hprev : pack bits (tag back) row v ≠ pack bits (tag false) row (heap.prev slot) := by
      intro heq
      have hvp := (pack_injective bits _ _ _ _ _ _ hr hvb hr (hc true slot hs) heq).2.2
      exact he (hvp.symm ▸ targets.1)
    have hnext : pack bits (tag back) row v ≠ pack bits (tag true) row (heap.next slot) := by
      intro heq
      have hvn := (pack_injective bits _ _ _ _ _ _ hr hvb hr (hc false slot hs) heq).2.2
      exact he (hvn.symm ▸ targets.2)
    change lookup (meaning (PaperIndexedWordProgram.unlink width bits row base slot) c records).records
      (pack bits (tag back) row v) = none
    rw [unlink_lookup_other bits row slot _ base records heap c hm hc hw hr hs hprev hnext]
    apply ho back v hvb
    simpa only [List.mem_cons, List.mem_append, hslot, false_or] using he

theorem insert_owned {width : Nat} (bits row sentinel fresh : Nat) (base : Option Nat)
    (pre post : List Nat) (records : List Entry) (heap : IndexedLinks.Heap Nat) (c : Cursor)
    (hm : Rep bits row base records heap) (hc : Closed bits heap)
    (hl : IndexedLinks.Rep heap sentinel (pre ++ post))
    (ho : Owned bits row (sentinel :: (pre ++ post)) records)
    (hw : 2*bits+3≤width) (hr : row<2^bits) (hp : post.headD sentinel<2^bits) (hf : fresh<2^bits) :
    Owned bits row (sentinel :: (pre ++ fresh :: post))
      (meaning (PaperIndexedWordProgram.insertBefore width bits row base (post.headD sentinel) fresh) c records).records := by
  intro back v hv hnot
  have hs : ∀ q ∈ sentinel :: (pre ++ fresh :: post), q ≠ v :=
    fun q hq h => hnot (h ▸ hq)
  have hold : sentinel :: (pre ++ post) ⊆ sentinel :: (pre ++ fresh :: post) :=
    ((List.sublist_cons_self fresh post).append_left pre |>.cons_cons sentinel).subset
  -- Apply the frame law only to the three actual write addresses.
  have hprev := IndexedLinks.last_member sentinel pre
  have hprev' : IndexedLinks.last sentinel pre ∈ sentinel :: (pre ++ post) := by
    simp only [List.mem_cons, List.mem_append] at *
    exact hprev.imp_right Or.inl
  have hpivot : post.headD sentinel ∈ sentinel :: (pre ++ post) := by
    have h := head_mem sentinel post
    simp only [List.mem_cons, List.mem_append] at *
    exact h.imp_right Or.inr
  have htarget (d : Bool) (q : Nat) (hq : q<2^bits) (hmem : q ∈ sentinel :: (pre ++ fresh :: post)) :
      pack bits (tag back) row v ≠ pack bits (tag d) row q :=
    fun he => hs q hmem (pack_injective bits _ _ _ _ _ _ hr hv hr hq he).2.2.symm
  let pivot := post.headD sentinel
  have hleft : heap.prev pivot<2^bits := hc true pivot hp
  have hmemLeft : heap.prev pivot ∈ sentinel :: (pre ++ fresh :: post) := by
    have he : heap.prev pivot = IndexedLinks.last sentinel pre := (IndexedLinks.links_gap heap sentinel pre post hl).1
    rw [he]
    exact hold hprev'
  have hmemFresh : fresh ∈ sentinel :: (pre ++ fresh :: post) := by simp
  rw [(PaperIndexedWordProgram.insert_meaning bits row base records heap pivot fresh c hm hw hr hp).1]
  unfold PaperIndexedWordProgram.insertRows
  rw [put_frame bits row base _ true _ _ _ hw hr hf hleft (htarget true fresh hf hmemFresh),
    put_frame bits row base _ true _ _ _ hw hr hp hf (htarget true pivot hp (hold hpivot)),
    put_frame bits row base _ false _ _ _ hw hr hf hp (htarget false fresh hf hmemFresh),
    put_frame bits row base _ false _ _ _ hw hr hleft hf (htarget false (heap.prev pivot) hleft hmemLeft)]
  exact ho back v hv (fun h => hnot (hold h))

theorem keys_bound (bits row : Nat) (live rowKeys : List Nat) (records : List Entry)
    (ho : Owned bits row live records) (hn : rowKeys.Nodup)
    (hrow : ∀ q ∈ rowKeys, ∃ back slot, slot<2^bits ∧ q = pack bits (tag back) row slot ∧
      lookup records q ≠ none) :
    rowKeys.length ≤ 2 * live.length := by
  have hsub : rowKeys ⊆ keys bits row live := by
    intro q hq
    obtain ⟨back, slot, hb, rfl, hf⟩ := hrow q hq
    have hs : slot ∈ live := Classical.byContradiction (fun he => hf (ho back slot hb he))
    cases back
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨slot, hs, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨slot, hs, rfl⟩)
  have hl := List.Nodup.length_le_of_subset hn hsub
  simpa only [keys, List.length_append, List.length_map, Nat.two_mul] using hl

end DynamicLexBFS.PaperWholeSpaceListRelease
