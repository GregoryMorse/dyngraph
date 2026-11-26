module
public import PaperRowPointerDomain

@[expose] public section

namespace DynamicLexBFS.PaperRowWordModel
open PaperHashBuckets PaperHashChain PaperWordKeys PaperWordStore PaperLinearCursor PaperRequestProgram PaperRequestBind

/-! These are native RAM components. Returning them describes memory after
in-place pointer/payload writes; it neither copies memory nor stores a heap
function in a dictionary word. Dictionary fields remain actual word requests. -/
structure Native where
  heap : CircularStore.Heap Nat
  payload : Nat → Option Nat
  nextId : Nat

def native (state : CircularIndex.State Nat Nat) : Native := ⟨state.nodes.heap,state.payload,state.nextId⟩
abbrev Rep (bits : Nat) (records : List Entry) (state : CircularIndex.State Nat Nat) :=
  PaperChildWordModel.Rep bits (lookup records) state

structure Closed (bits : Nat) (state : CircularIndex.State Nat Nat) : Prop where
  heap : PaperRowPointerDomain.Heap bits state.nodes.heap
  payload : ∀ h v,h<2^bits → state.payload h=some v → v<2^bits
  head : ∀ p,p<2^bits → PaperRowPointerDomain.Pointer bits (state.nodes.heads p)
  index : ∀ p v,p<2^bits → v<2^bits → PaperRowPointerDomain.Pointer bits (state.index p v)
  count : ∀ p,p<2^bits → state.counts p<2^bits
  nextId : state.nextId<2^bits

structure NativeClosed (bits : Nat) (side : Native) : Prop where
  heap : PaperRowPointerDomain.Heap bits side.heap
  payload : ∀ h v,h<2^bits → side.payload h=some v → v<2^bits
  nextId : side.nextId<2^bits

def headSet (state : CircularIndex.State Nat Nat) (p : Nat) (head : Option Nat) : CircularIndex.State Nat Nat :=
  {state with nodes := ⟨state.nodes.heap,CircularIndex.put state.nodes.heads p head⟩}
def countSet (state : CircularIndex.State Nat Nat) (p n : Nat) : CircularIndex.State Nat Nat :=
  {state with counts := CircularIndex.put state.counts p n}

def install (state : CircularIndex.State Nat Nat) (p v : Nat) (index head : Option Nat) (count : Nat) (side : Native) : CircularIndex.State Nat Nat :=
  ⟨⟨side.heap,CircularIndex.put state.nodes.heads p head⟩,CircularIndex.putIndex state.index p v index,
    side.payload,CircularIndex.put state.counts p count,side.nextId⟩

theorem install_closed (bits : Nat) (state : CircularIndex.State Nat Nat) (p v : Nat)
    (index head : Option Nat) (size : Nat) (side : Native) (hc : Closed bits state)
    (hn : NativeClosed bits side) (hi : PaperRowPointerDomain.Pointer bits index)
    (hh : PaperRowPointerDomain.Pointer bits head) (hs : size<2^bits) :
    Closed bits (install state p v index head size side) := by
  refine ⟨hn.heap,hn.payload,?_,?_,?_,hn.nextId⟩
  · intro q hq
    change PaperRowPointerDomain.Pointer bits (CircularIndex.put state.nodes.heads p head q)
    by_cases he : q=p
    · simpa only [CircularIndex.put,ite_eq_left he] using hh
    · simpa only [CircularIndex.put,ite_eq_right he] using hc.head q hq
  · intro q w hq hw
    change PaperRowPointerDomain.Pointer bits (CircularIndex.putIndex state.index p v index q w)
    rw [CircularIndexAppend.index_at]
    by_cases he : q=p ∧ w=v
    · simpa only [ite_eq_left he] using hi
    · simpa only [ite_eq_right he] using hc.index q w hq hw
  · intro q hq
    change CircularIndex.put state.counts p size q<2^bits
    by_cases he : q=p
    · simpa only [CircularIndex.put,ite_eq_left he] using hs
    · simpa only [CircularIndex.put,ite_eq_right he] using hc.count q hq

def appendNative (side : Native) (head : Option Nat) (v : Nat) : PaperVerifierMeter.Result (Native × Option Nat) :=
  let cleared := PaperPointerOps.execute PaperPointerOps.clear side.nextId ⟨side.heap,none⟩
  let added := PaperPointerOps.execute PaperPointerOps.append side.nextId ⟨cleared.frame.store.heap,head⟩
  ⟨(⟨added.frame.store.heap,CircularIndex.put side.payload side.nextId (some v),side.nextId+1⟩,added.frame.store.head),
    cleared.words+added.words+128,0⟩

def eraseNative (side : Native) (head : Option Nat) (h : Nat) : PaperVerifierMeter.Result (Native × Option Nat) :=
  let cut := PaperPointerOps.execute PaperPointerOps.erase h ⟨side.heap,head⟩
  ⟨(⟨cut.frame.store.heap,side.payload,side.nextId⟩,cut.frame.store.head),cut.words+128,0⟩

theorem append_native_safe (bits : Nat) (side : Native) (head : Option Nat) (v : Nat)
    (hc : NativeClosed bits side) (hh : PaperRowPointerDomain.Pointer bits head)
    (hv : v<2^bits) (hnext : side.nextId+1<2^bits) :
    NativeClosed bits (appendNative side head v).value.1 ∧
      PaperRowPointerDomain.Pointer bits (appendNative side head v).value.2 ∧ (appendNative side head v).words≤512 := by
  let cleared := PaperPointerOps.execute PaperPointerOps.clear side.nextId ⟨side.heap,none⟩
  have hs := (PaperRowPointerDomain.execute_safe bits side.nextId PaperPointerOps.clear ⟨side.heap,none⟩ hc.nextId hc.heap (by intro n he;cases he)).1
  have ha := (PaperRowPointerDomain.execute_safe bits side.nextId PaperPointerOps.append ⟨cleared.frame.store.heap,head⟩ hc.nextId hs.heap hh).1
  have hw1 := PaperPointerOps.clear_word_bound side.nextId ⟨side.heap,none⟩
  have hw2 := PaperPointerOps.append_word_bound side.nextId ⟨cleared.frame.store.heap,head⟩
  refine ⟨⟨ha.heap,?_,hnext⟩,ha.head,?_⟩
  · intro h w hb he
    change CircularIndex.put side.payload side.nextId (some v) h=some w at he
    by_cases hq : h=side.nextId
    · simp only [CircularIndex.put,ite_eq_left hq] at he
      have hh' := Option.some.inj he
      omega
    · simp only [CircularIndex.put,ite_eq_right hq] at he
      exact hc.payload h w hb he
  · change (PaperPointerOps.execute PaperPointerOps.clear side.nextId ⟨side.heap,none⟩).words+
      (PaperPointerOps.execute PaperPointerOps.append side.nextId ⟨cleared.frame.store.heap,head⟩).words+128≤512
    omega

theorem erase_native_safe (bits : Nat) (side : Native) (head : Option Nat) (h : Nat)
    (hc : NativeClosed bits side) (hh : PaperRowPointerDomain.Pointer bits head) (hi : h<2^bits) :
    NativeClosed bits (eraseNative side head h).value.1 ∧
      PaperRowPointerDomain.Pointer bits (eraseNative side head h).value.2 ∧ (eraseNative side head h).words≤512 := by
  have hs := (PaperRowPointerDomain.execute_safe bits h PaperPointerOps.erase ⟨side.heap,head⟩ hi hc.heap hh).1
  have hw := PaperPointerOps.erase_word_bound h ⟨side.heap,head⟩
  exact ⟨⟨hs.heap,hc.payload,hc.nextId⟩,hs.head,by change (PaperPointerOps.execute PaperPointerOps.erase h ⟨side.heap,head⟩).words+128≤512;omega⟩

theorem head_rep (bits : Nat) (store : Nat → Option Nat) (state : CircularIndex.State Nat Nat)
    (p : Nat) (head : Option Nat) (hm : PaperChildWordModel.Rep bits store state) (hp : p<2^bits) :
    PaperChildWordModel.Rep bits (update store (pack bits 1 p 0) head) (headSet state p head) := by
  refine ⟨?_,?_,?_⟩
  · intro q v hq hv
    rw [update_other _ _ _ _ (pack_tag_ne bits 0 q v 1 p 0 hq hv hp (Nat.two_pow_pos bits) (by decide))]
    exact hm.index q v hq hv
  · intro q hq
    by_cases he : q=p
    · subst q;simp only [update,ite_true,headSet,CircularIndex.put]
    · have hk : pack bits 1 q 0≠pack bits 1 p 0 := by
        intro h;exact he (pack_injective bits 1 q 0 1 p 0 hq (Nat.two_pow_pos bits) hp (Nat.two_pow_pos bits) h).2.1
      rw [update_other _ _ _ _ hk]
      simpa only [headSet,CircularIndex.put,ite_eq_right he] using hm.head q hq
  · intro q hq
    rw [update_other _ _ _ _ (pack_tag_ne bits 2 q 0 1 p 0 hq (Nat.two_pow_pos bits) hp (Nat.two_pow_pos bits) (by decide))]
    exact hm.count q hq

theorem count_rep (bits : Nat) (store : Nat → Option Nat) (state : CircularIndex.State Nat Nat)
    (p n : Nat) (hm : PaperChildWordModel.Rep bits store state) (hp : p<2^bits) :
    PaperChildWordModel.Rep bits (update store (pack bits 2 p 0) (some n)) (countSet state p n) := by
  refine ⟨?_,?_,?_⟩
  · intro q v hq hv
    rw [update_other _ _ _ _ (pack_tag_ne bits 0 q v 2 p 0 hq hv hp (Nat.two_pow_pos bits) (by decide))]
    exact hm.index q v hq hv
  · intro q hq
    rw [update_other _ _ _ _ (pack_tag_ne bits 1 q 0 2 p 0 hq (Nat.two_pow_pos bits) hp (Nat.two_pow_pos bits) (by decide))]
    exact hm.head q hq
  · intro q hq
    by_cases he : q=p
    · subst q;simp only [update,ite_true,Option.getD_some,countSet,CircularIndex.put]
    · have hk : pack bits 2 q 0≠pack bits 2 p 0 := by
        intro h;exact he (pack_injective bits 2 q 0 2 p 0 hq (Nat.two_pow_pos bits) hp (Nat.two_pow_pos bits) h).2.1
      rw [update_other _ _ _ _ hk]
      simpa only [countSet,CircularIndex.put,ite_eq_right he] using hm.count q hq

theorem count_le_next (state : CircularIndex.State Nat Nat) (rows : Nat → List Nat)
    (hm : CircularIndex.Model state rows) (p : Nat) : state.counts p≤state.nextId := by
  rw [hm.sizes p]
  have hl : (rows p).length≤(List.range state.nextId).length := by
    apply (CircularStore.model_nodup _ _ (hm.family.lists p)).length_le_of_subset
    intro h hh
    exact List.mem_range.mpr (hm.bounded p h hh)
  simpa only [List.length_range] using hl

def get (width bits field p v : Nat) : Program width (Option Nat) :=
  .ask (.get (key width bits field p v)) 64 (fun found => .halt found 0)
def count (width bits p : Nat) : Program width Nat :=
  .ask (.get (key width bits 2 p 0)) 64 (fun found => .halt (found.getD 0) 0)
def put (width bits field p v : Nat) (value : Option Nat) : Program width Unit :=
  .ask (edit width (key width bits field p v) value) 64 (fun _ => .halt () 0)

theorem get_index {width : Nat} (bits p v : Nat) (records : List Entry) (state : CircularIndex.State Nat Nat) (c : Cursor)
    (hm : Rep bits records state) (hw : 2*bits+2≤width) (hp : p<2^bits) (hv : v<2^bits) :
    meaning (get width bits 0 p v) c records=⟨state.index p v,records,PaperLinearPolicy.choose c records.length,64,1⟩ := by
  simp only [get,meaning]
  change (⟨lookup records (key width bits 0 p v).val,records,PaperLinearPolicy.choose c records.length,64,1⟩ : View (Option Nat))=_
  rw [key_value width 2 bits 0 p v (by decide) hp hv hw,hm.index p v hp hv]

theorem get_head {width : Nat} (bits p : Nat) (records : List Entry) (state : CircularIndex.State Nat Nat) (c : Cursor)
    (hm : Rep bits records state) (hw : 2*bits+2≤width) (hp : p<2^bits) :
    meaning (get width bits 1 p 0) c records=⟨state.nodes.heads p,records,PaperLinearPolicy.choose c records.length,64,1⟩ := by
  simp only [get,meaning]
  change (⟨lookup records (key width bits 1 p 0).val,records,PaperLinearPolicy.choose c records.length,64,1⟩ : View (Option Nat))=_
  rw [key_value width 2 bits 1 p 0 (by decide) hp (Nat.two_pow_pos bits) hw,hm.head p hp]

theorem get_count {width : Nat} (bits p : Nat) (records : List Entry) (state : CircularIndex.State Nat Nat) (c : Cursor)
    (hm : Rep bits records state) (hw : 2*bits+2≤width) (hp : p<2^bits) :
    meaning (count width bits p) c records=⟨state.counts p,records,PaperLinearPolicy.choose c records.length,64,1⟩ := by
  simp only [count,meaning]
  change (⟨(lookup records (key width bits 2 p 0).val).getD 0,records,PaperLinearPolicy.choose c records.length,64,1⟩ : View Nat)=_
  rw [key_value width 2 bits 2 p 0 (by decide) hp (Nat.two_pow_pos bits) hw,hm.count p hp]

theorem put_lookup {width : Nat} (bits field p v : Nat) (value : Option Nat) (records : List Entry) (c : Cursor)
    (hw : 2*bits+2≤width) (hf : field<4) (hp : p<2^bits) (hv : v<2^bits)
    (hvalue : PaperRowPointerDomain.Pointer bits value) :
    lookup (meaning (put width bits field p v value) c records).records=
      update (lookup records) (pack bits field p v) value := by
  funext q
  change lookup (after records (edit width (key width bits field p v) value)) q=_
  rw [edit_lookup records _ value (by
    intro n he
    exact Nat.lt_of_lt_of_le (hvalue n he) (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : bits≤width))),
    key_value width 2 bits field p v hf hp hv hw]

def metadata (width bits p v : Nat) (index head : Option Nat) (size : Nat) : Program width Unit :=
  bind (put width bits 0 p v index) (fun _ =>
    bind (put width bits 1 p 0 head) (fun _ => put width bits 2 p 0 (some size)))

theorem metadata_correct {width : Nat} (bits p v : Nat) (index head : Option Nat) (size : Nat)
    (records : List Entry) (state : CircularIndex.State Nat Nat) (c : Cursor)
    (hm : Rep bits records state) (hw : 2*bits+2≤width) (hp : p<2^bits) (hv : v<2^bits)
    (hi : PaperRowPointerDomain.Pointer bits index) (hh : PaperRowPointerDomain.Pointer bits head) (hs : size<2^bits) :
    let view := meaning (metadata width bits p v index head size) c records
    Rep bits view.records (install state p v index head size (native state)) ∧ view.words=192 ∧ view.calls=3 := by
  let a := meaning (put width bits 0 p v index) c records
  have hA : Rep bits a.records (PaperChildWordModel.indexed state p v index) := by
    change PaperChildWordModel.Rep bits (lookup a.records) _
    rw [put_lookup bits 0 p v index records c hw (by decide) hp hv hi]
    exact PaperChildWordModel.put_rep bits (lookup records) state p v index hm hp hv
  let b := meaning (put width bits 1 p 0 head) a.cursor a.records
  have hB : Rep bits b.records (headSet (PaperChildWordModel.indexed state p v index) p head) := by
    change PaperChildWordModel.Rep bits (lookup b.records) _
    rw [put_lookup bits 1 p 0 head a.records a.cursor hw (by decide) hp (Nat.two_pow_pos bits) hh]
    exact head_rep bits (lookup a.records) _ p head hA hp
  let d := meaning (put width bits 2 p 0 (some size)) b.cursor b.records
  have hD : Rep bits d.records (install state p v index head size (native state)) := by
    have hn : PaperRowPointerDomain.Pointer bits (some size) := by intro n he;cases he;exact hs
    have ht := count_rep bits (lookup b.records) (headSet (PaperChildWordModel.indexed state p v index) p head) p size hB hp
    change PaperChildWordModel.Rep bits (lookup d.records) _
    rw [put_lookup bits 2 p 0 (some size) b.records b.cursor hw (by decide) hp (Nat.two_pow_pos bits) hn]
    exact ht
  simp only [metadata,meaning_bind,put,meaning]
  exact ⟨hD,True.intro,True.intro⟩

end DynamicLexBFS.PaperRowWordModel
