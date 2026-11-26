module
public import PaperGroupingWordModel

@[expose] public section

namespace DynamicLexBFS.PaperGroupingWordProgram
open PaperHashBuckets PaperHashChain PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperIndexedWordFrame PaperGroupingArena PaperGroupingWordModel

theorem push_correct {width : Nat} (bits : Nat) (domain : List Nat) (records : List Entry) (arena : Arena)
    (s : FringeGrouping.State Nat) (z : Nat × Nat) (c : Cursor) (hm : Rep bits domain records arena s)
    (hd : ∀ k,k∈domain → k<2^bits) (hw : 2*bits+4≤width)
    (hz : z.2∈domain) (hc : z.2<2^bits) (hv : z.1<2^bits) (hn : arena.next<2^bits) :
    let view := meaning (push width bits arena z) c records
    Rep bits domain view.records view.answer (FringeGrouping.add s z) ∧
    view.answer.next=arena.next+1 ∧ view.words=192 ∧ view.calls=2 ∧ Frame bits records view.records := by
  have hr := push_rep bits domain records arena s z hm hd hw hz hc hv hn
  have hf := edit_frame bits z.2 (some arena.next) records hw hc
    (by intro n he;cases he;exact Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : bits≤width)))
  simp only [push,meaning]
  change Rep bits domain (after records (action width bits z.2 (some arena.next)))
      (pushed arena z.1 z.2 (lookup records (headKey width bits z.2).val)) (FringeGrouping.add s z) ∧
    (pushed arena z.1 z.2 (lookup records (headKey width bits z.2).val)).next=arena.next+1 ∧
    True ∧ True ∧ Frame bits records (after records (action width bits z.2 (some arena.next)))
  rw [head_key_value bits z.2 hw hc]
  exact ⟨hr,rfl,True.intro,True.intro,hf⟩

def accumulate (width bits : Nat) : List (Nat × Nat) → Arena → Program width Arena
  | [],arena => .halt arena 64
  | z::zs,arena => charge 64 (bind (push width bits arena z) (fun next => accumulate width bits zs next))

theorem accumulate_correct {width : Nat} (bits : Nat) (domain : List Nat) (xs : List (Nat × Nat))
    (records : List Entry) (arena : Arena) (s : FringeGrouping.State Nat) (c : Cursor)
    (hm : Rep bits domain records arena s) (hd : ∀ k,k∈domain → k<2^bits) (hw : 2*bits+4≤width)
    (hx : ∀ z,z∈xs → z.2∈domain ∧ z.2<2^bits ∧ z.1<2^bits) (hn : arena.next+xs.length<2^bits) :
    let view := meaning (accumulate width bits xs arena) c records
    Rep bits domain view.records view.answer (FringeGrouping.accumulate xs s) ∧
    view.answer.next=arena.next+xs.length ∧ view.words=256*xs.length+64 ∧
    view.calls=2*xs.length ∧ Frame bits records view.records := by
  induction xs generalizing records arena s c with
  | nil => exact ⟨hm,rfl,rfl,rfl,keeps_refl _ _⟩
  | cons z zs ih =>
    let first := meaning (push width bits arena z) c records
    have hz := hx z List.mem_cons_self
    have hp := push_correct bits domain records arena s z c hm hd hw hz.1 hz.2.1 hz.2.2 (by simp only [List.length_cons] at hn;omega)
    have ht := ih first.records first.answer (FringeGrouping.add s z) first.cursor hp.1
      (fun q hq => hx q (List.mem_cons_of_mem _ hq))
      (by have hf : first.answer.next=arena.next+1 := hp.2.1; simp only [List.length_cons] at hn;omega)
    simp only [accumulate,meaning_charge,meaning_bind]
    refine ⟨ht.1,?_,?_,?_,keeps_trans _ records first.records _ hp.2.2.2.2 ht.2.2.2.2⟩
    · have hfirst := hp.2.1;have htail := ht.2.1
      change first.answer.next=arena.next+1 at hfirst
      change (meaning (accumulate width bits zs first.answer) first.cursor first.records).answer.next=arena.next+(zs.length+1)
      omega
    · have hfirst := hp.2.2.1;have htail := ht.2.2.1
      change first.words=192 at hfirst
      change first.words+(meaning (accumulate width bits zs first.answer) first.cursor first.records).words+64=256*(zs.length+1)+64
      omega
    · have hfirst := hp.2.2.2.1;have htail := ht.2.2.2.1
      change first.calls=2 at hfirst
      change first.calls+(meaning (accumulate width bits zs first.answer) first.cursor first.records).calls=2*(zs.length+1)
      omega

def emit (width bits : Nat) (arena : Arena) : List Nat → Program width (List (Nat × List Nat))
  | [] => .halt [] 64
  | k::ks => .ask (.get (headKey width bits k)) 64 (fun head =>
      let members := walk arena.heap arena.next head []
      bind (emit width bits arena ks) (fun tail => .halt ((k,members.value)::tail) (members.words+64)))

theorem emit_correct {width : Nat} (bits : Nat) (arena : Arena) (keys : List Nat) (bucket : Nat → List Nat)
    (records : List Entry) (c : Cursor) (hw : 2*bits+4≤width) (hk : ∀ k,k∈keys → k<2^bits)
    (hr : ∀ k,k∈keys → Chain arena.heap arena.next (lookup records (PaperWordKeys.pack bits 8 0 k)) (bucket k)) :
    let view := meaning (emit width bits arena keys) c records
    view.answer=keys.map (fun k => (k,(bucket k).reverse)) ∧ view.records=records ∧
    view.words=64*PaperRecordingGroups.mass bucket keys+192*keys.length+64 ∧ view.calls=keys.length := by
  induction keys generalizing c with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons k ks ih =>
    have hm := walk_correct arena.heap arena.next arena.next (lookup records (PaperWordKeys.pack bits 8 0 k)) (bucket k) [] (hr k List.mem_cons_self) (Nat.le_refl _)
    have ht := ih (PaperLinearPolicy.choose c records.length) (fun q hq => hk q (List.mem_cons_of_mem _ hq))
      (fun q hq => hr q (List.mem_cons_of_mem _ hq))
    let tail := meaning (emit width bits arena ks) (PaperLinearPolicy.choose c records.length) records
    simp only [emit,meaning,meaning_bind]
    change ((k,(walk arena.heap arena.next (lookup records (headKey width bits k).val) []).value)::tail.answer)=
        (k::ks).map (fun q => (q,(bucket q).reverse)) ∧ tail.records=records ∧
      tail.words+((walk arena.heap arena.next (lookup records (headKey width bits k).val) []).words+64)+64=
        64*PaperRecordingGroups.mass bucket (k::ks)+192*(k::ks).length+64 ∧ tail.calls+0+1=(k::ks).length
    rw [head_key_value bits k hw (hk k List.mem_cons_self)]
    refine ⟨?_,ht.2.1,?_,?_⟩
    · have hta : tail.answer=ks.map (fun q => (q,(bucket q).reverse)) := ht.1
      rw [hta]
      simp only [hm.1,List.append_nil,List.map_cons]
    · have hmwords := hm.2.1;have htwords := ht.2.2.1
      change (meaning (emit width bits arena ks) (PaperLinearPolicy.choose c records.length) records).words+
        ((walk arena.heap arena.next (lookup records (PaperWordKeys.pack bits 8 0 k)) []).words+64)+64=
          64*PaperRecordingGroups.mass bucket (k::ks)+192*(k::ks).length+64
      simp only [PaperRecordingGroups.mass,List.map_cons,List.sum_cons,List.length_cons]
      simp only [PaperRecordingGroups.mass] at htwords
      omega
    · have htcall := ht.2.2.2
      change (meaning (emit width bits arena ks) (PaperLinearPolicy.choose c records.length) records).calls+0+1=(k::ks).length
      simp only [List.length_cons]
      omega

end DynamicLexBFS.PaperGroupingWordProgram
