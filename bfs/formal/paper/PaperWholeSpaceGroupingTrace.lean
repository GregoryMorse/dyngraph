module
public import PaperGroupingWord
public import PaperWholeSpaceRequestPeak

@[expose] public section

/-! S04.space. The grouping dictionary can change only its touched head
keys. This is a property of every request of the actual grouping code. -/
namespace DynamicLexBFS.PaperWholeSpaceGroupingTrace
open PaperHashBuckets PaperHashChain PaperWordKeys PaperWordStore PaperLinearCursor
open PaperRequestProgram PaperRequestBind PaperWholeSpaceRequestStates PaperIndexedWordFrame
open PaperGroupingWordModel PaperGroupingWordProgram PaperGroupingArena

def Outside (bits : Nat) (keys : List Nat) (q : Nat) : Prop :=
  ∀ k ∈ keys, q≠pack bits 8 0 k

theorem head_keeps {width : Nat} (bits key : Nat) (keys : List Nat) (records : List Entry)
    (value : Option Nat) (hw : 2*bits+4≤width) (hk : key<2^bits) (member : key∈keys) :
    Keeps (Outside bits keys) records (after records (action width bits key value)) := by
  intro q hq
  have other : q≠(headKey width bits key).val := by
    rw [head_key_value bits key hw hk]
    exact hq key member
  cases value with
  | none => simp only [action,edit,after_lookup,update_other _ _ _ _ other]
  | some v => simp only [action,edit,after_lookup,update_other _ _ _ _ other]

theorem reset_trace {width : Nat} (bits : Nat) (keys : List Nat) (xs : List (Nat × Nat))
    (before records : List Entry) (c : Cursor)
    (hw : 2*bits+4≤width) (domain : ∀ z ∈ xs, z.2∈keys ∧ z.2<2^bits)
    (kept : Keeps (Outside bits keys) before records) :
    Throughout (Keeps (Outside bits keys) before) (reset width bits xs) c records := by
  induction xs generalizing records c with
  | nil => exact kept
  | cons z rest ih =>
    have h := domain z List.mem_cons_self
    have next := keeps_trans _ before records _ kept
      (head_keeps (width:=width) bits z.2 keys records none hw h.2 h.1)
    exact ⟨kept,ih _ _ (fun z hz => domain z (List.mem_cons_of_mem _ hz)) next⟩

theorem accumulate_trace {width : Nat} (bits : Nat) (keys : List Nat) (xs : List (Nat × Nat))
    (arena : Arena) (before records : List Entry) (c : Cursor)
    (hw : 2*bits+4≤width) (domain : ∀ z ∈ xs, z.2∈keys ∧ z.2<2^bits)
    (kept : Keeps (Outside bits keys) before records) :
    Throughout (Keeps (Outside bits keys) before) (accumulate width bits xs arena) c records := by
  induction xs generalizing records arena c with
  | nil => exact kept
  | cons z rest ih =>
    let first := push width bits arena z
    let out := meaning first c records
    have h := domain z List.mem_cons_self
    have next := keeps_trans _ before records _ kept
      (head_keeps (width:=width) bits z.2 keys records (some arena.next) hw h.2 h.1)
    have firstTrace : Throughout (Keeps (Outside bits keys) before) first c records :=
      ⟨kept,kept,next⟩
    rw [accumulate,charge_iff,bind_iff]
    exact ⟨firstTrace,ih out.answer out.records out.cursor
      (fun z hz => domain z (List.mem_cons_of_mem _ hz)) (returned _ first c records firstTrace)⟩

theorem emit_trace {width : Nat} (bits : Nat) (arena : Arena) (ks : List Nat) (ok : List Entry → Prop)
    (records : List Entry) (c : Cursor) (h : ok records) :
    Throughout ok (emit width bits arena ks) c records := by
  induction ks generalizing c with
  | nil => exact h
  | cons k rest ih =>
    simp only [emit,Throughout]
    refine ⟨h,?_⟩
    rw [bind_iff]
    have tail := ih (PaperLinearPolicy.choose c records.length)
    exact ⟨tail,returned ok (emit width bits arena rest) _ records tail⟩

theorem release_trace (width n : Nat) (ok : List Entry → Prop)
    (records : List Entry) (c : Cursor) (h : ok records) :
    Throughout ok (release width n) c records := by
  induction n with
  | zero => exact h
  | succ n ih => simpa only [release,charge_iff] using ih

theorem group_trace {width : Nat} (bits : Nat) (xs : List (Nat × Nat)) (records : List Entry)
    (c : Cursor) (hw : 2*bits+4≤width) (bounds : ∀ z ∈ xs, z.2<2^bits) :
    Throughout (Keeps (Outside bits (xs.map Prod.snd)) records) (PaperGroupingWord.group width bits xs) c records := by
  let keys := xs.map Prod.snd
  let ok := Keeps (Outside bits keys) records
  have hx : ∀ z ∈ xs, z.2∈keys ∧ z.2<2^bits := fun z hz => ⟨List.mem_map.mpr ⟨z,hz,rfl⟩,bounds z hz⟩
  let start := reset width bits xs
  let a := meaning start c records
  let fill := accumulate width bits xs empty
  let b := meaning fill a.cursor a.records
  let inOrder := (PaperRecordingGroups.reverseInto b.answer.keys []).value
  let emitRows := emit width bits b.answer inOrder
  let d := meaning emitRows b.cursor b.records
  let e := meaning start d.cursor d.records
  let free := release width b.answer.next
  have ha := reset_trace (width:=width) bits keys xs records records c hw hx (keeps_refl _ records)
  have hb := accumulate_trace (width:=width) bits keys xs empty records a.records a.cursor hw hx
    (returned ok start c records ha)
  have hd := emit_trace (width:=width) bits b.answer inOrder ok b.records b.cursor (returned _ fill a.cursor a.records hb)
  have he := reset_trace (width:=width) bits keys xs records d.records d.cursor hw hx (returned ok emitRows b.cursor b.records hd)
  have hf := release_trace width b.answer.next ok e.records e.cursor (returned ok start d.cursor d.records he)
  simp only [PaperGroupingWord.group,bind_iff,charge_iff]
  exact ⟨ha,hb,hd,he,hf,returned ok free e.cursor e.records hf⟩

end DynamicLexBFS.PaperWholeSpaceGroupingTrace
