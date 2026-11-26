module
public import PaperBoundaryQuery

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

namespace DynamicLexBFS.PaperBoundaryQuery
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind

theorem event_correct {width : Nat} (bits handle : Nat) (rows : List (Nat × List Nat))
    (state : CollapseView.State Nat) (records : List Entry) (c : Cursor)
    (hm : PaperCertificateWord.Rep bits records state.stores.heap)
    (hc : PaperCertificateWord.Closed bits state.stores.heap)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hh : handle<2^bits) :
    Reads records (meaning (event width bits rows handle) c records)
      (PaperBoundaryLocate.readEvent state rows handle).value (8192*(rows.length+1)) 21 := by
  have rootRead := PaperCertificateWord.read_meaning (width:=width) bits handle records state.stores.heap c hm (by omega) (by omega) hh
  rw [event,meaning_charge,meaning_bind,rootRead]
  dsimp only
  cases hn : state.stores.heap handle with
  | none =>
    exact ⟨by simp only [meaning,PaperBoundaryLocate.readEvent,hn],rfl,by simp only [meaning];omega,by simp only [meaning];omega⟩
  | some node =>
    have nb := hc handle node hh hn
    rcases node with ⟨parent,born,data⟩
    cases data with
    | done v t =>
      exact ⟨by simp only [meaning,PaperBoundaryLocate.readEvent,hn],rfl,by simp only [meaning];omega,by simp only [meaning];omega⟩
    | cell slot =>
      have hg := row_get_words slot rows
      exact ⟨by simp only [meaning,PaperBoundaryLocate.readEvent,hn],rfl,by simp only [meaning];omega,by simp only [meaning];omega⟩
    | branch kind stamp left right =>
      have leftRead := PaperCertificateWord.read_meaning (width:=width) bits left records state.stores.heap
        (PaperCertificateWord.advance 7 c records.length) hm (by omega) (by omega) nb.2.2.2.2.2.1
      have rightRead := PaperCertificateWord.read_meaning (width:=width) bits right records state.stores.heap
        (PaperCertificateWord.advance 7 (PaperCertificateWord.advance 7 c records.length) records.length)
        hm (by omega) (by omega) nb.2.2.2.2.2.2
      rw [meaning_bind,leftRead]
      dsimp only
      rw [meaning_bind,rightRead]
      dsimp only
      cases hl : state.stores.heap left with
      | none =>
        cases hr : state.stores.heap right <;>
          exact ⟨by simp only [meaning,PaperBoundaryLocate.readEvent,hn,hl,hr],rfl,by simp only [meaning];omega,by simp only [meaning];omega⟩
      | some ln =>
        rcases ln with ⟨lp,lb,ld⟩
        cases ld with
        | done v t =>
          cases hr : state.stores.heap right <;>
            exact ⟨by simp only [meaning,PaperBoundaryLocate.readEvent,hn,hl,hr],rfl,by simp only [meaning];omega,by simp only [meaning];omega⟩
        | branch k t l r =>
          cases hr : state.stores.heap right <;>
            exact ⟨by simp only [meaning,PaperBoundaryLocate.readEvent,hn,hl,hr],rfl,by simp only [meaning];omega,by simp only [meaning];omega⟩
        | cell lc =>
          cases hr : state.stores.heap right with
          | none =>
            exact ⟨by simp only [meaning,PaperBoundaryLocate.readEvent,hn,hl,hr],rfl,by simp only [meaning];omega,by simp only [meaning];omega⟩
          | some rn =>
            rcases rn with ⟨rp,rb,rd⟩
            cases rd with
            | done v t =>
              exact ⟨by simp only [meaning,PaperBoundaryLocate.readEvent,hn,hl,hr],rfl,by simp only [meaning];omega,by simp only [meaning];omega⟩
            | branch k t l r =>
              exact ⟨by simp only [meaning,PaperBoundaryLocate.readEvent,hn,hl,hr],rfl,by simp only [meaning];omega,by simp only [meaning];omega⟩
            | cell rc =>
              have hg := row_get_words lc rows
              have hh := row_get_words rc rows
              exact ⟨by simp only [meaning,PaperBoundaryLocate.readEvent,hn,hl,hr],rfl,by simp only [meaning];omega,by simp only [meaning];omega⟩

theorem slots_correct {width : Nat} (bits handle : Nat) (state : CollapseView.State Nat)
    (records : List Entry) (c : Cursor) (hm : PaperCertificateWord.Rep bits records state.stores.heap)
    (hc : PaperCertificateWord.Closed bits state.stores.heap)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hh : handle<2^bits) :
    Reads records (meaning (slots width bits handle) c records)
      (PaperBoundaryLocate.slots state handle).value 4096 21 := by
  have rootRead := PaperCertificateWord.read_meaning (width:=width) bits handle records state.stores.heap c hm (by omega) (by omega) hh
  rw [slots,meaning_charge,meaning_bind,rootRead]
  dsimp only
  cases hn : state.stores.heap handle with
  | none => exact ⟨by simp only [meaning,PaperBoundaryLocate.slots,hn],rfl,by simp only [meaning];omega,by simp only [meaning];omega⟩
  | some node =>
    have nb := hc handle node hh hn
    rcases node with ⟨parent,born,data⟩
    cases data with
    | done v t => exact ⟨by simp only [meaning,PaperBoundaryLocate.slots,hn],rfl,by simp only [meaning];omega,by simp only [meaning];omega⟩
    | cell slot => exact ⟨by simp only [meaning,PaperBoundaryLocate.slots,hn],rfl,by simp only [meaning];omega,by simp only [meaning];omega⟩
    | branch kind stamp left right =>
      have leftRead := PaperCertificateWord.read_meaning (width:=width) bits left records state.stores.heap
        (PaperCertificateWord.advance 7 c records.length) hm (by omega) (by omega) nb.2.2.2.2.2.1
      have rightRead := PaperCertificateWord.read_meaning (width:=width) bits right records state.stores.heap
        (PaperCertificateWord.advance 7 (PaperCertificateWord.advance 7 c records.length) records.length)
        hm (by omega) (by omega) nb.2.2.2.2.2.2
      rw [meaning_bind,leftRead]
      dsimp only
      rw [meaning_bind,rightRead]
      dsimp only
      cases hl : state.stores.heap left with
      | none =>
        cases hr : state.stores.heap right <;>
          exact ⟨by simp only [meaning,PaperBoundaryLocate.slots,hn,hl,hr],rfl,by simp only [meaning];omega,by simp only [meaning];omega⟩
      | some ln =>
        rcases ln with ⟨lp,lb,ld⟩
        cases ld with
        | done v t =>
          cases hr : state.stores.heap right <;>
            exact ⟨by simp only [meaning,PaperBoundaryLocate.slots,hn,hl,hr],rfl,by simp only [meaning];omega,by simp only [meaning];omega⟩
        | branch k t l r =>
          cases hr : state.stores.heap right <;>
            exact ⟨by simp only [meaning,PaperBoundaryLocate.slots,hn,hl,hr],rfl,by simp only [meaning];omega,by simp only [meaning];omega⟩
        | cell lc =>
          cases hr : state.stores.heap right with
          | none => exact ⟨by simp only [meaning,PaperBoundaryLocate.slots,hn,hl,hr],rfl,by simp only [meaning];omega,by simp only [meaning];omega⟩
          | some rn =>
            rcases rn with ⟨rp,rb,rd⟩
            cases rd <;> exact ⟨by simp only [meaning,PaperBoundaryLocate.slots,hn,hl,hr],rfl,by simp only [meaning];omega,by simp only [meaning];omega⟩

theorem locate_correct {width : Nat} (bits pivot y time : Nat) (rows : List (Nat × List Nat))
    (state : CollapseView.State Nat) (records : List Entry) (c : Cursor)
    (hm : PaperCertificateWord.Rep bits records state.stores.heap)
    (hmap : PaperCellMapWord.Rep bits records state.stores.cell)
    (hc : PaperCertificateWord.Closed bits state.stores.heap) (hmclosed : PaperCellMapWord.Closed bits state.stores.cell)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hrows : ∀ row,row∈rows → row.1<2^bits) :
    Reads records (meaning (locate width bits rows pivot y time) c records)
      (PaperBoundaryLocate.locate state rows pivot y time).value
      (16384*((rows.map Prod.snd).flatten.length+rows.length+1)) 36 ∧
    (∀ handle e,(PaperBoundaryLocate.locate state rows pivot y time).value=some (handle,e) → handle<2^bits) := by
  have seekBound := row_seek_words y rows
  have seekEq := (PaperBoundaryRows.seek_refines y rows).1
  rw [locate,meaning_charge]
  dsimp only
  cases hf : (PaperBoundaryRows.seek y rows).value with
  | none =>
    exact ⟨⟨by simp only [meaning,PaperBoundaryLocate.locate,hf],rfl,by simp only [meaning];omega,by simp only [meaning];omega⟩,
      by intro handle e he;simp only [PaperBoundaryLocate.locate,hf] at he;cases he⟩
  | some row =>
    have membership := BoundaryRows.seek_sound y rows row (seekEq.symm.trans hf)
    have picked := target_correct (width:=width) bits pivot time row.1 state records c hm hmap hc hmclosed hw hsize (hrows row membership.1)
    generalize ht : meaning (target width bits pivot time row.1) c records = first at picked
    rw [meaning_bind,ht]
    dsimp only
    rw [picked.1.answer_eq,picked.1.records_eq]
    cases hp : (PaperBoundaryLocate.target state pivot time row.1).value with
    | none =>
      exact ⟨⟨by simp only [meaning,PaperBoundaryLocate.locate,hf,hp],rfl,
          by simp only [meaning];have h:=picked.1.words_le;omega,by exact Nat.le_trans picked.1.calls_le (by omega)⟩,
        by intro handle e he;simp only [PaperBoundaryLocate.locate,hf,hp] at he;cases he⟩
    | some handle =>
      have hevent := event_correct (width:=width) bits handle rows state records first.cursor hm hc hw hsize (picked.2 handle hp)
      generalize hv : meaning (event width bits rows handle) first.cursor records = last at hevent
      rw [meaning_bind,hv]
      dsimp only
      refine ⟨⟨?_,hevent.records_eq,?_,?_⟩,?_⟩
      · simp only [meaning,PaperBoundaryLocate.locate,hf,hp,hevent.answer_eq]
      · simp only [meaning];have h1:=picked.1.words_le;have h2:=hevent.words_le;omega
      · simp only [meaning];have h1:=picked.1.calls_le;have h2:=hevent.calls_le;omega
      · intro out e he
        simp only [PaperBoundaryLocate.locate,hf,hp] at he
        obtain ⟨e',_,heq⟩ := Option.map_eq_some_iff.mp he
        have same := (Prod.mk.inj heq).1
        exact same ▸ picked.2 handle hp

theorem query_correct {width : Nat} (bits pivot y time : Nat) (rows : List (Nat × List Nat))
    (state : CollapseView.State Nat) (records : List Entry) (c : Cursor)
    (hm : PaperCertificateWord.Rep bits records state.stores.heap)
    (hmap : PaperCellMapWord.Rep bits records state.stores.cell)
    (hc : PaperCertificateWord.Closed bits state.stores.heap) (hmclosed : PaperCellMapWord.Closed bits state.stores.cell)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hrows : ∀ row,row∈rows → row.1<2^bits) :
    Reads records (meaning (query width bits rows pivot y time) c records) (source state rows pivot y time)
      (32768*((rows.map Prod.snd).flatten.length+rows.length+1)) 57 := by
  have located := locate_correct (width:=width) bits pivot y time rows state records c hm hmap hc hmclosed hw hsize hrows
  generalize hl : meaning (locate width bits rows pivot y time) c records=first at located
  rw [query,meaning_charge,meaning_bind,hl]
  dsimp only
  rw [located.1.answer_eq,located.1.records_eq]
  cases hf : (PaperBoundaryLocate.locate state rows pivot y time).value with
  | none =>
    exact ⟨by simp only [meaning,source,hf,Option.map_none],rfl,by simp only [meaning];have h:=located.1.words_le;omega,
      by exact Nat.le_trans located.1.calls_le (by omega)⟩
  | some pair =>
    rcases pair with ⟨handle,e⟩
    have readSlots := slots_correct (width:=width) bits handle state records first.cursor hm hc hw hsize (located.2 handle e hf)
    generalize hs : meaning (slots width bits handle) first.cursor records=last at readSlots
    rw [meaning_bind,hs]
    dsimp only
    exact ⟨by simp only [meaning,source,hf,readSlots.answer_eq,Option.map_some],readSlots.records_eq,
      by simp only [meaning];have h1:=located.1.words_le;have h2:=readSlots.words_le;omega,
      by simp only [meaning];have h1:=located.1.calls_le;have h2:=readSlots.calls_le;omega⟩

end DynamicLexBFS.PaperBoundaryQuery
