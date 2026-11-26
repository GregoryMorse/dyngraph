module
public import PaperRowWordModel

@[expose] public section

namespace DynamicLexBFS.PaperRowWordProgram
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperRowWordModel

def source (ins : Bool) (state : CircularIndex.State Nat Nat) (p v : Nat) :=
  if ins then PaperChildIndex.append state p v else PaperChildIndex.erase state p v

def computed (ins : Bool) (state : CircularIndex.State Nat Nat) (p v : Nat) : CircularIndex.State Nat Nat :=
  match ins,state.index p v with
  | true,none =>
    let out := appendNative (native state) (state.nodes.heads p) v
    install state p v (some state.nextId) out.value.2 (state.counts p+1) out.value.1
  | false,some h =>
    let out := eraseNative (native state) (state.nodes.heads p) h
    install state p v none out.value.2 (state.counts p-1) out.value.1
  | _,_ => state

theorem source_equation (ins : Bool) (state : CircularIndex.State Nat Nat) (p v : Nat) :
    (source ins state p v).value=computed ins state p v := by
  cases ins <;> cases hh : state.index p v <;>
    simp only [source,computed,PaperChildIndex.append,PaperChildIndex.erase,PaperChildIndex.readIndex,
      PaperChildIndex.putIndex,PaperChildIndex.clearHeap,PaperChildIndex.familyAppend,PaperChildIndex.familyErase,
      hh,appendNative,eraseNative,install,native,Bool.false_eq_true,ite_true,ite_false,
      CircularFamily.view,CircularIndex.putIndex]

theorem source_model (ins : Bool) (state : CircularIndex.State Nat Nat) (rows : Nat → List Nat)
    (hm : CircularIndex.Model state rows) (p v : Nat) : ∃ newRows,CircularIndex.Model (source ins state p v).value newRows := by
  cases ins with
  | true =>
    change ∃ newRows,CircularIndex.Model (PaperChildIndex.append state p v).value newRows
    rw [(PaperChildIndex.append_refines state p v).1]
    cases hh : state.index p v with
    | none => exact ⟨_,(CircularIndexAppend.correct_cost state rows hm p v hh).1⟩
    | some h => simpa only [CircularIndexAppend.append,hh] using Exists.intro rows hm
  | false =>
    change ∃ newRows,CircularIndex.Model (PaperChildIndex.erase state p v).value newRows
    rw [(PaperChildIndex.erase_refines state p v).1]
    cases hh : state.index p v with
    | none => simpa only [CircularIndexErase.erase,hh] using Exists.intro rows hm
    | some h =>
      obtain ⟨h,pre,post,_,_,hnew,_⟩ := CircularIndexErase.correct_cost state rows hm p v (by rw [hh];intro he;cases he)
      exact ⟨_,hnew⟩

theorem source_counter (ins : Bool) (state : CircularIndex.State Nat Nat) (p v : Nat) :
    (source ins state p v).value.nextId≤state.nextId+1 := by
  rw [source_equation]
  cases ins <;> cases hh : state.index p v <;> simp only [computed,hh,install,appendNative,eraseNative,native] <;> omega

def program (width bits : Nat) (ins : Bool) (p v : Nat) (side : Native) : Program width Native :=
  charge 128 (bind (get width bits 0 p v) (fun found =>
    match ins,found with
    | true,none =>
      bind (get width bits 1 p 0) (fun head => bind (count width bits p) (fun size =>
        let out := appendNative side head v
        charge out.words (bind (metadata width bits p v (some side.nextId) out.value.2 (size+1)) (fun _ => .halt out.value.1 64))))
    | false,some h =>
      bind (get width bits 1 p 0) (fun head => bind (count width bits p) (fun size =>
        let out := eraseNative side head h
        charge out.words (bind (metadata width bits p v none out.value.2 (size-1)) (fun _ => .halt out.value.1 64))))
    | _,_ => .halt side 64))

structure Correct (bits : Nat) (view : View Native) (state : CircularIndex.State Nat Nat) : Prop where
  represented : Rep bits view.records state
  native : view.answer=native state
  closed : Closed bits state
  words : view.words≤4096
  calls : view.calls≤6

theorem correct {width : Nat} (bits : Nat) (ins : Bool) (p v : Nat) (records : List Entry)
    (state : CircularIndex.State Nat Nat) (rows : Nat → List Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hl : CircularIndex.Model state rows)
    (hw : 2*bits+2≤width) (hp : p<2^bits) (hv : v<2^bits) (hnext : state.nextId+1<2^bits) :
    Correct bits (meaning (program width bits ins p v (native state)) c records) (source ins state p v).value := by
  have hi := get_index bits p v records state c hm hw hp hv
  let c1 := PaperLinearPolicy.choose c records.length
  let c2 := PaperLinearPolicy.choose c1 records.length
  let c3 := PaperLinearPolicy.choose c2 records.length
  have hh := get_head bits p records state (PaperLinearPolicy.choose c records.length) hm hw hp
  have hn := get_count bits p records state (PaperLinearPolicy.choose (PaperLinearPolicy.choose c records.length) records.length) hm hw hp
  have hnc : NativeClosed bits (native state) := ⟨hc.heap,hc.payload,hc.nextId⟩
  rw [source_equation]
  cases ins with
  | true =>
    cases hx : state.index p v with
    | some h =>
      simp only [program,meaning_charge,meaning_bind,hi,hx,meaning,computed]
      exact ⟨hm,rfl,hc,by change 256≤4096;decide,by change 1≤6;decide⟩
    | none =>
      let out := appendNative (native state) (state.nodes.heads p) v
      have hs := append_native_safe bits (native state) (state.nodes.heads p) v hnc (hc.head p hp) hv hnext
      have hsize : state.counts p+1<2^bits := by have h := count_le_next state rows hl p;omega
      have hval : PaperRowPointerDomain.Pointer bits (some state.nextId) := by intro n he;cases he;exact hc.nextId
      let d := meaning (metadata width bits p v (some state.nextId) out.value.2 (state.counts p+1)) c3 records
      have hd := metadata_correct bits p v (some state.nextId) out.value.2 (state.counts p+1) records state c3 hm hw hp hv hval hs.2.1 hsize
      have hclosed := install_closed bits state p v (some state.nextId) out.value.2 (state.counts p+1) out.value.1 hc hs.1 hval hs.2.1 hsize
      have hview : meaning (program width bits true p v (native state)) c records=
          ⟨out.value.1,d.records,d.cursor,64+(64+(64+(d.words+64+out.words)))+128,1+(1+(1+d.calls))⟩ := by
        simp only [program,meaning_charge,meaning_bind,hi,hx,hh,hn,meaning]
        rfl
      rw [hview]
      simp only [computed,hx]
      refine ⟨⟨hd.1.index,hd.1.head,hd.1.count⟩,rfl,hclosed,?_,?_⟩
      · have hm' : d.words=192 := hd.2.1
        have hb : out.words≤512 := hs.2.2
        change 64+(64+(64+(d.words+64+out.words)))+128≤4096
        omega
      · have hm' : d.calls=3 := hd.2.2
        change 1+(1+(1+d.calls))≤6
        omega
  | false =>
    cases hx : state.index p v with
    | none =>
      simp only [program,meaning_charge,meaning_bind,hi,hx,meaning,computed]
      exact ⟨hm,rfl,hc,by change 256≤4096;decide,by change 1≤6;decide⟩
    | some h =>
      let out := eraseNative (native state) (state.nodes.heads p) h
      have hhandle : h<2^bits := hc.index p v hp hv h hx
      have hs := erase_native_safe bits (native state) (state.nodes.heads p) h hnc (hc.head p hp) hhandle
      have hsize : state.counts p-1<2^bits := by have h := hc.count p hp;omega
      have hval : PaperRowPointerDomain.Pointer bits none := by intro n he;cases he
      let d := meaning (metadata width bits p v none out.value.2 (state.counts p-1)) c3 records
      have hd := metadata_correct bits p v none out.value.2 (state.counts p-1) records state c3 hm hw hp hv hval hs.2.1 hsize
      have hclosed := install_closed bits state p v none out.value.2 (state.counts p-1) out.value.1 hc hs.1 hval hs.2.1 hsize
      have hview : meaning (program width bits false p v (native state)) c records=
          ⟨out.value.1,d.records,d.cursor,64+(64+(64+(d.words+64+out.words)))+128,1+(1+(1+d.calls))⟩ := by
        simp only [program,meaning_charge,meaning_bind,hi,hx,hh,hn,meaning]
        rfl
      rw [hview]
      simp only [computed,hx]
      refine ⟨⟨hd.1.index,hd.1.head,hd.1.count⟩,rfl,hclosed,?_,?_⟩
      · have hm' : d.words=192 := hd.2.1
        have hb : out.words≤512 := hs.2.2
        change 64+(64+(64+(d.words+64+out.words)))+128≤4096
        omega
      · have hm' : d.calls=3 := hd.2.2
        change 1+(1+(1+d.calls))≤6
        omega

def transfer (width bits : Nat) (appendFirst : Bool) (p q v : Nat) (side : Native) : Program width Native :=
  if appendFirst then charge 64 (bind (program width bits true q v side) (fun next => program width bits false p v next))
  else charge 64 (bind (program width bits false p v side) (fun next => program width bits true q v next))

def transferSource (appendFirst : Bool) (state : CircularIndex.State Nat Nat) (p q v : Nat) :=
  if appendFirst then PaperChildIndex.appendErase state p q v else PaperChildIndex.eraseAppend state p q v

theorem transfer_correct {width : Nat} (bits : Nat) (appendFirst : Bool) (p q v : Nat) (records : List Entry)
    (state : CircularIndex.State Nat Nat) (rows : Nat → List Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hl : CircularIndex.Model state rows)
    (hw : 2*bits+2≤width) (hp : p<2^bits) (hq : q<2^bits) (hv : v<2^bits) (hnext : state.nextId+2<2^bits) :
    let view := meaning (transfer width bits appendFirst p q v (native state)) c records
    let out := (transferSource appendFirst state p q v).value
    Rep bits view.records out ∧ view.answer=native out ∧ Closed bits out ∧ view.words≤8256 ∧ view.calls≤12 := by
  cases appendFirst with
  | true =>
    let first := source true state q v
    let a := meaning (program width bits true q v (native state)) c records
    have ha := correct bits true q v records state rows c hm hc hl hw hq hv (by omega)
    obtain ⟨nextRows,hnextRows⟩ := source_model true state rows hl q v
    have hfront : first.value.nextId+1<2^bits := by
      have h : first.value.nextId≤state.nextId+1 := source_counter true state q v
      omega
    have hb := correct bits false p v a.records first.value nextRows a.cursor ha.represented ha.closed hnextRows hw hp hv hfront
    simp only [transfer,ite_true,meaning_charge,meaning_bind]
    rw [ha.native]
    refine ⟨hb.represented,hb.native,hb.closed,?_,?_⟩
    · change a.words+(meaning (program width bits false p v (native first.value)) a.cursor a.records).words+64≤8256
      have h1 : a.words≤4096 := ha.words
      have h2 := hb.words
      omega
    · change a.calls+(meaning (program width bits false p v (native first.value)) a.cursor a.records).calls≤12
      have h1 : a.calls≤6 := ha.calls
      have h2 := hb.calls
      omega
  | false =>
    let first := source false state p v
    let a := meaning (program width bits false p v (native state)) c records
    have ha := correct bits false p v records state rows c hm hc hl hw hp hv (by omega)
    obtain ⟨nextRows,hnextRows⟩ := source_model false state rows hl p v
    have hfront : first.value.nextId+1<2^bits := by
      have h : first.value.nextId≤state.nextId+1 := source_counter false state p v
      omega
    have hb := correct bits true q v a.records first.value nextRows a.cursor ha.represented ha.closed hnextRows hw hq hv hfront
    simp only [transfer,Bool.false_eq_true,ite_false,meaning_charge,meaning_bind]
    rw [ha.native]
    refine ⟨hb.represented,hb.native,hb.closed,?_,?_⟩
    · change a.words+(meaning (program width bits true q v (native first.value)) a.cursor a.records).words+64≤8256
      have h1 : a.words≤4096 := ha.words
      have h2 := hb.words
      omega
    · change a.calls+(meaning (program width bits true q v (native first.value)) a.cursor a.records).calls≤12
      have h1 : a.calls≤6 := ha.calls
      have h2 := hb.calls
      omega

end DynamicLexBFS.PaperRowWordProgram
