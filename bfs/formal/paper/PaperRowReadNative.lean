module
public import PaperRowWordMean
public import PaperGraphRead

@[expose] public section

namespace DynamicLexBFS.PaperRowReadNative
open PaperVerifierMeter PaperRowWordModel PaperRowPointerDomain

def next (side : Native) : Option Nat → Option Nat := (CircularStore.lift side.heap).next
def addresses : Option Nat → List Nat | none => [] | some h => [h]

/-! Logical load-address observer. The runtime does not build this list. -/
def touched (side : Native) (stop : Option Nat) : Nat → Option Nat → List Nat
  | 0,_ => []
  | fuel+1,start =>
    if next side start=stop then addresses start
    else addresses start++touched side stop fuel (next side start)

theorem read_domain (bits : Nat) (side : Native) (stop : Option Nat) (fuel : Nat) (start : Option Nat)
    (hh : PaperRowPointerDomain.Heap bits side.heap) (hs : Pointer bits start) (_ht : Pointer bits stop) :
    (∀ h,h∈touched side stop fuel start → h<2^bits) ∧
      ∀ value,value∈(PaperActiveRead.read (next side) stop fuel start).value → Pointer bits value := by
  induction fuel generalizing start with
  | zero =>
    refine ⟨?_,?_⟩
    · intro h he;cases he
    · intro value he;cases he
  | succ fuel ih =>
    have hnext : Pointer bits (next side start) := by
      cases start with
      | none => intro n he;cases he
      | some h => exact hh.next h (hs h rfl)
    have hhere : ∀ h,h∈addresses start → h<2^bits := by
      intro h he
      cases start with
      | none => cases he
      | some k =>
        have heq : h=k := List.mem_singleton.mp he
        rw [heq];exact hs k rfl
    by_cases he : next side start=stop
    · simp only [touched,PaperActiveRead.read,ite_eq_left he]
      exact ⟨hhere,by intro value hv;cases hv⟩
    · have ht := ih (next side start) hnext
      simp only [touched,PaperActiveRead.read,ite_eq_right he]
      refine ⟨?_,?_⟩
      · intro h hi
        rcases List.mem_append.mp hi with h | h
        · exact hhere _ h
        · exact ht.1 _ h
      · intro value hv
        rcases List.mem_cons.mp hv with h | h
        · rw [h];exact hnext
        · exact ht.2 value h

def payloads (side : Native) : List Nat → Result (List Nat)
  | [] => ⟨[],64,0⟩
  | h::hs =>
    let tail := payloads side hs
    ⟨match side.payload h with | none => tail.value | some v => v::tail.value,tail.words+64,tail.requests⟩

theorem payloads_spec (side : Native) (hs : List Nat) :
    (payloads side hs).value=hs.filterMap side.payload ∧
      (payloads side hs).words=64*(hs.length+1) ∧ (payloads side hs).requests=0 := by
  induction hs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons h hs ih =>
    refine ⟨?_,?_,ih.2.2⟩
    · cases hv : side.payload h <;> simp only [payloads,List.filterMap_cons,hv,ih.1]
    · change (payloads side hs).words+64=64*((h::hs).length+1)
      have ht := ih.2.1
      simp only [List.length_cons]
      omega

theorem payloads_source (state : CircularIndex.State Nat Nat) (hs : List Nat) :
    payloads (native state) hs=PaperGraphRead.payloads state hs := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    change (⟨(match state.payload h with
      | none => (payloads (native state) hs).value
      | some v => v::(payloads (native state) hs).value),
      (payloads (native state) hs).words+64,(payloads (native state) hs).requests⟩ : Result (List Nat))=_
    rw [ih]
    cases hv : state.payload h <;> simp only [PaperGraphRead.payloads,hv]

def handles (side : Native) (head : Option Nat) (size : Nat) : Result (List Nat) :=
  match head with
  | none => ⟨[],64,0⟩
  | some h =>
    let linked := PaperActiveRead.read (next side) (some h) (size+1) (some h)
    let out := PaperActiveRead.options linked.value
    ⟨h::out.value,linked.words+64*linked.requests+out.words+128,0⟩

theorem handles_source (state : CircularIndex.State Nat Nat) (p : Nat) :
    let out := handles (native state) (state.nodes.heads p) (state.counts p)
    out.value=(PaperGraphRead.handles state p).value ∧ out.words≤64*units (PaperGraphRead.handles state p) ∧ out.requests=0 := by
  cases hh : state.nodes.heads p with
  | none =>
    simp only [handles,PaperGraphRead.handles,hh,units]
    exact ⟨True.intro,by change 64≤64*65;decide,True.intro⟩
  | some h =>
    refine ⟨?_,?_,?_⟩
    · simp only [handles,PaperGraphRead.handles,hh,next,native]
    · simp only [handles,PaperGraphRead.handles,hh,next,native,units]
      omega
    · simp only [handles]

def row (side : Native) (head : Option Nat) (size : Nat) : Result (List Nat) :=
  let hs := handles side head size
  let out := payloads side hs.value
  ⟨out.value,hs.words+out.words+64,0⟩

theorem row_source (state : CircularIndex.State Nat Nat) (p : Nat) :
    let out := row (native state) (state.nodes.heads p) (state.counts p)
    out.value=(PaperGraphRead.row state p).value ∧ out.words≤64*units (PaperGraphRead.row state p) ∧ out.requests=0 := by
  have hh := handles_source state p
  refine ⟨?_,?_,rfl⟩
  · simp only [row,PaperGraphRead.row,hh.1,payloads_source]
  · change (handles (native state) (state.nodes.heads p) (state.counts p)).words+
      (payloads (native state) (handles (native state) (state.nodes.heads p) (state.counts p)).value).words+64≤_
    rw [hh.1,payloads_source]
    simp only [PaperGraphRead.row,units]
    have hb := hh.2.1
    simp only [units] at hb
    omega

theorem row_correct (state : CircularIndex.State Nat Nat) (rows : Nat → List Nat)
    (hm : CircularIndex.Model state rows) (p : Nat) :
    let out := row (native state) (state.nodes.heads p) (state.counts p)
    out.value=CircularIndexValues.values state rows p ∧
      out.words≤524288*((CircularIndexValues.values state rows p).length+1) ∧ out.requests=0 := by
  have hs := row_source state p
  have ht := PaperGraphRead.row_correct_bound state rows hm p
  have hb := Nat.mul_le_mul_left 64 ht.2
  exact ⟨hs.1.trans ht.1,by omega,hs.2.2⟩

theorem row_domains (bits : Nat) (state : CircularIndex.State Nat Nat) (rows : Nat → List Nat)
    (hm : CircularIndex.Model state rows) (hc : PaperRowWordModel.Closed bits state) (p : Nat) (hp : p<2^bits) :
    (∀ h,h∈(match state.nodes.heads p with
      | none => [] | some h => touched (native state) (some h) (state.counts p+1) (some h)) → h<2^bits) ∧
    (∀ h,h∈(handles (native state) (state.nodes.heads p) (state.counts p)).value → h<2^bits) ∧
    (∀ v,v∈(row (native state) (state.nodes.heads p) (state.counts p)).value → v<2^bits) := by
  have hs := handles_source state p
  have hh := PaperGraphRead.handles_correct state rows hm p
  have hr := (row_correct state rows hm p).1
  refine ⟨?_,?_,?_⟩
  · cases he : state.nodes.heads p with
    | none => intro h hi;cases hi
    | some h =>
      have hb : Pointer bits (some h) := by rw [←he];exact hc.head p hp
      exact (read_domain bits (native state) (some h) (state.counts p+1) (some h) hc.heap hb hb).1
  · intro h hi
    rw [hs.1,hh.1] at hi
    exact Nat.lt_trans (hm.bounded p h hi) hc.nextId
  · intro v hv
    rw [hr] at hv
    obtain ⟨h,hi,he⟩ := List.mem_filterMap.mp hv
    exact hc.payload h v (Nat.lt_trans (hm.bounded p h hi) hc.nextId) he

theorem fuel_word {width : Nat} (bits : Nat) (state : CircularIndex.State Nat Nat) (p : Nat)
    (hc : PaperRowWordModel.Closed bits state) (hp : p<2^bits) (hw : 2*bits+2≤width) : state.counts p+1<2^width := by
  have hpower := Nat.pow_le_pow_right (by decide : 1≤2) (by omega : bits+1≤width)
  have hpositive := Nat.two_pow_pos bits
  have hcount := hc.count p hp
  simp only [Nat.pow_succ] at hpower
  omega

end DynamicLexBFS.PaperRowReadNative
