module
public import PaperWholeSpaceMemberEdits

@[expose] public section

/-! The release-aware split uses the existing member transfer. These
proofs follow its owner replies and both pointer sequences. The same
invariant covers seeding and the member erase on a pop. -/
namespace DynamicLexBFS.PaperWholeSpaceMemberInventory
open PaperHashBuckets PaperHashChain PaperLinearCursor PaperWordStore PaperWordKeys
open PaperRequestProgram PaperWholeSpaceRequestStates PaperIndexedWordTransport
open PaperMemberWordModel PaperMemberWordLinks

theorem move_canonical {width : Nat} (bits : Nat) (vertices : List Nat) (records : List Entry)
    (heap : IndexedLinks.Heap Nat) (v pivot : Nat) (c : Cursor)
    (represented : PaperIndexedWordModel.Rep bits 1 none records heap)
    (closed : PaperIndexedWordModel.Closed bits heap) (hw : 2*bits+3≤width) (row : 1<2^bits)
    (hv : v<2^bits) (hp : pivot<2^bits) (av : Allowed vertices v) (ap : Allowed vertices pivot)
    (canonical : Canonical bits vertices records) :
    Throughout (Canonical bits vertices) (PaperIndexedWordCompose.moveBefore width bits 1 none v pivot) c records := by
  let first := PaperIndexedWordProgram.unlink width bits 1 none v
  let out := meaning first c records
  have cut := unlink_canonical bits vertices records heap v c represented closed hw row hv av canonical
  have hcut := PaperIndexedWordCompose.unlink_correct (width:=width) bits 1 none records heap v c represented closed hw row hv
  have insert := insert_canonical bits vertices out.records (PaperRecordingLinks.unlink heap v).value pivot v
    out.cursor hcut.1 hcut.2.1 hw row hp hv ap av (returned _ first c records cut)
  rw [PaperIndexedWordCompose.moveBefore,charge_iff,bind_iff]
  exact ⟨cut,insert⟩

theorem write_owner_canonical {width : Nat} (bits : Nat) (vertices : List Nat) (records : List Entry)
    (v : Nat) (value : Option Nat) (c : Cursor) (hw : 2*bits+3≤width) (row : 1<2^bits)
    (hv : Vertex bits v) (hval : ∀ n,value=some n → Cell bits n) (h : Canonical bits vertices records) :
    Throughout (Canonical bits vertices) (writeOwner width bits v value) c records := by
  refine ⟨h, frame_canonical bits vertices records _ ?_ h⟩
  rintro q ⟨back,address,bound,rfl⟩
  rw [ownerAction,edit_lookup records _ _ (owner_value_words bits value hw hval),
    owner_key_value bits v hw (vertex_bound bits v hv)]
  apply update_other
  intro equal
  have tags := (pack_injective bits _ 1 address 6 0 v row bound
    (Nat.two_pow_pos bits) (vertex_bound bits v hv) equal).1
  exact (by cases back <;> decide : PaperIndexedWordModel.tag back ≠ 6) tags

theorem edited_canonical {width : Nat} (bits : Nat) (vertices : List Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (op : PaperIndexedWordCost.Op) (a b v : Nat) (value : Option Nat)
    (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+3≤width) (row : 1<2^bits) (ha : a<2^bits) (hb : b<2^bits) (hv : Vertex bits v)
    (av : Allowed vertices a) (bv : Allowed vertices b) (hval : ∀ n,value=some n → Cell bits n)
    (admissible : op = .unlink ∨ op = .insert ∨ op = .move) (h : Canonical bits vertices records) :
    Throughout (Canonical bits vertices) (PaperMemberWordProgram.edited width bits op a b v value) c records := by
  let heap := transport encode decode state.links
  let edit := linksProgram width bits op a b
  have transition : Throughout (Canonical bits vertices) edit c records := by
    rcases admissible with rfl | rfl | rfl
    · exact unlink_canonical bits vertices records heap a c hm.links hc.links hw row ha av h
    · exact insert_canonical bits vertices records heap a b c hm.links hc.links hw row ha hb av bv h
    · exact move_canonical bits vertices records heap a b c hm.links hc.links hw row ha hb av bv h
  let out := meaning edit c records
  rw [PaperMemberWordProgram.edited,bind_iff]
  exact ⟨transition,write_owner_canonical bits vertices out.records v value out.cursor hw row hv hval
    (returned _ edit c records transition)⟩

theorem member_canonical {width : Nat} (bits : Nat) (vertices : List Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (op : PaperMemberWordProgram.Op) (v target : Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+3≤width) (row : 1<2^bits) (hv : Vertex bits v) (ht : Cell bits target)
    (registered : v ∈ vertices) (h : Canonical bits vertices records) :
    Throughout (Canonical bits vertices) (PaperMemberWordProgram.program width bits op v target) c records := by
  let c1 := PaperLinearPolicy.choose c records.length
  have av : Allowed vertices (vertexCode v) := Or.inr ⟨v,registered,rfl⟩
  have atarget : Allowed vertices (cellCode target) := Or.inl ⟨target,rfl⟩
  have hvtarget : ∀ n, some target=some n → Cell bits n := by
    intro n he
    exact (Option.some.inj he) ▸ ht
  rw [PaperMemberWordProgram.program,charge_iff,bind_iff,read_meaning bits v records state c hm hw hv]
  refine ⟨⟨h,h⟩,?_⟩
  change Throughout (Canonical bits vertices) (PaperMemberWordProgram.branch width bits op v target (state.owner v)) c1 records
  cases op with
  | move =>
    cases state.owner v with
    | none => exact h
    | some source =>
      by_cases same : source=target
      · simpa only [PaperMemberWordProgram.branch,ite_eq_left same,Throughout] using h
      · simpa only [PaperMemberWordProgram.branch,ite_eq_right same] using
          edited_canonical bits vertices records state .move (vertexCode v) (cellCode target) v (some target)
            c1 hm hc hw row hv ht hv av atarget hvtarget (Or.inr (Or.inr rfl)) h
  | erase =>
    cases state.owner v with
    | none => exact h
    | some _ =>
      exact edited_canonical bits vertices records state .unlink (vertexCode v) (vertexCode v) v none
        c1 hm hc hw row hv hv hv av av (by intro n he; cases he) (Or.inl rfl) h
  | insert =>
    cases state.owner v with
    | none =>
      exact edited_canonical bits vertices records state .insert (cellCode target) (vertexCode v) v (some target)
        c1 hm hc hw row ht hv hv atarget av hvtarget (Or.inr (Or.inl rfl)) h
    | some _ => exact h
  | prepend =>
    cases state.owner v with
    | none =>
      let a := IndexedCells.sentinel (α:=Nat) target
      have checked := next_meaning bits a records state c1 hm hw row ht
      change meaning (readNext width bits (cellCode target)) c1 records = _ at checked
      have allowable := read_canonical bits vertices records (transport encode decode state.links) false
        (cellCode target) hm.links ht atarget h
      change Allowed vertices (PaperIndexedWordModel.field (transport encode decode state.links) false (encode a)) at allowable
      rw [next_code state a] at allowable
      rw [PaperMemberWordProgram.branch,bind_iff,checked]
      exact ⟨⟨h,h⟩,edited_canonical bits vertices records state .insert (encode (state.links.next a)) (vertexCode v) v
        (some target) _ hm hc hw row (next_bound bits state a hc ht) hv hv allowable av hvtarget (Or.inr (Or.inl rfl)) h⟩
    | some _ => exact h

theorem batch_canonical {width : Nat} (bits : Nat) (vertices : List Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (inserting : Bool) (target : Nat) (vs : List Nat) (c : Cursor)
    (hm : Rep bits records state) (hc : Closed bits state) (hw : 2*bits+3≤width) (row : 1<2^bits)
    (domain : ∀ v ∈ vs, Vertex bits v) (ht : Cell bits target) (registered : vs ⊆ vertices)
    (h : Canonical bits vertices records) :
    Throughout (Canonical bits vertices) (PaperMemberWordLoops.batch width bits inserting target vs) c records := by
  induction vs generalizing records state c with
  | nil => exact h
  | cons v rest ih =>
    let op : PaperMemberWordProgram.Op := if inserting then .insert else .move
    let first := PaperMemberWordProgram.program width bits op v target
    let out := meaning first c records
    have head := member_canonical (width:=width) bits vertices records state op v target c hm hc hw row
      (domain v List.mem_cons_self) ht (registered List.mem_cons_self) h
    have result := PaperMemberWordCorrect.program_correct (width:=width) bits op v target records state c hm hc hw row
      (domain v List.mem_cons_self) ht
    have tail := ih out.records (PaperMemberWordProgram.source op state v target).value out.cursor
      result.represented result.closed (fun v hv => domain v (List.mem_cons_of_mem _ hv))
      (fun _ hv => registered (List.mem_cons_of_mem _ hv)) (returned _ first c records head)
    rw [PaperMemberWordLoops.batch,charge_iff,bind_iff]
    exact ⟨head,tail⟩

end DynamicLexBFS.PaperWholeSpaceMemberInventory
