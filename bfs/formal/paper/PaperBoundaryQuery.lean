module
public import PaperPrepareMean
public import PaperBoundaryLocate

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D2, LEX:lem:correction and LEX:thm:complexity: boundary discovery
uses the existing cell-map and certificate-read primitives. Held-row searches
and payload reads use the already charged list procedures. No second storage
encoding, supplied target or uncharged certificate traversal is introduced. -/
namespace DynamicLexBFS.PaperBoundaryQuery
open History CertificateHeap PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind

structure Reads {α : Type} (records : List Entry) (view : View α)
    (answer : α) (words calls : Nat) : Prop where
  answer_eq : view.answer=answer
  records_eq : view.records=records
  words_le : view.words≤words
  calls_le : view.calls≤calls

def boundary (pivot time : Nat) : Option (Node Nat) → Bool
  | some ⟨_,_,.branch kind t _ _⟩ => decide (kind=.hit pivot ∧ t=time)
  | _ => false

def target (width bits pivot time slot : Nat) : Program width (Option Nat) :=
  charge 64 (bind (PaperCellMapWord.read width bits slot) (fun leaf =>
    match leaf with
    | none => .halt none 0
    | some leaf => bind (PaperCertificateWord.read width bits leaf) (fun node =>
      match node with
      | none => .halt none 0
      | some node => bind (PaperCertificateWord.read width bits node.parent) (fun parent =>
        .halt (if boundary pivot time parent then some node.parent else some leaf) 64))))

def event (width bits : Nat) (rows : List (Nat × List Nat)) (handle : Nat) :
    Program width (Option (MemberLists.CellEvent Nat)) :=
  charge 64 (bind (PaperCertificateWord.read width bits handle) (fun node =>
    match node with
    | none => .halt none 0
    | some node => match node.data with
      | .done _ _ => .halt none 0
      | .cell slot =>
        let row := PaperBoundaryRows.get slot rows
        .halt (some (.unsplit row.value)) row.words
      | .branch _ _ left right =>
        bind (PaperCertificateWord.read width bits left) (fun l =>
          bind (PaperCertificateWord.read width bits right) (fun r =>
            match l,r with
            | some ⟨_,_,.cell c⟩,some ⟨_,_,.cell d⟩ =>
              let hit := PaperBoundaryRows.get c rows
              let miss := PaperBoundaryRows.get d rows
              .halt (some (.split hit.value miss.value)) (hit.words+miss.words)
            | _,_ => .halt none 0))))

def slots (width bits handle : Nat) : Program width (List Nat) :=
  charge 64 (bind (PaperCertificateWord.read width bits handle) (fun node =>
    match node with
    | none => .halt [] 0
    | some node => match node.data with
      | .done _ _ => .halt [] 0
      | .cell c => .halt [c] 0
      | .branch _ _ left right =>
        bind (PaperCertificateWord.read width bits left) (fun l =>
          bind (PaperCertificateWord.read width bits right) (fun r =>
            match l,r with
            | some ⟨_,_,.cell c⟩,some ⟨_,_,.cell d⟩ => .halt [c,d] 0
            | _,_ => .halt [] 0))))

def locate (width bits : Nat) (rows : List (Nat × List Nat)) (pivot y time : Nat) :
    Program width (Option (Nat × MemberLists.CellEvent Nat)) :=
  let found := PaperBoundaryRows.seek y rows
  charge (found.words+64) (match found.value with
    | none => .halt none 0
    | some row => bind (target width bits pivot time row.1) (fun picked =>
      match picked with
      | none => .halt none 0
      | some handle => bind (event width bits rows handle) (fun e => .halt (e.map (fun e => (handle,e))) 64)))

def query (width bits : Nat) (rows : List (Nat × List Nat)) (pivot y time : Nat) :
    Program width (Option ((Nat × MemberLists.CellEvent Nat) × List Nat)) :=
  charge 64 (bind (locate width bits rows pivot y time) (fun found =>
    match found with
    | none => .halt none 0
    | some (handle,e) => bind (slots width bits handle) (fun oldSlots => .halt (some ((handle,e),oldSlots)) 64)))

def source (state : CollapseView.State Nat) (rows : List (Nat × List Nat)) (pivot y time : Nat) :=
  ((PaperBoundaryLocate.locate state rows pivot y time).value).map
    (fun pair => (pair,(PaperBoundaryLocate.slots state pair.1).value))

theorem row_get_words (slot : Nat) (rows : List (Nat × List Nat)) :
    (PaperBoundaryRows.get slot rows).words≤256*(rows.length+1) := by
  have h := (PaperBoundaryRows.get_refines slot rows).2
  have b := (BoundaryRows.get_correct_cost slot rows).2
  simp only [PaperVerifierMeter.units] at h
  omega

theorem row_seek_words (y : Nat) (rows : List (Nat × List Nat)) :
    (PaperBoundaryRows.seek y rows).words≤1024*((rows.map Prod.snd).flatten.length+rows.length+1) := by
  have h := (PaperBoundaryRows.seek_refines y rows).2
  have b := (BoundaryRows.seek_correct_cost y rows).2
  simp only [PaperVerifierMeter.units] at h
  omega

theorem target_correct {width : Nat} (bits pivot time slot : Nat) (state : CollapseView.State Nat)
    (records : List Entry) (c : Cursor) (hm : PaperCertificateWord.Rep bits records state.stores.heap)
    (hmap : PaperCellMapWord.Rep bits records state.stores.cell)
    (hc : PaperCertificateWord.Closed bits state.stores.heap) (hmclosed : PaperCellMapWord.Closed bits state.stores.cell)
    (hw : 2*bits+4≤width) (hsize : 7<2^bits) (hs : slot<2^bits) :
    Reads records (meaning (target width bits pivot time slot) c records)
      (PaperBoundaryLocate.target state pivot time slot).value 4096 15 ∧
    (∀ handle,(PaperBoundaryLocate.target state pivot time slot).value=some handle → handle<2^bits) := by
  have hmread := PaperCellMapWord.read_meaning (width:=width) bits slot records state.stores.cell c hmap (by omega) hsize hs
  rw [target,meaning_charge,meaning_bind,hmread]
  dsimp only
  cases hl : state.stores.cell slot with
  | none =>
    exact ⟨⟨by simp only [meaning,PaperBoundaryLocate.target,hl],rfl,by dsimp only [meaning];omega,by dsimp only [meaning];omega⟩,
      by intro handle he;simp only [PaperBoundaryLocate.target,hl] at he;cases he⟩
  | some leaf =>
    have hlbound := hmclosed slot leaf hs hl
    have hr := PaperCertificateWord.read_meaning (width:=width) bits leaf records state.stores.heap
      (PaperLinearPolicy.choose c records.length) hm (by omega) (by omega) hlbound
    rw [meaning_bind,hr]
    dsimp only
    cases hn : state.stores.heap leaf with
    | none =>
      exact ⟨⟨by simp only [meaning,PaperBoundaryLocate.target,hl,hn],rfl,by dsimp only [meaning];omega,by dsimp only [meaning];omega⟩,
        by intro handle he;simp only [PaperBoundaryLocate.target,hl,hn] at he;cases he⟩
    | some node =>
      have nb := hc leaf node hlbound hn
      have hp := PaperCertificateWord.read_meaning (width:=width) bits node.parent records state.stores.heap
        (PaperCertificateWord.advance 7 (PaperLinearPolicy.choose c records.length) records.length) hm (by omega) (by omega) nb.2.1
      rw [meaning_bind,hp]
      refine ⟨⟨?_,rfl,by dsimp only [meaning];omega,by dsimp only [meaning];omega⟩,?_⟩
      · have sameBoundary : boundary pivot time (state.stores.heap node.parent)=
            BoundaryParent.isBoundary state.stores.heap pivot time node.parent := by
          unfold boundary BoundaryParent.isBoundary
          cases state.stores.heap node.parent with
          | none => rfl
          | some parent =>
            rcases parent with ⟨pp,pb,pd⟩
            cases pd <;> simp
        simp only [meaning,PaperBoundaryLocate.target,hl,hn,sameBoundary]
      · intro handle he
        simp only [PaperBoundaryLocate.target,hl,hn] at he
        split at he
        · have same := Option.some.inj he
          exact same ▸ (show node.parent<2^bits from nb.2.1)
        · have same := Option.some.inj he
          exact same ▸ hlbound

end DynamicLexBFS.PaperBoundaryQuery
