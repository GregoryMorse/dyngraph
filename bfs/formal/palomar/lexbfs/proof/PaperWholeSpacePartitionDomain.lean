module
public import PaperWholeSpaceCertificateEdits
public import PaperWholeSpacePartitionFrame
public import PaperOuterWordProgram

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. The actual member program's
owner and next-link replies select the link operation. The same protected
key predicate applies to append, member transfer and release clients. -/
namespace DynamicLexBFS.PaperWholeSpaceEntry
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperIndexedWordFrame PaperIndexedWordTransport
open PaperMemberWordModel PaperMemberWordLinks PaperMemberWordProgram

theorem member_branch_domain {width : Nat} (bits : Nat) (op : Op) (v target : Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+3≤width) (row : 1<2^bits) (hv : Vertex bits v) (htarget : Cell bits target) :
    CertificateFrame bits records (meaning (branch width bits op v target (state.owner v)) c records).records := by
  have ht : ∀ n,some target=some n → Cell bits n := by intro n he;cases he;exact htarget
  cases op with
  | move =>
    cases ho : state.owner v with
    | none => exact keeps_refl _ _
    | some old =>
      by_cases same : old=target
      · simpa only [branch,ite_eq_left same,meaning] using certificate_frame_refl bits records
      · simpa only [branch,ite_eq_right same,vertexCode,cellCode] using
          member_domain bits .move (IndexedCells.member v) (IndexedCells.sentinel target) v (some target)
            records state c hm hc hw row hv htarget hv ht
  | erase =>
    cases ho : state.owner v with
    | none => exact keeps_refl _ _
    | some old =>
      simpa only [branch,vertexCode] using
        member_domain bits .unlink (IndexedCells.member v) (IndexedCells.member v) v none
          records state c hm hc hw row hv hv hv (by intro n he;cases he)
  | insert =>
    cases ho : state.owner v with
    | some old => exact keeps_refl _ _
    | none =>
      simpa only [branch,vertexCode,cellCode] using
        member_domain bits .insert (IndexedCells.sentinel target) (IndexedCells.member v) v (some target)
          records state c hm hc hw row htarget hv hv ht
  | prepend =>
    cases ho : state.owner v with
    | some old => exact keeps_refl _ _
    | none =>
      have hp := next_bound bits state (IndexedCells.sentinel (α:=Nat) target) hc htarget
      have out := member_domain bits .insert (state.links.next (IndexedCells.sentinel target)) (IndexedCells.member v)
        v (some target) records state (PaperLinearPolicy.choose c records.length) hm hc hw row hp hv hv ht
      simp only [branch,cellCode,meaning_bind]
      rw [next_meaning bits (IndexedCells.sentinel (α:=Nat) target) records state c hm hw row htarget]
      exact out

theorem member_program_domain {width : Nat} (bits : Nat) (op : Op) (v target : Nat) (records : List Entry)
    (state : IndexedCells.State Nat) (c : Cursor) (hm : Rep bits records state) (hc : Closed bits state)
    (hw : 2*bits+3≤width) (row : 1<2^bits) (hv : Vertex bits v) (htarget : Cell bits target) :
    CertificateFrame bits records (meaning (program width bits op v target) c records).records := by
  rw [program,meaning_charge,meaning_bind,read_meaning bits v records state c hm hw hv]
  exact member_branch_domain bits op v target records state _ hm hc hw row hv htarget

theorem member_batch_domain {width : Nat} (bits : Nat) (inserting : Bool) (target : Nat) (vertices : List Nat)
    (records : List Entry) (state : IndexedCells.State Nat) (c : Cursor) (hm : Rep bits records state)
    (hc : Closed bits state) (hw : 2*bits+3≤width) (row : 1<2^bits)
    (labels : ∀ v∈vertices, Vertex bits v) (htarget : Cell bits target) :
    CertificateFrame bits records (meaning (PaperMemberWordLoops.batch width bits inserting target vertices) c records).records := by
  induction vertices generalizing records state c with
  | nil => exact keeps_refl _ _
  | cons v rest ih =>
    let op : Op := if inserting then .insert else .move
    let first := meaning (program width bits op v target) c records
    have label := labels v List.mem_cons_self
    have checked := PaperMemberWordCorrect.program_correct (width:=width) bits op v target records state c
      hm hc hw row label htarget
    have front := member_program_domain (width:=width) bits op v target records state c hm hc hw row label htarget
    have later := ih first.records (source op state v target).value first.cursor checked.represented checked.closed
      (fun u mem => labels u (List.mem_cons_of_mem _ mem))
    simp only [PaperMemberWordLoops.batch,meaning_charge,meaning_bind]
    exact keeps_trans _ records first.records _ front later

theorem append_cell_domain {width : Nat} (bits target : Nat) (vertices : List Nat) (records : List Entry)
    (state : IndexedRefinement.State Nat) (c : Cursor) (hm : PaperOuterWordModel.Rep bits records state)
    (hc : PaperOuterWordModel.Closed bits state) (hw : 2*bits+3≤width) (row : 1<2^bits)
    (labels : ∀ v∈vertices, Vertex bits v) (htarget : Cell bits target) :
    CertificateFrame bits records (meaning (PaperOuterWordProgram.appendCell width bits target vertices) c records).records := by
  let first := meaning (PaperMemberWordLoops.batch width bits true target vertices) c records
  have front := member_batch_domain (width:=width) bits true target vertices records state.members c
    hm.members hc.members hw row labels htarget
  have checked := PaperOuterWordProgram.batch_correct (width:=width) bits true target vertices records state c
    hm hc hw row labels htarget
  have later := outer_domain bits 0 target .insert first.records state.outer first.cursor checked.represented.outer
    checked.closed.outer hw (Nat.two_pow_pos bits) (cell_bound bits target htarget)
  simp only [PaperOuterWordProgram.appendCell,meaning_charge,meaning_bind]
  exact keeps_trans _ records first.records _ front later

end DynamicLexBFS.PaperWholeSpaceEntry
