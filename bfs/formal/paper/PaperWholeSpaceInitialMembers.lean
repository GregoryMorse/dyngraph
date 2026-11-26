module
public import PaperWholeSpaceInitialFields
public import PaperWholeSpaceSplitMember

@[expose] public section

/-! S04.space / LEX:complexity:certificate_space. The installed initial
certificate is seeded from the registered vertices. Its member columns
start canonical and remain canonical through each inserted row. -/
namespace DynamicLexBFS.PaperWholeSpaceInitialFields
open History PaperHashBuckets PaperWordKeys PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperWholeSpaceMemberInventory PaperWholeSpaceRequestStates PaperIndexedWordFrame

theorem append_members {width : Nat} (bits : Nat) (V vs : List Nat) (cell : Nat)
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records state) (hc : PaperOuterWordModel.Closed bits state)
    (hw : 2*bits+3≤width) (row : 1<2^bits) (ht : PaperMemberWordModel.Cell bits cell)
    (codes : ∀ v ∈ vs, PaperMemberWordModel.Vertex bits v) (registered : vs ⊆ V)
    (canonical : Canonical bits V records) :
    Canonical bits V (meaning (PaperOuterWordProgram.appendCell width bits cell vs) c records).records := by
  let batches := PaperMemberWordLoops.batch width bits true cell vs
  let a := meaning batches c records
  have out := batch_canonical (width:=width) bits V records state.members true cell vs c
    hm.members hc.members hw row codes ht registered canonical
  have rep := PaperMemberWordLoops.batch_correct (width:=width) bits true cell vs records state.members c
    hm.members hc.members hw row codes ht
  have outer := PaperOuterWordModel.outer_of_keeps bits records a.records state.outer hm.outer rep.outer
  let insert := PaperOuterWordModel.outerProgram width bits .insert 0 cell
  have preserves : Keeps (fun q => ∃ back a,a<2^bits ∧ q=pack bits (PaperIndexedWordModel.tag back) 1 a)
      a.records (meaning insert a.cursor a.records).records := by
    apply program_keeps bits 0 (some 0) .insert 0 cell a.records state.outer a.cursor _ outer hc.outer hw
      (Nat.two_pow_pos bits) (Nat.two_pow_pos bits) (PaperMemberWordModel.cell_bound bits cell ht)
    rintro dir a ha ⟨back,b,hb,eq⟩
    have same := (pack_injective bits _ 0 a _ 1 b (Nat.two_pow_pos bits) ha row hb eq).2.1
    omega
  have done := frame_canonical bits V a.records _ preserves (returned _ batches c records out)
  simpa only [PaperOuterWordProgram.appendCell,meaning_charge,meaning_bind] using done

theorem seed_members {width : Nat} (bits : Nat) (V : List Nat) (rows : List (Nat × List Nat))
    (records : List Entry) (state : CertificateMachine.State Nat) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records state.partition) (hc : PaperOuterWordModel.Closed bits state.partition)
    (hw : 2*bits+3≤width) (rowSmall : 1<2^bits)
    (codes : ∀ row ∈ rows, PaperMemberWordModel.Cell bits row.1 ∧
      ∀ v ∈ row.2, PaperMemberWordModel.Vertex bits v)
    (registered : ∀ row ∈ rows, row.2 ⊆ V) (canonical : Canonical bits V records) :
    Canonical bits V (meaning (PaperRecordingWordSeed.seedRows width bits rows) c records).records := by
  induction rows generalizing records state c with
  | nil => exact canonical
  | cons head rest ih =>
    obtain ⟨cell,vs⟩ := head
    have bounded := codes (cell,vs) List.mem_cons_self
    let a := meaning (PaperOuterWordProgram.appendCell width bits cell vs) c records
    let next := (PaperRecordingCells.appendCell state.partition cell vs).value
    have rep := PaperOuterWordProgram.append_correct bits cell vs records state.partition c hm hc hw rowSmall bounded.2 bounded.1
    have seed := append_members bits V vs cell records state.partition c hm hc hw rowSmall bounded.1 bounded.2
      (registered (cell,vs) List.mem_cons_self) canonical
    have tail := ih a.records (PaperMachineWord.withPart state next) a.cursor rep.represented rep.closed
      (fun row h => codes row (List.mem_cons_of_mem _ h))
      (fun row h => registered row (List.mem_cons_of_mem _ h)) seed
    simpa only [PaperRecordingWordSeed.seedRows,meaning_charge,meaning_bind] using tail

theorem create_members {width : Nat} (bits r : Nat) (V : List Nat) (c : Cursor)
    (hw : 2*bits+4≤width) (size : 7<2^bits) (root : r ∈ V)
    (domain : ∀ v ∈ V, PaperMemberWordModel.Vertex bits v) :
    Canonical bits V (meaning (PaperRecordingWordSeed.create width bits r V) c []).records := by
  let residue := (PaperRecordingSeed.erase r V).value
  let cut := PaperRecordingWordHeader.splitRoot residue
  let rows := PaperRecordingWordHeader.rows r residue
  let head := meaning (PaperRecordingWordHeader.program width bits cut) c []
  have rootModel := (PaperRecordingWordHeader.program_correct (width:=width) bits cut c hw size).1
  have frame := header_off_fields (width:=width) bits cut c hw size
  have canon := frame_canonical bits V [] head.records (by
    rintro q ⟨back,address,bounded,rfl⟩
    exact frame _ (PaperWholeSpaceSplitMember.member_off_fields bits size back address bounded))
    (PaperWholeSpaceMemberInventory.empty bits V)
  have remove : residue ⊆ V := fun v h => PaperRecordingWordSeed.erase_mem r V v h
  have rowDomain := PaperRecordingWordSeed.rows_bounded bits r residue size (domain r root) (fun v h => domain v (remove h))
  have all : ∀ row ∈ rows, row.2 ⊆ V := by
    intro row h
    by_cases empty : residue=[]
    · simp only [rows,PaperRecordingWordHeader.rows,ite_eq_left empty,List.mem_singleton] at h
      subst row
      intro v found
      rw [List.mem_singleton.mp found]
      exact root
    · simp only [rows,PaperRecordingWordHeader.rows,ite_eq_right empty,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with eq | eq
      · subst row
        intro v found
        rw [List.mem_singleton.mp found]
        exact root
      · subst row
        exact remove
  have result := seed_members (width:=width) bits V rows head.records (PaperRecordingWordHeader.state cut) head.cursor
    rootModel.represented.partition rootModel.closed.partition (by omega) (by omega) rowDomain all canon
  simp only [PaperRecordingWordSeed.create,meaning_charge,meaning_bind,meaning]
  exact result

end DynamicLexBFS.PaperWholeSpaceInitialFields
