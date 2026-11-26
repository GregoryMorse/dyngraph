module
public import PaperWholeSpaceInstalledDomain
public import PaperWholeSpaceDrainMembers
public import PaperWholeSpaceInitialFields

@[expose] public section

/-! LEX:lem:correction and S04.space. Drain and reseed preserve both
scratch regions. The drained partition consumes the next actual reply,
including the early stop when the list is empty. -/
namespace DynamicLexBFS.PaperWholeSpaceScratch
open PaperHashBuckets PaperLinearCursor PaperRequestProgram PaperRequestBind PaperIndexedWordFrame
open PaperWholeSpaceOuterCallers

theorem drain_with_domains {width : Nat} (bits : Nat) (budget order : List Nat) (cells : Nat → List Nat)
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (owned : Owns bits records state order) (valid : IndexedRefinement.Valid state cells order)
    (hw : 2*bits+3≤width) (row : 1<2^bits) :
    Frame bits records (meaning (PaperWholeSpaceOuterDrain.program width bits budget) c records).records
    ∧ PaperWholeSpaceEntry.CertificateFrame bits records (meaning (PaperWholeSpaceOuterDrain.program width bits budget) c records).records := by
  induction budget generalizing order cells records state c with
  | nil => exact ⟨keeps_refl _ _,keeps_refl _ _⟩
  | cons entry rest ih =>
    let first := meaning (PaperWholeSpaceOuterCallers.pop width bits) c records
    have frame := released_pop_frame bits records state c owned.represented owned.closed owned.cells hw row
    have dom := PaperWholeSpaceEntry.partition_pop_domain (width:=width) bits records state c
      owned.represented owned.closed owned.cells hw row
    simp only [PaperWholeSpaceOuterDrain.program,meaning_charge,meaning_bind]
    cases order with
    | nil =>
      have peek : (PaperRecordingFront.peek state).value=none :=
        (PaperRecordingFront.peek_refines state).1.trans
          (congrArg Prod.fst (IndexedFront.peek_empty state cells valid))
      have raw : (PaperRecordingFront.pop state).value=(none,state) := by simp only [PaperRecordingFront.pop,peek]
      have checked := pop_correct bits records state [] c owned hw row
      have answer : first.answer=none := checked.1.trans (congrArg Prod.fst raw)
      rw [show (meaning (PaperWholeSpaceOuterCallers.pop width bits) c records).answer=none from answer]
      exact ⟨frame,dom⟩
    | cons cell tail =>
      have live := (valid.live cell).mpr List.mem_cons_self
      cases values : cells cell with
      | nil => exact (live values).elim
      | cons v vs =>
        let next := releasedState (PaperRecordingFront.pop state).value.2 (dropped state)
        let nextCells := IndexedOwners.eraseMembers cells cell v
        let nextOrder := IndexedFront.afterOrder cell tail vs
        have checked := pop_front_valid bits cell v tail vs cells records state c owned valid values hw row
        have out := ih nextOrder nextCells first.records next first.cursor checked.2.1 checked.2.2
        have answer : first.answer=some v := checked.1
        rw [show (meaning (PaperWholeSpaceOuterCallers.pop width bits) c records).answer=some v from answer]
        exact ⟨keeps_trans _ records first.records _ frame out.1,
          keeps_trans _ records first.records _ dom out.2⟩

theorem drain_frame {width : Nat} (bits : Nat) (budget order : List Nat) (cells : Nat → List Nat)
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (owned : Owns bits records state order) (valid : IndexedRefinement.Valid state cells order)
    (hw : 2*bits+3≤width) (row : 1<2^bits) :
    Frame bits records (meaning (PaperWholeSpaceOuterDrain.program width bits budget) c records).records := by
  exact (drain_with_domains (width:=width) bits budget order cells records state c owned valid hw row).1

theorem seed_frame {width : Nat} (bits : Nat) (rows : List (Nat × List Nat))
    (records : List Entry) (state : IndexedRefinement.State Nat) (c : Cursor)
    (hm : PaperOuterWordModel.Rep bits records state) (hc : PaperOuterWordModel.Closed bits state)
    (hw : 2*bits+3≤width) (size : 1<2^bits)
    (codes : ∀ row ∈ rows, PaperMemberWordModel.Cell bits row.1 ∧
      ∀ v ∈ row.2, PaperMemberWordModel.Vertex bits v) :
    Frame bits records (meaning (PaperRecordingWordSeed.seedRows width bits rows) c records).records := by
  induction rows generalizing records state c with
  | nil => exact keeps_refl _ _
  | cons row rows ih =>
    obtain ⟨cell,vertices⟩ := row
    have bounds := codes (cell,vertices) List.mem_cons_self
    let first := meaning (PaperOuterWordProgram.appendCell width bits cell vertices) c records
    let next := (PaperRecordingCells.appendCell state cell vertices).value
    have checked := PaperOuterWordProgram.append_correct bits cell vertices records state c hm hc hw size bounds.2 bounds.1
    have kept := append_frame bits cell vertices records state c hm hc hw size bounds.2 bounds.1
    have rest := ih first.records next first.cursor checked.represented checked.closed
      (fun q hq => codes q (List.mem_cons_of_mem _ hq))
    simp only [PaperRecordingWordSeed.seedRows,meaning_charge,meaning_bind]
    exact keeps_trans _ records first.records _ kept rest

end DynamicLexBFS.PaperWholeSpaceScratch
