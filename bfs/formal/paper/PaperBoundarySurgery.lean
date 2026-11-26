module
public import PaperBoundarySplice

@[expose] public section

/-! S03.maintenance, LEX:lem:correction/LEX:thm:complexity: the four real
list edits, actual reclamation at the target and optional recorded fork.
There is no supplied corrected state or cheap subtree-clear contract. -/
namespace DynamicLexBFS.PaperBoundarySurgery
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def fork (state : CollapseView.State α) (target source : Nat) (pivot : α) (time : Nat) :
    Result (CollapseView.State α) :=
  let out := PaperRecordingStep.fork (CollapseView.certificate state) target (.hit pivot) time
    (.cell state.nextSlot) (.cell source)
  ⟨⟨⟨out.value.heap,CertificateCellMap.hitMap state.stores.cell source state.nextSlot state.nextNode,
        state.stores.done⟩,out.value.next,state.nextSlot+1⟩,out.words+64,out.requests+2⟩

omit [DecidableEq α] in
theorem fork_refines (state : CollapseView.State α) (target source : Nat) (pivot : α) (time : Nat) :
    (fork state target source pivot time).value=(BoundaryFork.fork state target source pivot time).1 ∧
      units (fork state target source pivot time) ≤ 512 := by
  have h := PaperRecordingStep.fork_refines (CollapseView.certificate state) target (.hit pivot) time
    (.cell state.nextSlot) (.cell source)
  refine ⟨by simp only [fork,BoundaryFork.fork,h.1],?_⟩
  simp only [fork,units]
  simp only [units] at h
  omega

omit [DecidableEq α] in
theorem row_length (slot : Nat) (C : List α) : (BoundaryLocal.row slot C).length ≤ 1 := by
  by_cases hc : C=[]
  · simp only [BoundaryLocal.row,ite_eq_left hc,List.length_nil]; omega
  · simp only [BoundaryLocal.row,ite_eq_right hc,List.length_cons,List.length_nil]; omega

def surgery (state : CollapseView.State α) (target : Nat) (ins : Bool) (pivot y : α)
    (time : Nat) (event : MemberLists.CellEvent α) :
    Result (CollapseView.State α × List (Nat × List α)) :=
  let held := PaperBoundaryRows.edit ins y event
  let cleared := PaperReclaim.viewCollapse state target
  match held.value with
  | .unsplit C => ⟨(cleared.value,BoundaryLocal.row state.nextSlot C),held.words+cleared.words+128,
      held.requests+cleared.requests⟩
  | .split H M =>
    let recorded := fork cleared.value target state.nextSlot pivot time
    let rows := PaperBoundaryRows.append (BoundaryLocal.row cleared.value.nextSlot H)
      (BoundaryLocal.row state.nextSlot M)
    ⟨(recorded.value,rows.value),held.words+cleared.words+recorded.words+rows.words+128,
      held.requests+cleared.requests+recorded.requests+rows.requests⟩

theorem surgery_refines (state : CollapseView.State α) (target : Nat) (ins : Bool) (pivot y : α)
    (time : Nat) (event : MemberLists.CellEvent α) :
    (surgery state target ins pivot y time event).value=
      ((BoundaryLocal.surgery state target ins pivot y time event).state,
       (BoundaryLocal.surgery state target ins pivot y time event).rows) ∧
    units (surgery state target ins pivot y time event) ≤
      4096*((BoundaryLocal.surgery state target ins pivot y time event).charge+1) := by
  have he := PaperBoundaryRows.edit_refines ins y event
  have hc := PaperReclaim.view_refines state target
  cases hv : (BoundaryLists.edit ins y event).1 with
  | unsplit C =>
    refine ⟨?_,?_⟩
    · simp only [surgery,he.1,hv,hc.1,BoundaryLocal.surgery]
    · simp only [surgery,he.1,hv,BoundaryLocal.surgery,units]
      simp only [units] at he hc
      omega
  | split H M =>
    have hf := fork_refines (CollapseView.collapse state target).1 target state.nextSlot pivot time
    have ha := PaperBoundaryRows.append_refines
      (BoundaryLocal.row (CollapseView.collapse state target).1.nextSlot H) (BoundaryLocal.row state.nextSlot M)
    have hl := row_length (CollapseView.collapse state target).1.nextSlot H
    have hb := (BoundaryLists.append_correct_cost
      (BoundaryLocal.row (CollapseView.collapse state target).1.nextSlot H) (BoundaryLocal.row state.nextSlot M)).2
    refine ⟨?_,?_⟩
    · simp only [surgery,he.1,hv,hc.1,hf.1,ha.1,BoundaryLocal.surgery,
        (BoundaryLists.append_correct_cost _ _).1]
    · simp only [surgery,he.1,hv,hc.1,BoundaryLocal.surgery,units]
      simp only [units] at he hc hf ha
      omega

end DynamicLexBFS.PaperBoundarySurgery
