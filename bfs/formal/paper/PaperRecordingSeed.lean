module
public import PaperRecordingStep

@[expose] public section

/-! Actual root-isolating initialization and named member seeding. Costs pay
for the erase scan and every seeded vertex/row. Empty extensional maps denote
empty/default dictionaries, not an initialization scan over the universe. -/
namespace DynamicLexBFS.PaperRecordingSeed
open History CertificateHeap PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def erase (y : α) : List α → Result (List α)
  | [] => ⟨[],64,0⟩
  | v::vs =>
      if v=y then ⟨vs,64,0⟩ else
        let out := erase y vs
        ⟨v::out.value,out.words+64,out.requests⟩

theorem erase_refines (y : α) (V : List α) :
    (erase y V).value=(BoundaryLists.erase y V).1 ∧ units (erase y V) ≤ 128*V.length+64 ∧
      (erase y V).value.length ≤ V.length := by
  induction V with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide,Nat.le_refl _⟩
  | cons v vs ih =>
    by_cases he : v=y
    · refine ⟨?_,?_,?_⟩
      · simp only [erase,BoundaryLists.erase,ite_eq_left he]
      · simp only [erase,ite_eq_left he,units,List.length_cons]; omega
      · simp only [erase,ite_eq_left he,List.length_cons]; omega
    · refine ⟨?_,?_,?_⟩
      · simp only [erase,BoundaryLists.erase,ite_eq_right he,ih.1]
      · simp only [erase,ite_eq_right he,units,List.length_cons]
        simp only [units] at ih
        omega
      · simp only [erase,ite_eq_right he,List.length_cons]
        omega

def view (r : α) (C : List α) : Result (BoundaryLocal.Output α) :=
  if C=[] then ⟨⟨InitialView.singleView,[(1,[r])],6⟩,128,2⟩ else
    let made := PaperRecordingStep.fork (CertificateRecord.initial (α := α) 1) 1 .root 0 (.cell 2) (.cell 1)
    ⟨⟨⟨⟨made.value.heap,CertificateCellMap.hitMap (CertificateCellMap.initial 1) 1 2 2,
        fun _ => none⟩,made.value.next,3⟩,[(2,[r]),(1,C)],18⟩,made.words+128,made.requests+4⟩

omit [DecidableEq α] in
theorem view_refines (r : α) (C : List α) :
    (view r C).value=InitialView.build r C ∧ units (view r C) ≤ 1024 := by
  by_cases hc : C=[]
  · exact ⟨by simp only [view,InitialView.build,ite_eq_left hc],
      by simp only [view,ite_eq_left hc,units]; omega⟩
  · have hf := PaperRecordingStep.fork_refines (CertificateRecord.initial (α := α) 1) 1 .root 0 (.cell 2) (.cell 1)
    have hcost : (CertificateRecord.fork (CertificateRecord.initial (α := α) 1) 1 .root 0 (.cell 2) (.cell 1)).2=7 := rfl
    refine ⟨?_,?_⟩
    · simp only [view,InitialView.build,ite_eq_right hc,hf.1,hcost]
    · simp only [view,ite_eq_right hc,units]
      simp only [units] at hf
      omega

def seedRows : List (Nat × List α) → IndexedRefinement.State α → Result (IndexedRefinement.State α)
  | [],state => ⟨state,64,0⟩
  | (i,C)::rest,state =>
      let first := PaperRecordingCells.appendCell state i C
      let tail := seedRows rest first.value
      ⟨tail.value,first.words+tail.words+64,first.requests+tail.requests⟩

theorem seedRows_refines (rows : List (Nat × List α)) (state : IndexedRefinement.State α) :
    (seedRows rows state).value=(NamedSeed.append rows state).1 ∧
      units (seedRows rows state) ≤ 1024*(rows.length+PaperRecordingStep.rowMass rows+1) := by
  induction rows generalizing state with
  | nil => exact ⟨rfl,by change 64 ≤ 1024; decide⟩
  | cons row rows ih =>
    rcases row with ⟨i,C⟩
    have hf := PaperRecordingCells.append_refines state i C
    have ht := ih (IndexedSeed.appendCell state i C).1
    refine ⟨?_,?_⟩
    · simp only [seedRows,hf.1,ht.1,NamedSeed.append]
    · simp only [seedRows,hf.1,units,List.length_cons,PaperRecordingStep.rowMass,List.map_cons,List.sum_cons]
      simp only [units,PaperRecordingStep.rowMass] at hf ht
      omega

omit [DecidableEq α] in
theorem view_rows (r : α) (C : List α) :
    (InitialView.build r C).rows.length+PaperRecordingStep.rowMass (InitialView.build r C).rows ≤ C.length+3 := by
  by_cases hc : C=[]
  · simp only [InitialView.build,ite_eq_left hc,PaperRecordingStep.rowMass,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    omega
  · simp only [InitialView.build,ite_eq_right hc,PaperRecordingStep.rowMass,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    omega

def create (r : α) (V : List α) : Result (CertificateMachine.State α × CertificateLeafMap.Map α) :=
  let residue := erase r V
  let header := view r residue.value
  let seeded := seedRows header.value.rows IndexedSeed.empty
  ⟨(CollapseView.join header.value.state seeded.value,header.value.state.stores.done),
    residue.words+header.words+seeded.words+128,residue.requests+header.requests+seeded.requests⟩

theorem create_refines (r : α) (V : List α) :
    (create r V).value=((InitialState.create r V).state,(InitialState.create r V).done) ∧
      units (create r V) ≤ 8192*(V.length+1) := by
  have he := erase_refines r V
  have hv := view_refines r (BoundaryLists.erase r V).1
  have hs := seedRows_refines (InitialView.build r (BoundaryLists.erase r V).1).rows IndexedSeed.empty
  have hr := view_rows r (BoundaryLists.erase r V).1
  have hl : (BoundaryLists.erase r V).1.length ≤ V.length := by rw [← he.1]; exact he.2.2
  refine ⟨?_,?_⟩
  · simp only [create,he.1,hv.1,hs.1,InitialState.create,BoundarySeed.seed]
  · simp only [create,he.1,hv.1,units]
    simp only [units] at he hv hs
    omega

end DynamicLexBFS.PaperRecordingSeed
