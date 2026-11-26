module
public import PaperReclaim
public import PaperRecordingFront
public import PaperLeafFinish

@[expose] public section

/-! S03.cost/maintenance, LEX:lem:fringe/LEX:thm:complexity: prepare real
leaf handles, drain the actual partition and collect actual cut rows.
These clients never enumerate a dictionary or build a ghost certificate. -/
namespace DynamicLexBFS.PaperCutPreparation
open PaperVerifierMeter
variable {α : Type}

def locate (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α) (v : α) :
    Result (Option Nat) :=
  ⟨match state.partition.members.owner v with
   | some source => state.cellNode source
   | none => done v,64,2⟩

theorem locate_refines (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α) (v : α) :
    (locate state done v).value=(CertificateLeafMap.locate state done v).1 ∧
      units (locate state done v) ≤ 128 := ⟨rfl,by change 66 ≤ 128; decide⟩

def leaves (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α) :
    List α → Result (List (α × Nat))
  | [] => ⟨[],64,0⟩
  | v::vs =>
    let found := locate state done v
    let rest := leaves state done vs
    ⟨(v,found.value.getD 0)::rest.value,found.words+rest.words+64,
      found.requests+rest.requests⟩

theorem leaves_refines (state : CertificateMachine.State α) (done : CertificateLeafMap.Map α)
    (input : List α) :
    (leaves state done input).value=(LeafInput.prepare state done input).1 ∧
      units (leaves state done input) ≤ 256*input.length+64 := by
  induction input with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons v vs ih =>
    have h := locate_refines state done v
    refine ⟨?_,?_⟩
    · simp only [leaves,LeafInput.prepare,h.1,ih.1]
    · simp only [leaves,units,List.length_cons]
      simp only [units] at h ih
      omega

variable [DecidableEq α]

theorem pop_charge_positive (state : IndexedRefinement.State α) :
    2 ≤ (IndexedFront.pop state).2.2 := by
  have hc := PaperLeafReach.peek_charge_positive state
  dsimp only [IndexedFront.pop]
  cases hf : (IndexedFront.peek state).1 with
  | none => exact hc
  | some pair =>
    rcases pair with ⟨c,v⟩
    dsimp only
    split <;> dsimp only <;> omega

def drain : List α → IndexedRefinement.State α → Result (IndexedRefinement.State α)
  | [],state => ⟨state,64,0⟩
  | _::budget,state =>
    let popped := PaperRecordingFront.pop state
    match popped.value.1 with
    | none => ⟨popped.value.2,popped.words+64,popped.requests⟩
    | some _ =>
      let out := drain budget popped.value.2
      ⟨out.value,popped.words+out.words+64,popped.requests+out.requests⟩

theorem drain_refines (budget : List α) (state : IndexedRefinement.State α) :
    (drain budget state).value=(IndexedDrain.drain budget state).1 ∧
      units (drain budget state) ≤ 1024*(IndexedDrain.drain budget state).2+64 := by
  induction budget generalizing state with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons v budget ih =>
    have hp := PaperRecordingFront.pop_refines state
    have hc := pop_charge_positive state
    cases hf : (IndexedFront.pop state).1 with
    | none =>
      refine ⟨?_,?_⟩
      · simp only [drain,hp.1,hf,IndexedDrain.drain]
      · simp only [drain,hp.1,hf,IndexedDrain.drain,units]
        simp only [units] at hp
        omega
    | some w =>
      have hi := ih (IndexedFront.pop state).2.1
      refine ⟨?_,?_⟩
      · simp only [drain,hp.1,hf,IndexedDrain.drain,hi.1]
      · simp only [drain,hp.1,hf,IndexedDrain.drain,units]
        simp only [units] at hp hi
        omega

def collect : List (Nat × List α) → CollapseView.State α →
    Result (CollapseView.State α × List (Nat × List α))
  | [],state => ⟨(state,[]),64,0⟩
  | (target,C)::rest,state =>
    let first := PaperReclaim.viewCollapse state target
    let out := collect rest first.value
    ⟨(out.value.1,(state.nextSlot,C)::out.value.2),
      first.words+out.words+64,first.requests+out.requests⟩

theorem collect_refines (groups : List (Nat × List α)) (state : CollapseView.State α) :
    (collect groups state).value=((CutCollect.execute groups state).state,
      (CutCollect.execute groups state).rows) ∧
      units (collect groups state) ≤ 512*(CutCollect.execute groups state).charge+64 := by
  induction groups generalizing state with
  | nil => exact ⟨rfl,by change 64 ≤ 64; decide⟩
  | cons pair groups ih =>
    rcases pair with ⟨target,C⟩
    have hf := PaperReclaim.view_refines state target
    have hi := ih (CollapseView.collapse state target).1
    refine ⟨?_,?_⟩
    · simp only [collect,hf.1,CutCollect.execute,hi.1]
    · simp only [collect,hf.1,CutCollect.execute,units]
      simp only [units] at hf hi
      omega

end DynamicLexBFS.PaperCutPreparation
