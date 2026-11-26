module
public import PaperRecordingSeed

@[expose] public section

/-! Cost the actual initialized named replay. Loop existence and termination
follow from finite lists; every pivot uses the checked indexed focus/pop/
grouping/refinement client. No cheap continuation or next-model hypothesis. -/
namespace DynamicLexBFS.PaperRecordingRun
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def focus (state : StoredMachine.State α) (v : α) : Result (Option Nat × StoredMachine.State α) :=
  let prepared := PaperRecordingFront.focus state.base.partition v
  ⟨(prepared.value.1,⟨{state.base with partition := prepared.value.2},state.visited⟩),
    prepared.words+128,prepared.requests⟩

theorem focus_refines (state : StoredMachine.State α) (v : α) :
    (focus state v).value=((StoredFocus.focus state v).1,(StoredFocus.focus state v).2.1) ∧
      units (focus state v) ≤ 2048 := by
  have h := PaperRecordingFront.focus_refines state.base.partition v
  refine ⟨?_,?_⟩
  · simp only [focus,h.1,StoredFocus.focus,CertificateFocus.focus]
  · simp only [focus,units]
    simp only [units] at h
    omega

def storedAdvance (succ : α → List α) (state : StoredMachine.State α) (source : Nat) (v : α) (time : Nat) :
    Result (StoredMachine.State α) :=
  let recorded := PaperRecordingStep.advance state.base source v time (succ v)
  ⟨⟨recorded.value,IndexedReach.mark state.visited v⟩,recorded.words+64,recorded.requests+2⟩

theorem storedAdvance_refines (succ : α → List α) (state : StoredMachine.State α) (source : Nat)
    (v : α) (time : Nat) :
    (storedAdvance succ state source v time).value=(StoredMachine.advance succ state source v time).1 ∧
      units (storedAdvance succ state source v time) ≤ 65536*((succ v).length+1) := by
  have h := PaperRecordingStep.advance_refines state.base source v time (succ v)
  refine ⟨?_,?_⟩
  · simp only [storedAdvance,h.1,StoredMachine.advance]
  · simp only [storedAdvance,units]
    simp only [units] at h
    omega

def advance (succ : α → List α) (state : StoredMachine.State α) (v : α) (time : Nat) :
    Result (Option (StoredMachine.State α)) :=
  let focused := focus state v
  match focused.value.1 with
  | none => ⟨none,focused.words+64,focused.requests⟩
  | some source =>
      let next := storedAdvance succ focused.value.2 source v time
      ⟨some next.value,focused.words+next.words+64,focused.requests+next.requests⟩

theorem advance_refines (succ : α → List α) (state : StoredMachine.State α) (v : α) (time : Nat) :
    (advance succ state v time).value=(NamedReplay.advance succ state v time).1 ∧
      units (advance succ state v time) ≤ 131072*((succ v).length+1) := by
  have hf := focus_refines state v
  cases hs : (StoredFocus.focus state v).1 with
  | none =>
    refine ⟨?_,?_⟩
    · simp only [advance,hf.1,hs,NamedReplay.advance]
    · simp only [advance,hf.1,hs,units]
      simp only [units] at hf
      omega
  | some source =>
    have hn := storedAdvance_refines succ (StoredFocus.focus state v).2.1 source v time
    refine ⟨?_,?_⟩
    · simp only [advance,hf.1,hs,hn.1,NamedReplay.advance]
    · simp only [advance,hf.1,hs,units]
      simp only [units] at hf hn
      omega

def replay (succ : α → List α) : Nat → List α → StoredMachine.State α → Result (Option (StoredMachine.State α))
  | _,[],state => ⟨some state,64,0⟩
  | time,v::vs,state =>
      let first := advance succ state v time
      match first.value with
      | none => ⟨none,first.words+64,first.requests⟩
      | some next =>
          let tail := replay succ (time+1) vs next
          ⟨tail.value,first.words+tail.words+64,first.requests+tail.requests⟩

theorem replay_refines (succ : α → List α) (time : Nat) (order : List α) (state : StoredMachine.State α) :
    (replay succ time order state).value=(NamedReplay.replay succ time order state).1 ∧
      units (replay succ time order state) ≤ 262144*(order.length+NamedReplay.rowWork succ order+1) := by
  induction order generalizing time state with
  | nil => exact ⟨rfl,by change 64 ≤ 262144; decide⟩
  | cons v vs ih =>
    have hf := advance_refines succ state v time
    cases hs : (NamedReplay.advance succ state v time).1 with
    | none =>
      refine ⟨?_,?_⟩
      · simp only [replay,hf.1,hs,NamedReplay.replay]
      · simp only [replay,hf.1,hs,units,NamedReplay.rowWork,List.map_cons,List.sum_cons,List.length_cons]
        simp only [units] at hf
        omega
    | some next =>
      have ht := ih (time+1) next
      refine ⟨?_,?_⟩
      · simp only [replay,hf.1,hs,ht.1,NamedReplay.replay]
      · simp only [replay,hf.1,hs,units,NamedReplay.rowWork,List.map_cons,List.sum_cons,List.length_cons]
        simp only [units,NamedReplay.rowWork] at hf ht
        omega

def search (succ : α → List α) (r : α) (V order : List α) : Result (Option (StoredMachine.State α)) :=
  let created := PaperRecordingSeed.create r V
  let initial : StoredMachine.State α := ⟨created.value.1,fun _ => false⟩
  let out := replay succ 1 order initial
  ⟨out.value,created.words+out.words+64,created.requests+out.requests⟩

theorem search_refines (succ : α → List α) (r : α) (V order : List α) :
    (search succ r V order).value=(NamedInitial.search succ r V order).1 ∧
      units (search succ r V order) ≤ 524288*(V.length+order.length+NamedReplay.rowWork succ order+1) := by
  have hc := PaperRecordingSeed.create_refines r V
  have hr := replay_refines succ 1 order ⟨(InitialState.create r V).state,fun _ => false⟩
  refine ⟨?_,?_⟩
  · simp only [search,hc.1,hr.1,NamedInitial.search]
  · simp only [search,hc.1,units]
    simp only [units] at hc hr
    omega

end DynamicLexBFS.PaperRecordingRun
