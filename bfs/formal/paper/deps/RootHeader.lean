module
public import NamedInitial

@[expose] public section

/-! Preserve the actual root record through forward recording. The root
address is initialized once; later extraction uses that address. -/
namespace DynamicLexBFS.RootHeader
open History CertificateHeap
variable {α : Type}

def Safe (state : CertificateRecord.State α) (key : Nat) : Prop :=
  key < state.next ∧ ∃ data, state.heap key = some ⟨0,0,data⟩

theorem fork_safe (state : CertificateRecord.State α) (key target : Nat)
    (kind : Kind α) (time : Nat) (left right : CertificateRecord.Child α)
    (hs : Safe state key) :
    Safe (CertificateRecord.fork state target kind time left right).1 key := by
  obtain ⟨hb,data,hh⟩ := hs
  have hkn : key ≠ state.next := Nat.ne_of_lt hb
  have hkn' : key ≠ state.next+1 := by omega
  by_cases hk : key = target
  · subst target
    refine ⟨?_,.branch kind time state.next (state.next+1),?_⟩
    · simp only [CertificateRecord.fork,hh]
      omega
    · simp [CertificateRecord.fork,hh,write]
  · cases ht : state.heap target with
    | none =>
      simpa only [Safe,CertificateRecord.fork,ht] using
        (show Safe state key from ⟨hb,data,hh⟩)
    | some old =>
      refine ⟨?_,data,?_⟩
      · simp only [CertificateRecord.fork,ht]
        omega
      · simp [CertificateRecord.fork,ht,write,hk,hkn,hkn',hh]

theorem replace_safe (state : CertificateRecord.State α) (key target : Nat)
    (value : Data α) (hs : Safe state key) :
    Safe (CertificateRecord.replaceData state target value).1 key := by
  obtain ⟨hb,data,hh⟩ := hs
  by_cases hk : key = target
  · subst target
    refine ⟨?_,value,?_⟩
    · simpa only [CertificateRecord.replaceData,hh] using hb
    · simp [CertificateRecord.replaceData,hh,write]
  · cases ht : state.heap target with
    | none =>
      simpa only [Safe,CertificateRecord.replaceData,ht] using
        (show Safe state key from ⟨hb,data,hh⟩)
    | some old =>
      refine ⟨?_,data,?_⟩
      · simpa only [CertificateRecord.replaceData,ht] using hb
      · simp [CertificateRecord.replaceData,ht,write,hk,hh]


theorem pop_record_safe (state : CertificateRecord.State α) (key target source : Nat)
    (v : α) (time : Nat) (empty : Bool) (hs : Safe state key) :
    Safe (CertificatePop.record state target source v time empty).1 key := by
  cases empty with
  | true => exact replace_safe state key target (.done v time) hs
  | false => exact fork_safe state key target (.pop v) time (.done v time) (.cell source) hs

variable [DecidableEq α]

theorem split_safe (state : CertificateMachine.State α) (key source : Nat)
    (hits : List α) (pivot : α) (time : Nat) (hs : Safe state.certificate key) :
    Safe (CertificateMachine.split state source hits pivot time).1.certificate key := by
  exact fork_safe state.certificate key ((state.cellNode source).getD 0) (.hit pivot) time
    (.cell state.nextSlot) (.cell source) hs

theorem loop_safe (groups : List (Nat × List α)) (pivot : α) (time : Nat)
    (state : CertificateMachine.State α) (key : Nat) (hs : Safe state.certificate key) :
    Safe (CertificateSweep.loop groups pivot time state).1.certificate key := by
  induction groups generalizing state with
  | nil => exact hs
  | cons g groups ih =>
    exact ih (CertificateMachine.split state g.1 g.2 pivot time).1
      (split_safe state key g.1 g.2 pivot time hs)

theorem refine_safe (state : CertificateMachine.State α) (neighbors : List α)
    (pivot : α) (time key : Nat) (hs : Safe state.certificate key) :
    Safe (CertificateSweep.refine state neighbors pivot time).1.certificate key := by
  exact loop_safe _ pivot time state key hs

theorem pop_safe (state : CertificateMachine.State α) (key source : Nat)
    (v : α) (time : Nat) (hs : Safe state.certificate key) :
    Safe (CertificateMachinePop.pop state source v time).1.certificate key := by
  exact pop_record_safe state.certificate key ((state.cellNode source).getD 0) source v time _ hs

theorem advance_safe (state : StoredMachine.State α) (succ : α → List α)
    (key source : Nat) (v : α) (time : Nat) (hs : Safe state.base.certificate key) :
    Safe (StoredMachine.advance succ state source v time).1.base.certificate key := by
  exact refine_safe (CertificateMachinePop.pop state.base source v time).1 (succ v) v time key
    (pop_safe state.base key source v time hs)

theorem focus_safe (state : StoredMachine.State α) (key : Nat) (v : α)
    (hs : Safe state.base.certificate key) :
    Safe (StoredFocus.focus state v).2.1.base.certificate key := by
  exact hs

theorem named_advance_safe (succ : α → List α) (state next : StoredMachine.State α)
    (key : Nat) (v : α) (time : Nat) (hs : Safe state.base.certificate key)
    (hout : (NamedReplay.advance succ state v time).1 = some next) :
    Safe next.base.certificate key := by
  cases he : (StoredFocus.focus state v).1 with
  | none => simp only [NamedReplay.advance,he] at hout; cases hout
  | some source =>
    have hnext : (StoredMachine.advance succ (StoredFocus.focus state v).2.1 source v time).1 = next :=
      Option.some.inj (by simpa only [NamedReplay.advance,he] using hout)
    rw [← hnext]
    exact advance_safe (StoredFocus.focus state v).2.1 succ key source v time
      (focus_safe state key v hs)

theorem replay_safe (succ : α → List α) (state next : StoredMachine.State α)
    (key time : Nat) (order : List α) (hs : Safe state.base.certificate key)
    (hout : (NamedReplay.replay succ time order state).1 = some next) :
    Safe next.base.certificate key := by
  induction order generalizing state time with
  | nil =>
    have he : state=next := Option.some.inj hout
    exact he ▸ hs
  | cons v vs ih =>
    cases he : (NamedReplay.advance succ state v time).1 with
    | none => simp only [NamedReplay.replay,he] at hout; cases hout
    | some middle =>
      have hm := named_advance_safe succ state middle key v time hs he
      exact ih middle (time+1) hm (by simpa only [NamedReplay.replay,he] using hout)


omit [DecidableEq α] in
theorem initial_safe (source : Nat) :
    Safe (CertificateRecord.initial (α := α) source) 1 := by
  refine ⟨by change 1<2; decide,.cell source,?_⟩
  simp [CertificateRecord.initial,CertificateHeap.initial,write]

omit [DecidableEq α] in
theorem view_safe (r : α) (C : List α) :
    Safe (CollapseView.certificate (InitialView.build r C).state) 1 := by
  by_cases hc : C=[]
  · simp only [InitialView.build,ite_eq_left hc]
    exact initial_safe 1
  · simp only [InitialView.build,ite_eq_right hc]
    exact fork_safe (CertificateRecord.initial 1) 1 1 .root 0 (.cell 2) (.cell 1) (initial_safe 1)

theorem state_safe (r : α) (V : List α) :
    Safe (NamedInitial.state r V).base.certificate 1 := by
  exact view_safe r (BoundaryLists.erase r V).1

theorem search_safe (succ : α → List α) (r : α) (V order : List α)
    (next : StoredMachine.State α)
    (hout : (NamedInitial.search succ r V order).1 = some next) :
    Safe next.base.certificate 1 := by
  exact replay_safe succ (NamedInitial.state r V) next 1 1 order (state_safe r V) hout

end DynamicLexBFS.RootHeader
