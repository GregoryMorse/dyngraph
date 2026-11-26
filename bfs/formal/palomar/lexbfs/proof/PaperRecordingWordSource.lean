module
public import PaperRefineWord
public import PaperRecordingRun
public import PaperRecordingExtract

@[expose] public section

/-! Public source equations and the exact observable projection used by the
static recorder. Visited marks remain in the original source; extraction has
no access to that field. No desired output or operation bound is assumed. -/
namespace DynamicLexBFS.PaperRecordingWordSource

def focusBase (state : CertificateMachine.State Nat) (v : Nat) :
    Option Nat × CertificateMachine.State Nat :=
  let out := PaperRecordingFront.focus state.partition v
  (out.value.1,PaperMachineWord.withPart state out.value.2)

def advanceBase (succ : Nat → List Nat) (state : CertificateMachine.State Nat) (v time : Nat) :
    Option (CertificateMachine.State Nat) :=
  let focused := focusBase state v
  match focused.1 with
  | none => none
  | some source => some (PaperRecordingStep.advance focused.2 source v time (succ v)).value

def replayBase (succ : Nat → List Nat) : Nat → List Nat → CertificateMachine.State Nat → Option (CertificateMachine.State Nat)
  | _,[],state => some state
  | time,v::vs,state =>
      match advanceBase succ state v time with
      | none => none
      | some next => replayBase succ (time+1) vs next

theorem focus_base (state : StoredMachine.State Nat) (v : Nat) :
    (PaperRecordingRun.focus state v).value.1=(focusBase state.base v).1 ∧
    (PaperRecordingRun.focus state v).value.2.base=(focusBase state.base v).2 := ⟨rfl,rfl⟩

theorem advance_base (succ : Nat → List Nat) (state : StoredMachine.State Nat) (v time : Nat) :
    (PaperRecordingRun.advance succ state v time).value.map StoredMachine.State.base=advanceBase succ state.base v time := by
  cases he : (focusBase state.base v).1 with
  | none => simp only [PaperRecordingRun.advance,(focus_base state v).1,he,Option.map_none,advanceBase]
  | some source =>
    simp only [PaperRecordingRun.advance,(focus_base state v).1,he,Option.map_some,advanceBase,PaperRecordingRun.storedAdvance] <;> rfl

theorem replay_base (succ : Nat → List Nat) (time : Nat) (order : List Nat) (state : StoredMachine.State Nat) :
    (PaperRecordingRun.replay succ time order state).value.map StoredMachine.State.base=replayBase succ time order state.base := by
  induction order generalizing time state with
  | nil => rfl
  | cons v vs ih =>
    have ha := advance_base succ state v time
    cases he : (PaperRecordingRun.advance succ state v time).value with
    | none =>
      have hb : advanceBase succ state.base v time=none := by simpa only [he,Option.map_none] using ha.symm
      simp only [PaperRecordingRun.replay,he,Option.map_none,replayBase,hb]
    | some next =>
      have hb : advanceBase succ state.base v time=some next.base := by simpa only [he,Option.map_some] using ha.symm
      simp only [PaperRecordingRun.replay,he,replayBase,hb,ih]

theorem extract_base (state other : StoredMachine.State Nat) (fuel memberFuel : Nat) (he : state.base=other.base) :
    PaperRecordingExtract.extract state fuel memberFuel=PaperRecordingExtract.extract other fuel memberFuel := by
  simp only [PaperRecordingExtract.extract,he]

theorem replay_equation (succ : Nat → List Nat) (time v : Nat) (vs : List Nat) (state : CertificateMachine.State Nat) :
    replayBase succ time (v::vs) state=
      match advanceBase succ state v time with | none => none | some next => replayBase succ (time+1) vs next := rfl

theorem create_base (r : Nat) (V : List Nat) :
    (PaperRecordingSeed.create r V).value.1=
      let residue := PaperRecordingSeed.erase r V
      let header := PaperRecordingSeed.view r residue.value
      CollapseView.join header.value.state (PaperRecordingSeed.seedRows header.value.rows IndexedSeed.empty).value := rfl

end DynamicLexBFS.PaperRecordingWordSource
