module
public import PaperInitialIndex

@[expose] public section

/-! Complete actual automatic cached initializer. Correctness and all selected
counters come from its actual execution, not an assumed recorder or order. -/
namespace DynamicLexBFS.PaperInitialization
open PaperVerifierMeter
variable {α : Type} [DecidableEq α]

def boundary (r : α) (levels : α → Nat) (order : List α) : Result BoundaryArray.State :=
  let seeded := PaperBoundaryProgram.push BoundaryArray.empty 1
  match order with
  | [] => ⟨seeded.value,seeded.words+64,seeded.requests⟩
  | first::rest =>
    let out := PaperBoundaryProgram.run r levels seeded.value first 2 rest
    ⟨out.value,seeded.words+out.words+64,seeded.requests+out.requests⟩

theorem boundary_refines (r : α) (levels : α → Nat) (order : List α) :
    (boundary r levels order).value=(BoundaryResume.create r levels order).1 ∧
    units (boundary r levels order) ≤ 4096*((BoundaryResume.create r levels order).2+1) := by
  have hp := PaperBoundaryProgram.push_refines BoundaryArray.empty 1
  cases order with
  | nil =>
    refine ⟨by simp only [boundary,hp.1,BoundaryResume.create],?_⟩
    simp only [boundary,BoundaryResume.create,units]; simp only [units] at hp; omega
  | cons first rest =>
    have hr := PaperBoundaryProgram.run_refines r levels (BoundaryArray.push BoundaryArray.empty 1).1 first 2 rest
    refine ⟨by simp only [boundary,hp.1,hr.1,BoundaryResume.create],?_⟩
    simp only [boundary,hp.1,BoundaryResume.create,units]; simp only [units] at hp hr; omega

def level (succ pred : α → List α) (r : α) (V : List α) : Result (List α × PaperLexCore.State α) :=
  let built := PaperInitialIndex.circular succ pred r V
  let filled := boundary r (LevelValues.level (CircularCore.project r built.value.2)) built.value.1
  ⟨(built.value.1,⟨built.value.2,filled.value⟩),built.words+filled.words+64,built.requests+filled.requests⟩

theorem level_refines (succ pred : α → List α) (r : α) (V : List α) :
    (level succ pred r V).value=((PaperLexCore.create succ pred r V).suffix,(PaperLexCore.create succ pred r V).state) ∧
    units (level succ pred r V) ≤ 16777216*((PaperLexCore.create succ pred r V).charge+V.length+1) := by
  have hb := PaperInitialIndex.circular_refines succ pred r V
  have hf := boundary_refines r (LevelValues.level (CircularCore.project r (CircularInit.create succ pred r V).state))
    (CircularInit.create succ pred r V).suffix
  refine ⟨by simp only [level,hb.1,hf.1,PaperLexCore.create,CircularLevelCore.create],?_⟩
  simp only [level,hb.1,PaperLexCore.create,CircularLevelCore.create,units]; simp only [units] at hb hf; omega

def attach (state : PaperLexCore.State α) (r : α) : Result (PaperStoredRegistration.State α) :=
  let core := state.base.base.core
  let root := PaperCacheWalk.rootHandle core.machine r
  let walked := PaperActiveCache.descend core.machine.base.certificate.heap (core.registered+3) root
  let normalized := PaperActiveCache.normalize core.machine walked.value
  ⟨⟨PaperCachedInitialize.install state normalized.value.1,normalized.value.2⟩,
    walked.words+normalized.words+128,walked.requests+normalized.requests+2⟩

theorem attach_refines (state : PaperLexCore.State α) (r : α) :
    (attach state r).value=(PaperCachedInitialize.attach state r).state ∧
    units (attach state r) ≤ 4096*((PaperCachedInitialize.attach state r).charge+1) := by
  have hd := PaperActiveCache.descend_refines state.base.base.core.machine.base.certificate.heap
    (state.base.base.core.registered+3) (PaperCacheWalk.rootHandle state.base.base.core.machine r)
  have hn := PaperActiveCache.normalize_refines state.base.base.core.machine
    (PaperCacheWalk.descend state.base.base.core.machine.base.certificate.heap
      (state.base.base.core.registered+3) (PaperCacheWalk.rootHandle state.base.base.core.machine r)).node
  refine ⟨by simp only [attach,hd.1,hn.1,PaperCachedInitialize.attach],?_⟩
  simp only [attach,hd.1,PaperCachedInitialize.attach,units]; simp only [units] at hd hn; omega

def create (succ pred : α → List α) (r : α) (V : List α) : Result (List α × PaperStoredRegistration.State α) :=
  let built := level succ pred r V
  let cached := attach built.value.2 r
  PaperOuterModel.lift ⟨(built.value.1,cached.value),built.words+cached.words+64,built.requests+cached.requests⟩

theorem create_refines (succ pred : α → List α) (r : α) (V : List α) :
    (create succ pred r V).value=((PaperCachedInitialize.create succ pred r V).suffix,(PaperCachedInitialize.create succ pred r V).state) ∧
    units (create succ pred r V) ≤ 2147483648*((PaperCachedInitialize.create succ pred r V).charge+V.length+1) := by
  have hb := level_refines succ pred r V
  have hc := attach_refines (PaperLexCore.create succ pred r V).state r
  have hl := PaperOuterModel.lift_volume
    (let built := level succ pred r V
     let cached := attach built.value.2 r
     ⟨(built.value.1,cached.value),built.words+cached.words+64,built.requests+cached.requests⟩)
  refine ⟨?_,?_⟩
  · simp only [create,PaperOuterModel.lift,hb.1,hc.1,PaperCachedInitialize.create]
  · simp only [create,hb.1,units,PaperCachedInitialize.create]
    simp only [hb.1,units] at hl
    simp only [units] at hb hc
    omega

theorem correct_client_bound (E : α → α → Bool) (succ pred : α → List α) (r : α) (V : List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w=true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v=true) (hc : Completion.Closed E V) (hr : r ∈ V) (hn : V.Nodup) :
    let out := create succ pred r V
    PaperStoredRegistration.Model E r V out.value.1 out.value.2 ∧
    units out ≤ 4398046511104*PaperLexCore.initialWork succ pred V := by
  have he := create_refines succ pred r V
  have hi := PaperCachedInitialize.create_correct E succ pred r V hsucc hsn hpred hc hr hn
  have hw : V.length+1 ≤ PaperLexCore.initialWork succ pred V := by unfold PaperLexCore.initialWork; omega
  dsimp only
  rw [he.1]
  exact ⟨hi.1,by omega⟩

end DynamicLexBFS.PaperInitialization
