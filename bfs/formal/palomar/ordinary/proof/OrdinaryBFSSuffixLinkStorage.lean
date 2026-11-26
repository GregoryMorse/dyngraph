module
public import OrdinaryBFSWriteLinkStorage
public import OrdinaryBFSIndexedInsertionSuffix

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Carry sparse tree support through each
remaining insertion layer and the exact stopping branch of the suffix. -/
namespace DynamicLexBFS.OrdinaryBFSSuffixLinkStorage
open OrdinaryBFSWriteLinkStorage OrdinaryBFSVirtualTreeStorage
open OrdinaryBFSState OrdinaryBFSInsertionSuffix OrdinaryBFSRepeatSweep
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionStop OrdinaryBFSInsertionQueues OrdinaryBFSInsertionBounds
open OrdinaryBFSIndexedInsertionSuffix OrdinaryBFSIndexedEmission OrdinaryBFSIndexedInsertionRuns
variable {α : Type} [DecidableEq α]

theorem layer_reference_supported (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (valid : Valid E r old) (x y : α) (target write : Nat) (newNode : Bool)
    (done layer scanned : List α) (f : Frame α)
    (inv : Invariant (Dynamic.update true E x y) r y old write done layer scanned f)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (positive : 0 < f.ownerDepth) (past : target ≤ f.ownerDepth+1)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (before : TreeSupport r f.state.tree) (ret : LayerReturn α)
    (executed : runLayer succ r newNode f = some ret) :
    TreeSupport r ret.raw.cursor.body.state.tree := by
  obtain ⟨out,written,seen,ran,_,_,trace,_⟩ :=
    advance_sweep E succ r old valid x y target write f.ownerDepth done layer scanned f.state f.sizes
      begins positive past successors inv.sweep
  have supported := writes_supported succ r (f.ownerDepth+1) (fromState old write)
    (done ++ layer) written seen f.state out.cursor.body.state trace before
  have fuel : f.last+1-f.first = layer.length := by rw [inv.first,inv.last,next_count]
  have offset : f.first-1 = done.length := by rw [inv.first,Nat.add_sub_cancel]
  simp only [runLayer,fuel,offset,ran] at executed
  change (finishLevel f.ends newNode out.cursor.body.state.queues.laterPending f.ownerDepth
      f.state.numbering out.cursor.body.state.numbering).bind
        (fun exit => some (⟨out,exit⟩ : LayerReturn α)) = some ret at executed
  cases finished : finishLevel f.ends newNode out.cursor.body.state.queues.laterPending f.ownerDepth
      f.state.numbering out.cursor.body.state.numbering with
  | none => simp [finished] at executed
  | some exit =>
    have shape : (⟨out,exit⟩ : LayerReturn α) = ret := by
      apply Option.some.inj
      simpa only [finished,Option.bind_some] using executed
    rw [←shape]
    exact supported

theorem suffix_reference_supported (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (valid : Valid E r old) (x y : α) (target write : Nat) (newNode : Bool)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (newFlag : newNode = true ↔ y ∉ old.order)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (fuel : Nat) (done layer scanned : List α) (f : Frame α)
    (inv : Invariant (Dynamic.update true E x y) r y old write done layer scanned f)
    (positive : 0 < f.ownerDepth) (past : target ≤ f.ownerDepth+1)
    (before : TreeSupport r f.state.tree) (ret : LayerReturn α)
    (executed : runSuffix succ r newNode fuel f = some ret) :
    TreeSupport r ret.raw.cursor.body.state.tree := by
  induction fuel generalizing done layer scanned f with
  | zero => simp [runSuffix] at executed
  | succ fuel ih =>
    obtain ⟨step,written,seen,ran,depth,_,_,_,_,_,_,_,continues,_⟩ :=
      run_layer_exact E r old valid succ x y target write newNode done layer scanned f inv begins positive past newFlag successors
    have supported := layer_reference_supported E succ r old valid x y target write newNode done layer scanned f
      inv begins positive past successors before step ran
    by_cases again : step.exit.action = .keepGoing
    · have next := (continues again).2
      have nextDepth : (nextFrame step).ownerDepth = f.ownerDepth+1 := depth
      have continued : runSuffix succ r newNode fuel (nextFrame step) = some ret := by
        simpa [runSuffix,ran,again] using executed
      exact ih (done ++ layer) written seen (nextFrame step) next (by omega) (by omega) supported continued
    · have same : step = ret := by simpa [runSuffix,ran,again] using executed
      exact same ▸ supported

theorem suffix_indexed_supported (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (valid : Valid E r old) (x y : α) (target write : Nat) (newNode : Bool)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (newFlag : newNode = true ↔ y ∉ old.order)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (fuel : Nat) (done layer scanned : List α) (f : Frame α)
    (inv : Invariant (Dynamic.update true E x y) r y old write done layer scanned f)
    (positive : 0 < f.ownerDepth) (past : target ≤ f.ownerDepth+1)
    (s : IndexedBody α) (model : BodyMatch s f.state) (marked : Marked f.state.queues)
    (before : TreeSupport r s.tree) (out : LayerReturn α)
    (executed : runSuffix succ r newNode fuel f = some out) :
    ∃ ret, suffixIndexed succ r newNode fuel f.first f.last f.ownerDepth f.ends s f.sizes = some ret ∧
      BodyMatch ret.run.body out.raw.cursor.body.state ∧ TreeSupport r ret.run.body.tree := by
  obtain ⟨ret,ran,related,_⟩ := suffix_refines succ r newNode fuel f s model marked out executed
  refine ⟨ret,ran,related,?_⟩
  rw [related.tree]
  exact suffix_reference_supported E succ r old valid x y target write newNode begins newFlag successors
    fuel done layer scanned f inv positive past (model.tree ▸ before) out executed

end DynamicLexBFS.OrdinaryBFSSuffixLinkStorage
