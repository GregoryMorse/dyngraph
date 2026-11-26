module
public import OrdinaryBFSInsertionRangeSpace
public import OrdinaryBFSInsertionBoundaryCapacity

@[expose] public section

set_option autoImplicit false

/-! BFS:14. The indexed repeated sweep carries its owner, boundary,
and queue retirement capacities through each actual layer and through
the branch in which the sweep stops. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionSuffixSpace
open OrdinaryBFSInsertionRangeSpace OrdinaryBFSInsertionBoundaryCapacity OrdinaryBFSInsertionEmissionSpace
open OrdinaryBFSInsertionScanSpace OrdinaryBFSInsertionQueueSpace OrdinaryBFSIndexedInsertionQueues
open OrdinaryBFSIndexedInsertionRange OrdinaryBFSIndexedInsertionRuns OrdinaryBFSIndexedEmission
open OrdinaryBFSIndexedInsertionParent (joinRuns)
open OrdinaryBFSIndexedInsertionSuffix OrdinaryBFSIndexedLevelExit OrdinaryBFSIndexedActiveInsertion
open OrdinaryBFSInsertionSuffix OrdinaryBFSInsertionBounds OrdinaryBFSLiveSweepRows OrdinaryBFSRepeatSweep
open OrdinaryBFSNumberingSweep OrdinaryBFSVirtualTreeStorage OrdinaryBFSInsertionQueues
variable {α : Type} [DecidableEq α]

def LayerFits (succ : α → List α) (r : α) (newNode : Bool) (n first last depth : Nat)
    (ends : Array Nat) (s : IndexedBody α) (sizes : α → Nat) (out : Layer α) : Prop :=
  ends.size ≤ n ∧
    RangeStates succ r depth n true (last+1-first) (first-1) s sizes out.run.body ∧
    LayerEndsFit n ends newNode depth s out

theorem layer_storage (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : OrdinaryBFSState.State α) (valid : OrdinaryBFSState.Valid E r old) (x y : α)
    (target write : Nat) (newNode : Bool)
    (begins : ArxivBFSInsertionGuard.start (OrdinaryBFSState.guardState old) x y = .sweep target)
    (newFlag : newNode = true ↔ y ∉ old.order)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (vertices : List α) (all : ∀ v, v ∈ vertices) (rows : ∀ v, (succ v).Nodup)
    (done layer scanned : List α) (f : Frame α)
    (inv : Invariant (Dynamic.update true E x y) r y old write done layer scanned f)
    (positive : 0 < f.ownerDepth) (past : target ≤ f.ownerDepth+1)
    (s : IndexedBody α) (model : BodyMatch s f.state) (sparse : TreeSupport r s.tree)
    (ends : f.ends.size ≤ vertices.length) :
    ∃ actual raw written seen,
      layerIndexed succ r newNode f.first f.last f.ownerDepth f.ends s f.sizes = some actual ∧
      LayerFits succ r newNode vertices.length f.first f.last f.ownerDepth f.ends s f.sizes actual ∧
      TreeSupport r actual.run.body.tree ∧
      Matches actual.run raw.raw.cursor.body ∧ actual.run.sizes = raw.raw.sizes ∧
      actual.boundary.exit = raw.exit ∧ raw.exit.depth = f.ownerDepth+1 ∧
      (raw.exit.action = .keepGoing →
        Invariant (Dynamic.update true E x y) r y old write (done ++ layer) written seen (nextFrame raw)) := by
  obtain ⟨raw,written,seen,ran,depth,_,_,certified,_,_,labels,_,continues,_,_⟩ :=
    run_layer_exact E r old valid succ x y target write newNode done layer scanned f inv
      begins positive past newFlag successors
  obtain ⟨actual,computed,matched,counts,exit,fit⟩ :=
    layer_fits succ r newNode _ vertices _ all f s model inv.sweep.ready.marked raw ran depth ends labels certified
  have first := initial_cut (Dynamic.update true E x y) r old f.ownerDepth (done ++ layer) layer scanned f.state inv.sweep.entry
  obtain ⟨run,swept,bounded,supported⟩ :=
    live_range_states E succ r old valid vertices all rows x y f.ownerDepth write 0 layer.length done layer scanned []
      f.state f.state f.sizes positive (by simp) inv.sweep.entry first
      (by simpa only [List.append_nil] using inv.sweep.ready) inv.sweep.counts inv.sweep.levels s model sparse
  have fuel : f.last+1-f.first = layer.length := by rw [inv.first,inv.last,next_count]
  have offset : f.first-1 = done.length := by rw [inv.first,Nat.add_sub_cancel]
  simp only [Nat.add_zero] at swept bounded
  rw [←fuel,←offset] at swept bounded
  have body : run = actual.run := by
    cases closed : finishIndexed f.ends newNode run.body.queues.laterPending f.ownerDepth s.numbering run.body.numbering with
    | none => simp [layerIndexed,swept,closed] at computed
    | some result =>
      have shape : (⟨run,result⟩ : Layer α) = actual := by simpa [layerIndexed,swept,closed] using computed
      exact congrArg Layer.run shape
  exact ⟨actual,raw,written,seen,computed,⟨ends,body ▸ bounded,fit⟩,body ▸ supported,
    matched,counts,exit,depth,fun again => (continues again).2⟩

def RotationFits (n : Nat) (s : Indexed α) : Prop :=
  QueueFits s n ∧ QueueFits (rotateIndexed s) n ∧
    ClearStages OrdinaryBFSInsertionScratchRows.erase OrdinaryBFSInsertionScratchRows.Covers s.here s.hereLog

inductive SuffixStorage (succ : α → List α) (r : α) (newNode : Bool) (n : Nat) :
    Nat → Nat → Nat → Nat → Array Nat → IndexedBody α → (α → Nat) → IndexedBody α → Prop where
  | stop {fuel first last depth ends s sizes out}
      (ran : layerIndexed succ r newNode first last depth ends s sizes = some out)
      (fits : LayerFits succ r newNode n first last depth ends s sizes out)
      (finished : out.boundary.exit.action ≠ .keepGoing) :
      SuffixStorage succ r newNode n (fuel+1) first last depth ends s sizes out.run.body
  | next {fuel first last depth ends s sizes out final}
      (ran : layerIndexed succ r newNode first last depth ends s sizes = some out)
      (fits : LayerFits succ r newNode n first last depth ends s sizes out)
      (continues : out.boundary.exit.action = .keepGoing)
      (rotation : RotationFits n out.run.body.queues)
      (later : SuffixStorage succ r newNode n fuel out.boundary.exit.first out.boundary.exit.last
        out.boundary.exit.depth out.boundary.exit.ends (rotateBody out.run.body) out.run.sizes final) :
      SuffixStorage succ r newNode n (fuel+1) first last depth ends s sizes final

theorem suffix_storage (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : OrdinaryBFSState.State α) (valid : OrdinaryBFSState.Valid E r old) (x y : α)
    (target write : Nat) (newNode : Bool)
    (begins : ArxivBFSInsertionGuard.start (OrdinaryBFSState.guardState old) x y = .sweep target)
    (newFlag : newNode = true ↔ y ∉ old.order)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (vertices : List α) (all : ∀ v, v ∈ vertices) (rows : ∀ v, (succ v).Nodup)
    (fuel : Nat) (done layer scanned : List α) (f : Frame α)
    (inv : Invariant (Dynamic.update true E x y) r y old write done layer scanned f)
    (positive : 0 < f.ownerDepth) (past : target ≤ f.ownerDepth+1)
    (s : IndexedBody α) (model : BodyMatch s f.state) (sparse : TreeSupport r s.tree)
    (ends : f.ends.size ≤ vertices.length) (out : Suffix α)
    (ran : suffixIndexed succ r newNode fuel f.first f.last f.ownerDepth f.ends s f.sizes = some out) :
    SuffixStorage succ r newNode vertices.length fuel f.first f.last f.ownerDepth f.ends s f.sizes out.run.body ∧
      TreeSupport r out.run.body.tree := by
  induction fuel generalizing done layer scanned f s out with
  | zero => simp [suffixIndexed] at ran
  | succ fuel ih =>
    obtain ⟨actual,raw,written,seen,checked,fit,stored,matched,sizes,equal,depth,next⟩ :=
      layer_storage E succ r old valid x y target write newNode begins newFlag successors vertices all rows
        done layer scanned f inv positive past s model sparse ends
    by_cases continuing : actual.boundary.exit.action = .keepGoing
    · let rotated := rotateBody actual.run.body
      have step : ∃ ret, suffixIndexed succ r newNode fuel actual.boundary.exit.first actual.boundary.exit.last
          actual.boundary.exit.depth actual.boundary.exit.ends rotated actual.run.sizes = some ret ∧
          ret.run.body = out.run.body := by
        cases later : suffixIndexed succ r newNode fuel actual.boundary.exit.first actual.boundary.exit.last
            actual.boundary.exit.depth actual.boundary.exit.ends rotated actual.run.sizes with
        | none =>
          change suffixIndexed succ r newNode fuel actual.boundary.exit.first actual.boundary.exit.last
            actual.boundary.exit.depth actual.boundary.exit.ends
            {actual.run.body with queues := rotateIndexed actual.run.body.queues} actual.run.sizes = none at later
          simp [suffixIndexed,checked,continuing,later] at ran
        | some ret =>
          have concrete := later
          change suffixIndexed succ r newNode fuel actual.boundary.exit.first actual.boundary.exit.last
            actual.boundary.exit.depth actual.boundary.exit.ends
            {actual.run.body with queues := rotateIndexed actual.run.body.queues} actual.run.sizes = some ret at concrete
          have shape : (⟨joinRuns actual.run ret.run (actual.boundary.units+12),ret.exit,
              ret.levels+1,actual.boundary.edits+ret.edits⟩ : Suffix α) = out := by
            simpa [suffixIndexed,checked,continuing,concrete] using ran
          have returned := congrArg (fun a : Suffix α => a.run.body) shape
          exact ⟨ret,rfl,returned⟩
      obtain ⟨ret,called,same⟩ := step
      have inv' := next (equal ▸ continuing)
      have newEnds : (nextFrame raw).ends.size ≤ vertices.length := by
        change raw.exit.ends.size ≤ vertices.length
        rw [←equal]
        exact fit.2.2.2.2.1
      have nextDepth : 0 < (nextFrame raw).ownerDepth := by change 0 < raw.exit.depth; omega
      have nextPast : target ≤ (nextFrame raw).ownerDepth+1 := by change target ≤ raw.exit.depth+1; omega
      have body := rotate_body actual.run.body raw.raw.cursor.body.state matched.model
      rw [equal,sizes] at called
      obtain ⟨trace,retained⟩ := ih (done ++ layer) written seen (nextFrame raw) inv' nextDepth nextPast
        rotated body stored newEnds ret called
      change SuffixStorage succ r newNode vertices.length fuel raw.exit.first raw.exit.last raw.exit.depth
        raw.exit.ends rotated raw.raw.sizes ret.run.body at trace
      rw [←equal,←sizes,same] at trace
      exact ⟨.next checked fit continuing (rotation_states _ _ matched.model.queues vertices all) trace,same ▸ retained⟩
    · have shape : (⟨{actual.run with units := actual.run.units+actual.boundary.units},
          actual.boundary.exit,1,actual.boundary.edits⟩ : Suffix α) = out := by
        simpa [suffixIndexed,checked,continuing] using ran
      subst out
      exact ⟨.stop checked fit continuing,stored⟩

end DynamicLexBFS.OrdinaryBFSInsertionSuffixSpace
