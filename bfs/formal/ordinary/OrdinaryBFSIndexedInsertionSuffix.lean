module
public import OrdinaryBFSIndexedInsertionRange
public import OrdinaryBFSIndexedLevelExit
public import OrdinaryBFSInsertionSuffix

@[expose] public section

set_option autoImplicit false

/-! BFS:25 and BFS:revised:accounting. Iterate the indexed parent range
and the metered endpoint edits to the same exit as the verified suffix.
The meter includes queue role swaps and scalar loop control. The journal
potential accounts for actual erasures at each rotation. -/
namespace DynamicLexBFS.OrdinaryBFSIndexedInsertionSuffix
open OrdinaryBFSIndexedEmission OrdinaryBFSIndexedInsertionRuns OrdinaryBFSIndexedInsertionParent
open OrdinaryBFSIndexedInsertionRange OrdinaryBFSIndexedLevelExit OrdinaryBFSIndexedInsertionQueues
open OrdinaryBFSInsertionQueues OrdinaryBFSInsertionBounds OrdinaryBFSInsertionSuffix
variable {α : Type} [DecidableEq α]

structure Layer (α : Type) where
  run : Run α
  boundary : ExitWork

def layerIndexed (succ : α → List α) (r : α) (newNode : Bool) (first last depth : Nat)
    (ends : Array Nat) (s : IndexedBody α) (sizes : α → Nat) : Option (Layer α) := do
  let run ← rangeIndexed succ r depth true (last+1-first) (first-1) s sizes
  let boundary ← finishIndexed ends newNode run.body.queues.laterPending depth s.numbering run.body.numbering
  return ⟨run,boundary⟩

theorem layer_refines (succ : α → List α) (r : α) (newNode : Bool) (f : Frame α)
    (s : IndexedBody α) (model : BodyMatch s f.state) (marked : Marked f.state.queues)
    (out : LayerReturn α) (executed : runLayer succ r newNode f = some out) :
    ∃ metered, layerIndexed succ r newNode f.first f.last f.ownerDepth f.ends s f.sizes = some metered ∧
      Matches metered.run out.raw.cursor.body ∧ metered.run.sizes = out.raw.sizes ∧
      metered.boundary.exit = out.exit ∧ metered.run.parents = f.last+1-f.first ∧
      RangeBudget metered.run ∧ metered.boundary.units = 24+metered.boundary.edits ∧
      Pays s.queues metered.run.body.queues metered.run.units := by
  cases range : OrdinaryBFSCountedParent.runCountedRange succ r f.ownerDepth (f.last+1-f.first) (f.first-1) f.state f.sizes with
  | none => simp [runLayer,range] at executed
  | some raw =>
    let t := raw.cursor.body.state
    cases ended : finishLevel f.ends newNode t.queues.laterPending f.ownerDepth f.state.numbering t.numbering with
    | none =>
      have stopped : finishLevel f.ends newNode raw.cursor.body.state.queues.laterPending f.ownerDepth
          f.state.numbering raw.cursor.body.state.numbering = none := ended
      simp [runLayer,range,stopped] at executed
    | some exit =>
      have finished : finishLevel f.ends newNode raw.cursor.body.state.queues.laterPending f.ownerDepth
          f.state.numbering raw.cursor.body.state.numbering = some exit := ended
      have shape : (⟨raw,exit⟩ : LayerReturn α) = out := by simpa [runLayer,range,finished] using executed
      subst out
      obtain ⟨run,swept,exactRun,exactSizes,parentCount,rangeBound,pays⟩ :=
        counted_range_refines succ r f.ownerDepth (f.last+1-f.first) (f.first-1) s f.state model marked f.sizes raw range
      obtain ⟨boundary,cut,sameExit,units,_⟩ :=
        finish_refines f.ends newNode t.queues.laterPending f.ownerDepth f.state.numbering t.numbering exit ended
      have final : finishIndexed f.ends newNode run.body.queues.laterPending f.ownerDepth s.numbering
          run.body.numbering = some boundary := by
        rw [model.numbering,exactRun.model.numbering,exactRun.model.queues.pending]
        exact cut
      exact ⟨⟨run,boundary⟩,by simp [layerIndexed,swept,final],exactRun,exactSizes,sameExit,parentCount,rangeBound,units,pays⟩

structure Suffix (α : Type) where
  run : Run α
  exit : LevelExit
  levels : Nat
  edits : Nat

def suffixIndexed (succ : α → List α) (r : α) (newNode : Bool) :
    Nat → Nat → Nat → Nat → Array Nat → IndexedBody α → (α → Nat) → Option (Suffix α)
  | 0, _, _, _, _, _, _ => none
  | fuel+1, first, last, depth, ends, s, sizes => do
    let now ← layerIndexed succ r newNode first last depth ends s sizes
    let exit := now.boundary.exit
    if exit.action = .keepGoing then
      let next := {now.run.body with queues := rotateIndexed now.run.body.queues}
      let rest ← suffixIndexed succ r newNode fuel exit.first exit.last exit.depth exit.ends next now.run.sizes
      return ⟨joinRuns now.run rest.run (now.boundary.units+12),rest.exit,rest.levels+1,now.boundary.edits+rest.edits⟩
    else return ⟨{now.run with units := now.run.units+now.boundary.units},exit,1,now.boundary.edits⟩

def SuffixBudget (out : Suffix α) : Prop :=
  out.run.units ≤ 81*out.run.children+48*out.run.adjacency+51*out.run.parents+37*out.levels+out.edits

theorem suffix_refines (succ : α → List α) (r : α) (newNode : Bool) (fuel : Nat) (f : Frame α)
    (s : IndexedBody α) (model : BodyMatch s f.state) (marked : Marked f.state.queues)
    (out : LayerReturn α) (executed : runSuffix succ r newNode fuel f = some out) :
    ∃ ret, suffixIndexed succ r newNode fuel f.first f.last f.ownerDepth f.ends s f.sizes = some ret ∧
      BodyMatch ret.run.body out.raw.cursor.body.state ∧ Marked out.raw.cursor.body.state.queues ∧
      ret.run.sizes = out.raw.sizes ∧ ret.exit = out.exit ∧ SuffixBudget ret ∧
      Pays s.queues ret.run.body.queues ret.run.units := by
  induction fuel generalizing f s out with
  | zero => simp [runSuffix] at executed
  | succ fuel ih =>
    cases current : runLayer succ r newNode f with
    | none => simp [runSuffix,current] at executed
    | some head =>
      obtain ⟨now,swept,related,sameSizes,exactExit,_,rangeBound,boundaryUnits,headPays⟩ :=
        layer_refines succ r newNode f s model marked head current
      by_cases more : head.exit.action = .keepGoing
      · have continued : runSuffix succ r newNode fuel (nextFrame head) = some out := by
          simpa [runSuffix,current,ite_eq_left more] using executed
        let next := {now.run.body with queues := rotateIndexed now.run.body.queues}
        have nextModel : BodyMatch next (nextFrame head).state :=
          ⟨related.model.tree,related.model.numbering,rotate_refines _ _ related.model.queues⟩
        have nextMarked : Marked (nextFrame head).state.queues := rotate_marked _ related.marked
        obtain ⟨rest,finished,post,postMarked,sizes,exit,tailBound,tailPays⟩ :=
          ih (nextFrame head) next nextModel nextMarked out continued
        refine ⟨⟨joinRuns now.run rest.run (now.boundary.units+12),rest.exit,rest.levels+1,now.boundary.edits+rest.edits⟩,
          ?_,post,postMarked,sizes,exit,?_,?_⟩
        · have progressed : suffixIndexed succ r newNode fuel head.exit.first head.exit.last head.exit.depth
              head.exit.ends next head.raw.sizes = some rest := finished
          simp [suffixIndexed,swept,exactExit,ite_eq_left more,sameSizes,← show next =
            {now.run.body with queues := rotateIndexed now.run.body.queues} from rfl,progressed]
        · unfold RangeBudget at rangeBound
          unfold SuffixBudget at tailBound ⊢
          simp only [joinRuns]
          omega
        · have rotated : Pays now.run.body.queues rest.run.body.queues rest.run.units := by
            unfold Pays at tailPays ⊢
            change journalTotal rest.run.body.queues ≤
              journalTotal (rotateIndexed now.run.body.queues)+rest.run.units at tailPays
            rw [rotate_journal] at tailPays
            exact tailPays
          exact pays_join headPays rotated (Nat.le_add_right _ _)
      · have shape : head = out := by simpa [runSuffix,current,ite_eq_right more] using executed
        subst out
        refine ⟨⟨{now.run with units := now.run.units+now.boundary.units},now.boundary.exit,1,now.boundary.edits⟩,
          ?_,related.model,related.marked,sameSizes,exactExit,?_,pays_weaken headPays (Nat.le_add_right _ _)⟩
        · simp [suffixIndexed,swept,exactExit,ite_eq_right more]
        · unfold RangeBudget at rangeBound
          unfold SuffixBudget
          change now.run.units+now.boundary.units ≤
            81*now.run.children+48*now.run.adjacency+51*now.run.parents+37*1+now.boundary.edits
          omega

end DynamicLexBFS.OrdinaryBFSIndexedInsertionSuffix
