module
public import VirtualCleanupInput

@[expose] public section

/-! One concrete selective tree update: head correction, first-hit suffix
edits and leaf-safe cleanup. Its normalized fields equal the established
logical update, and its selected operation count is suffix-sensitive.
The complete entry consumes the head prepared before index replacement. -/
namespace DynamicLexBFS.VirtualSelectiveFields
open Completion ActualDistances IndexedCost
variable {α : Type} [DecidableEq α]

def complete (r : α) (T : Nat) (head : VirtualTree.State α × Nat) (succ : α → List α)
    (position : PositionStore.Store α) (suffix oldPost : List α) : VirtualTree.State α × Nat :=
  let resumed := VirtualBeforeCleanup.complete r T head succ position suffix
  let cleaned := VirtualCleanupRun.run r resumed.1.visited oldPost.reverse resumed.1.fields.tree
  (cleaned.1,resumed.2+cleaned.2+2*oldPost.length+4)

def finish (ins : Bool) (r : α) (state : AuxCore.State α) (tree : VirtualTree.State α)
    (x y : α) (succ pred : α → List α) (position : PositionStore.Store α) (suffix oldPost : List α) :
    VirtualTree.State α × Nat :=
  complete r ((state.base.core.globalOrder.position x).getD 0)
    (VirtualHeadProgram.run ins r state.base.core.globalOrder.position tree x y pred)
    succ position suffix oldPost

theorem correct_cost (ins : Bool) (E : α → α → Bool) (r x y : α) (V pre post suffix : List α)
    (state : AuxCore.State α) (tree : VirtualTree.State α) (succ pred : α → List α)
    (position : PositionStore.Store α) (d : α → Nat)
    (hm : AuxCore.Model E r V (pre ++ x :: post) state) (ht : VirtualTree.Model r tree)
    (hf : VirtualTree.fields r tree = state.values)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∉ pre ++ [x]) (ha : E x y = !ins)
    (ho : RootedOrder (Dynamic.update ins E x y) r V ((pre ++ [x]) ++ suffix))
    (hd : ShortestOn (Dynamic.update ins E x y) r ((pre ++ [x]) ++ suffix) d)
    (hp : PrefixVisited.Positions position ((pre ++ [x]) ++ suffix))
    (hsucc : ∀ p v, v ∈ succ p ↔ Dynamic.update ins E x y p v = true)
    (hpred : ∀ p, p ∈ pred y ↔ Dynamic.update ins E x y p y = true) :
    VirtualTree.Model r (finish ins r state tree x y succ pred position suffix post).1 ∧
      AuxFields.Model (VirtualTree.fields r (finish ins r state tree x y succ pred position suffix post).1)
        ((pre ++ [x]) ++ suffix) (ParentState.first (Dynamic.update ins E x y) r ((pre ++ [x]) ++ suffix)) d ∧
      VirtualTree.fields r (finish ins r state tree x y succ pred position suffix post).1 =
        (SelectiveFields.finish ins state x y succ pred position suffix post).1 ∧
      (finish ins r state tree x y succ pred position suffix post).2 ≤
        47*mass (fun p => (succ p).length) suffix+10*(pred y).length+2*suffix.length+33*post.length+50 := by
  let T := (state.base.core.globalOrder.position x).getD 0
  let Enew := Dynamic.update ins E x y
  let order := (pre ++ [x]) ++ suffix
  let resumed := VirtualBeforeCleanup.run ins r state.base.core.globalOrder.position tree x y succ pred position suffix
  let cleaned := VirtualCleanupRun.run r resumed.1.visited post.reverse resumed.1.fields.tree
  have hb := VirtualBeforeCleanup.correct_cost ins E r x y V pre post suffix state tree succ pred position d
    hm ht hf hr hn hy ha ho hd hp hsucc hpred
  have hselected := FirstHitFrame.selected_fields Enew r V order d position T
    (VirtualFirstHit.project r resumed.1.fields) hr hn ho hd hb.1.view hb.1.ready
    (VirtualTree.root_normalized r resumed.1.fields.tree hb.1.tree)
  have hvalues : VirtualTree.fields r resumed.1.fields.tree =
      (VirtualBeforeCleanup.reference ins state x y succ pred position suffix).1.fields.fields :=
    congrArg (fun s : FirstHitResume.State α => s.fields.fields) hb.2.1
  have hvisited : resumed.1.visited =
      (VirtualBeforeCleanup.reference ins state x y succ pred position suffix).1.visited :=
    congrArg (fun s : FirstHitResume.State α => s.visited) hb.2.1
  have hinput := VirtualCleanupInput.invariant ins E r x y V pre post suffix state resumed.1.fields.tree
    succ pred position T d hm hb.1.tree ho hsucc hpred hvalues hselected
  have hnOld : ((pre ++ [x]) ++ post).Nodup := by
    simpa only [List.append_assoc,List.singleton_append] using hm.core.core.rooted.2.1
  have hsorted : post.reverse.Pairwise (fun a b => (pre ++ x :: post).idxOf b < (pre ++ x :: post).idxOf a) := by
    simpa only [List.append_assoc,List.singleton_append] using VirtualOldRanks.reverse_suffix (pre ++ [x]) post hnOld
  have hroot : r ∈ order := List.mem_append_left _ (HeadFields.root_in_cut E r x V pre post hm.core.core.rooted)
  have hc := VirtualCleanupRun.correct_cost r resumed.1.visited (fun v => (pre ++ x :: post).idxOf v)
    order post.reverse resumed.1.fields.tree hinput hroot hb.1.seen hsorted
  have hfields : VirtualTree.fields r cleaned.1 =
      (SelectiveFields.finish ins state x y succ pred position suffix post).1 := by
    rw [hc.2.1,hvisited,hvalues]
    rfl
  have hlogical := SelectiveFields.correct_cost ins E r x y V pre post suffix state succ pred position d
    hm hr hn hy ha ho hd hp hsucc hpred
  have hmodel : AuxFields.Model (VirtualTree.fields r cleaned.1) order (ParentState.first Enew r order) d := by
    rw [hfields]
    exact hlogical.1
  have hout : finish ins r state tree x y succ pred position suffix post =
      (cleaned.1,resumed.2+cleaned.2+2*post.length+4) := rfl
  rw [hout]
  refine ⟨hc.1.valid,hmodel,hfields,?_⟩
  have hresumeCost := hb.2.2
  have hcleanupCost := hc.2.2
  change resumed.2 ≤ 47*mass (fun p => (succ p).length) suffix+10*(pred y).length+2*suffix.length+46 at hresumeCost
  change cleaned.2 ≤ 31*post.reverse.length at hcleanupCost
  rw [List.length_reverse] at hcleanupCost
  omega

end DynamicLexBFS.VirtualSelectiveFields
