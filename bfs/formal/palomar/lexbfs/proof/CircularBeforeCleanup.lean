module
public import CircularHeadProgram
public import CircularFirstHitResume
public import VirtualBeforeCleanup

@[expose] public section

/-! Compose head correction with the circular suffix pass. All initial
mark, parent-view and level obligations are derived from the old model,
the changed graph and the computed new rooted order. -/
namespace DynamicLexBFS.CircularBeforeCleanup
open Completion ActualDistances IndexedCost
variable {α : Type} [DecidableEq α]

def initial (position : PositionStore.Store α) (T : Nat) (tree : CircularTree.State α) :
    CircularFirstHitResume.State α := ⟨⟨tree,fun _ => false⟩,PrefixVisited.prefixFlag position T⟩

def complete (r : α) (T : Nat) (head : CircularTree.State α × Nat)
    (succ : α → List α) (position : PositionStore.Store α) (suffix : List α) :
    CircularFirstHitResume.State α × Nat :=
  let resumed := CircularFirstHitResume.run r position T succ suffix (initial position T head.1)
  (resumed.1,head.2+resumed.2+4)

def run (ins : Bool) (r : α) (oldPosition : PositionStore.Store α) (tree : CircularTree.State α)
    (x y : α) (succ pred : α → List α) (position : PositionStore.Store α) (suffix : List α) :
    CircularFirstHitResume.State α × Nat :=
  complete r ((oldPosition x).getD 0) (CircularHeadProgram.run ins r oldPosition tree x y pred)
    succ position suffix

theorem refines (ins : Bool) (E : α → α → Bool) (r x y : α) (V pre post suffix : List α)
    (state : AuxCore.State α) (tree : CircularTree.State α) (reference : VirtualTree.State α)
    (succ pred : α → List α) (position : PositionStore.Store α) (d : α → Nat)
    (hm : AuxCore.Model E r V (pre ++ x :: post) state) (ht : VirtualTree.Model r reference)
    (hf : VirtualTree.fields r reference = state.values)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∉ pre ++ [x]) (ha : E x y = !ins)
    (ho : RootedOrder (Dynamic.update ins E x y) r V ((pre ++ [x]) ++ suffix))
    (hd : ShortestOn (Dynamic.update ins E x y) r ((pre ++ [x]) ++ suffix) d)
    (hp : PrefixVisited.Positions position ((pre ++ [x]) ++ suffix))
    (hsucc : ∀ p v, v ∈ succ p ↔ Dynamic.update ins E x y p v = true)
    (hpred : ∀ p, p ∈ pred y ↔ Dynamic.update ins E x y p y = true)
    (hrel : CircularTree.Related r tree reference) :
    CircularFirstHitResume.Related r
      (run ins r state.base.core.globalOrder.position tree x y succ pred position suffix).1
      (VirtualBeforeCleanup.run ins r state.base.core.globalOrder.position reference x y succ pred position suffix).1 ∧
      (run ins r state.base.core.globalOrder.position tree x y succ pred position suffix).2 ≤
        4*(VirtualBeforeCleanup.run ins r state.base.core.globalOrder.position reference x y succ pred position suffix).2 := by
  let kept := pre ++ [x]
  let Enew := Dynamic.update ins E x y
  let head := HeadProgram.run ins state x y pred
  let physicalHead := CircularHeadProgram.run ins r state.base.core.globalOrder.position tree x y pred
  let rawHead := VirtualHeadProgram.run ins r state.base.core.globalOrder.position reference x y pred
  let start := VirtualBeforeCleanup.initial position kept.length rawHead.1
  let physicalStart := initial position kept.length physicalHead.1
  let resumed := CircularFirstHitResume.run r position kept.length succ suffix physicalStart
  let oldResumed := VirtualFirstHitResume.run r position kept.length succ suffix start
  have hpos := GlobalOrder.pivot_position state.base.core.globalOrder pre post x hm.core.core.globalOrder
  have hT : (state.base.core.globalOrder.position x).getD 0 = kept.length := by
    simp only [hpos,Option.getD_some,kept,List.length_append,List.length_singleton]
  have hold : AuxCore.Model E r V (kept ++ post) state := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hm
  have hroot : r ∈ kept := HeadFields.root_in_cut E r x V pre post hm.core.core.rooted
  have hh := VirtualHeadProgram.correct_cost ins E r x y V pre post state reference pred hm ht hf hy hpred
  have hphysical := CircularHeadProgram.refines ins E r x y V pre post state tree reference pred hm ht hf hy hpred hrel
  have hhead := HeadProgram.correct_cost ins E r x y V pre post state pred hm hy ha hpred
  have hlevels := HeadProgram.ready ins E r x y V pre post suffix state pred d hm hy ha hr hn hpred ho hd
  have hstart : VirtualFirstHitResume.project r start = SelectiveFields.initial position kept.length head.1 := by
    change (⟨⟨VirtualTree.fields r rawHead.1,fun _ => false⟩,PrefixVisited.prefixFlag position kept.length⟩ : FirstHitResume.State α) = _
    rw [hh.2.1]
    rfl
  have hsf : VirtualFirstHit.project r start.fields = FirstHitStore.initial head.1 :=
    congrArg (fun s : FirstHitResume.State α => s.fields) hstart
  have htransport := FirstHitCut.initial_view state.base.core.globalOrder.position position kept post suffix head.1
    hold.core.core.globalOrder.2.1 hp hold.core.core.rooted.2.1 ho.2.1
  have hview : FirstHitStore.view position kept.length (VirtualFirstHit.project r start.fields) = ParentState.first Enew r kept := by
    rw [hsf,htransport]
    simpa only [kept,List.length_append,List.length_singleton,head,Enew] using hhead.1
  have hready : SettledLevels.Ready r (FirstHitStore.view position kept.length (VirtualFirstHit.project r start.fields))
      (VirtualFirstHit.project r start.fields).fields d := by
    rw [hsf]
    change SettledLevels.Ready r (FirstHitStore.view position kept.length (FirstHitStore.initial head.1)) head.1 d
    rw [htransport]
    simpa only [kept,List.length_append,List.length_singleton,head] using hlevels
  have hseen : IndexedReach.Seen start.visited kept := FirstHitCut.initial_seen position kept suffix hp ho.2.1
  have hmarked : FirstHitStore.Marked (VirtualFirstHit.project r start.fields) := by
    rw [hsf]
    exact FirstHitStore.initial_marked head.1
  have hinitial : CircularFirstHitResume.Related r physicalStart start := ⟨⟨hphysical.1,rfl⟩,rfl⟩
  have hcut := (hseen r).mpr hroot
  have hc := CircularFirstHitResume.refines Enew r V kept suffix d position kept.length succ
    physicalStart start hr hn ho hd hroot hseen hmarked hview hready hsucc hh.1 hcut hinitial
  have hout : run ins r state.base.core.globalOrder.position tree x y succ pred position suffix =
      (resumed.1,physicalHead.2+resumed.2+4) := by
    simp only [run,hT]
    rfl
  have href : VirtualBeforeCleanup.run ins r state.base.core.globalOrder.position reference x y succ pred position suffix =
      (oldResumed.1,rawHead.2+oldResumed.2+4) := by
    simp only [VirtualBeforeCleanup.run,hT]
    rfl
  rw [hout,href]
  refine ⟨hc.1,?_⟩
  have hheadCost : physicalHead.2 ≤ 4*rawHead.2 := hphysical.2
  have hresumeCost : resumed.2 ≤ 4*oldResumed.2 := hc.2
  change physicalHead.2+resumed.2+4 ≤ 4*(rawHead.2+oldResumed.2+4)
  omega

end DynamicLexBFS.CircularBeforeCleanup
