module
public import SelectiveDeadFields

@[expose] public section

/-! Compose the concrete head correction with the concrete first-hit
suffix program. Head edits read the old index; resumption reads the new
maintained index. No old full-index copy or new parent map is an input. -/
namespace DynamicLexBFS.VirtualBeforeCleanup
open Completion ActualDistances IndexedCost
variable {α : Type} [DecidableEq α]

def initial (position : PositionStore.Store α) (T : Nat) (tree : VirtualTree.State α) :
    VirtualFirstHitResume.State α := ⟨⟨tree,fun _ => false⟩,PrefixVisited.prefixFlag position T⟩

def complete (r : α) (T : Nat) (head : VirtualTree.State α × Nat)
    (succ : α → List α) (position : PositionStore.Store α) (suffix : List α) :
    VirtualFirstHitResume.State α × Nat :=
  let resumed := VirtualFirstHitResume.run r position T succ suffix (initial position T head.1)
  (resumed.1,head.2+resumed.2+4)

def run (ins : Bool) (r : α) (oldPosition : PositionStore.Store α) (tree : VirtualTree.State α)
    (x y : α) (succ pred : α → List α) (position : PositionStore.Store α) (suffix : List α) :
    VirtualFirstHitResume.State α × Nat :=
  complete r ((oldPosition x).getD 0) (VirtualHeadProgram.run ins r oldPosition tree x y pred)
    succ position suffix

def reference (ins : Bool) (state : AuxCore.State α) (x y : α) (succ pred : α → List α)
    (position : PositionStore.Store α) (suffix : List α) : FirstHitResume.State α × Nat :=
  let T := (state.base.core.globalOrder.position x).getD 0
  FirstHitResume.run position T succ suffix
    (SelectiveFields.initial position T (HeadProgram.run ins state x y pred).1)

structure Valid (E : α → α → Bool) (r : α) (order : List α) (d : α → Nat)
    (position : PositionStore.Store α) (T : Nat) (state : VirtualFirstHitResume.State α) : Prop where
  tree : VirtualTree.Model r state.fields.tree
  seen : IndexedReach.Seen state.visited order
  marked : FirstHitStore.Marked (VirtualFirstHit.project r state.fields)
  view : FirstHitStore.view position T (VirtualFirstHit.project r state.fields) = ParentState.first E r order
  ready : SettledLevels.Ready r (FirstHitStore.view position T (VirtualFirstHit.project r state.fields))
    (VirtualFirstHit.project r state.fields).fields d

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
    Valid (Dynamic.update ins E x y) r ((pre ++ [x]) ++ suffix) d position
        ((state.base.core.globalOrder.position x).getD 0)
        (run ins r state.base.core.globalOrder.position tree x y succ pred position suffix).1 ∧
      VirtualFirstHitResume.project r
        (run ins r state.base.core.globalOrder.position tree x y succ pred position suffix).1 =
        (reference ins state x y succ pred position suffix).1 ∧
      (run ins r state.base.core.globalOrder.position tree x y succ pred position suffix).2 ≤
        47*mass (fun p => (succ p).length) suffix+10*(pred y).length+2*suffix.length+46 := by
  let kept := pre ++ [x]
  let Enew := Dynamic.update ins E x y
  let head := HeadProgram.run ins state x y pred
  let rawHead := VirtualHeadProgram.run ins r state.base.core.globalOrder.position tree x y pred
  let start := initial position kept.length rawHead.1
  let resumed := VirtualFirstHitResume.run r position kept.length succ suffix start
  have hpos := GlobalOrder.pivot_position state.base.core.globalOrder pre post x hm.core.core.globalOrder
  have hT : (state.base.core.globalOrder.position x).getD 0 = kept.length := by
    simp only [hpos,Option.getD_some,kept,List.length_append,List.length_singleton]
  have hold : AuxCore.Model E r V (kept ++ post) state := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hm
  have hroot : r ∈ kept := HeadFields.root_in_cut E r x V pre post hm.core.core.rooted
  have hh := VirtualHeadProgram.correct_cost ins E r x y V pre post state tree pred hm ht hf hy hpred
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
  have hc := VirtualFirstHitResume.indexed_correct_cost Enew r V kept suffix d position succ start
    hr hn ho hd hroot hseen hmarked hview hready hsucc hh.1 hp
  have hlogical := FirstHitResume.correct_cost Enew r V kept suffix d position kept.length succ
    (VirtualFirstHitResume.project r start) hr hn ho hd hroot hseen hmarked hview hready hsucc
  rw [← hc.2.1] at hlogical
  have hout : run ins r state.base.core.globalOrder.position tree x y succ pred position suffix =
      (resumed.1,rawHead.2+resumed.2+4) := by
    simp only [run,hT]
    rfl
  rw [hout,hT]
  refine ⟨⟨hc.1,hlogical.1,hlogical.2.1,hlogical.2.2.1,hlogical.2.2.2.1⟩,?_,?_⟩
  · change VirtualFirstHitResume.project r resumed.1 = _
    rw [hc.2.1,hstart]
    simp only [reference,hT]
    rfl
  · have hheadCost := hh.2.2
    have hresumeCost := hc.2.2
    change rawHead.2 ≤ 10*(pred y).length+42 at hheadCost
    change resumed.2 ≤ 47*mass (fun p => (succ p).length) suffix+2*suffix.length at hresumeCost
    omega

end DynamicLexBFS.VirtualBeforeCleanup
