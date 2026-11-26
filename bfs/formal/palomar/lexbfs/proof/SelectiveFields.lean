module
public import HeadProgram

@[expose] public section

/-! Compose the selective head edit, outgoing first-hit scan, and cleanup
of newly unreachable old suffix vertices. The input suffix and position
index are the outputs of the maintained order procedure. No new parent or
level values are supplied to the executable field program. -/
namespace DynamicLexBFS.SelectiveFields
open Completion ActualDistances IndexedCost
variable {α : Type} [DecidableEq α]

def initial (position : PositionStore.Store α) (T : Nat) (fields : AuxFields.State α) : FirstHitResume.State α :=
  ⟨FirstHitStore.initial fields,PrefixVisited.prefixFlag position T⟩

def complete (T : Nat) (head : AuxFields.State α × Nat) (succ : α → List α)
    (position : PositionStore.Store α) (suffix oldPost : List α) : AuxFields.State α × Nat :=
  let resumed := FirstHitResume.run position T succ suffix (initial position T head.1)
  let cleaned := FirstHitCleanup.run resumed.1.visited oldPost.reverse resumed.1.fields.fields
  (cleaned.1,head.2+resumed.2+cleaned.2+2*oldPost.length+4)

def finish (ins : Bool) (state : AuxCore.State α) (x y : α) (succ pred : α → List α)
    (position : PositionStore.Store α) (suffix oldPost : List α) : AuxFields.State α × Nat :=
  complete ((state.base.core.globalOrder.position x).getD 0)
    (HeadProgram.run ins state x y pred) succ position suffix oldPost

theorem correct_cost (ins : Bool) (E : α → α → Bool) (r x y : α) (V pre post suffix : List α)
    (state : AuxCore.State α) (succ pred : α → List α) (position : PositionStore.Store α)
    (d : α → Nat) (hm : AuxCore.Model E r V (pre ++ x :: post) state)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∉ pre ++ [x]) (ha : E x y = !ins)
    (ho : RootedOrder (Dynamic.update ins E x y) r V ((pre ++ [x]) ++ suffix))
    (hd : ShortestOn (Dynamic.update ins E x y) r ((pre ++ [x]) ++ suffix) d)
    (hp : PrefixVisited.Positions position ((pre ++ [x]) ++ suffix))
    (hsucc : ∀ p v, v ∈ succ p ↔ Dynamic.update ins E x y p v = true)
    (hpred : ∀ p, p ∈ pred y ↔ Dynamic.update ins E x y p y = true) :
    AuxFields.Model (finish ins state x y succ pred position suffix post).1 ((pre ++ [x]) ++ suffix)
        (ParentState.first (Dynamic.update ins E x y) r ((pre ++ [x]) ++ suffix)) d ∧
      (finish ins state x y succ pred position suffix post).2 ≤
        17*mass (fun p => (succ p).length) suffix+10*(pred y).length+2*suffix.length+6*post.length+16 := by
  let kept := pre ++ [x]
  let Enew := Dynamic.update ins E x y
  let head := HeadProgram.run ins state x y pred
  let start := initial position kept.length head.1
  let resumed := FirstHitResume.run position kept.length succ suffix start
  let cleaned := FirstHitCleanup.run resumed.1.visited post.reverse resumed.1.fields.fields
  have hpos := GlobalOrder.pivot_position state.base.core.globalOrder pre post x hm.core.core.globalOrder
  have hT : pre.length+1 = kept.length := by simp [kept]
  have hold : AuxCore.Model E r V (kept ++ post) state := by
    simpa only [kept,List.append_assoc,List.singleton_append] using hm
  have hroot : r ∈ kept := HeadFields.root_in_cut E r x V pre post hm.core.core.rooted
  have hhead := HeadProgram.correct_cost ins E r x y V pre post state pred hm hy ha hpred
  have hlevels := HeadProgram.ready ins E r x y V pre post suffix state pred d hm hy ha hr hn hpred ho hd
  have htransport := FirstHitCut.initial_view state.base.core.globalOrder.position position kept post suffix head.1
    hold.core.core.globalOrder.2.1 hp hold.core.core.rooted.2.1 ho.2.1
  have hview : FirstHitStore.view position kept.length start.fields = ParentState.first Enew r kept := by
    change FirstHitStore.view position kept.length (FirstHitStore.initial head.1) = _
    rw [htransport]
    simpa only [← hT,head,Enew,kept] using hhead.1
  have hready : SettledLevels.Ready r (FirstHitStore.view position kept.length start.fields) start.fields.fields d := by
    change SettledLevels.Ready r (FirstHitStore.view position kept.length (FirstHitStore.initial head.1)) head.1 d
    rw [htransport]
    simpa only [← hT,head] using hlevels
  have hseen : IndexedReach.Seen start.visited kept := FirstHitCut.initial_seen position kept suffix hp ho.2.1
  have hmStart : FirstHitStore.Marked start.fields := FirstHitStore.initial_marked head.1
  have hc := FirstHitResume.correct_cost Enew r V kept suffix d position kept.length succ start
    hr hn ho hd hroot hseen hmStart hview hready hsucc
  have hrootParent : resumed.1.fields.fields.parent r = none := by
    have hry : r ≠ y := fun he => hy (he ▸ hroot)
    have hf := HeadProgram.frame ins state x y r pred hry
    have hOldRoot : state.values.parent r = none := by
      rw [SelectiveParentView.parent_total E r V (pre ++ x :: post) state hm]
      simp [ParentState.first]
    have hvisit : start.visited r = true := (hseen r).mpr hroot
    exact (FirstHitFrame.resume_visited_fields position kept.length succ r suffix start hvisit).1.trans
      (hf.1.trans hOldRoot)
  have hselected := FirstHitFrame.selected_fields Enew r V (kept ++ suffix) d position kept.length
    resumed.1.fields hr hn ho hd hc.2.2.1 hc.2.2.2.1 hrootParent
  have houtside : ∀ v, v ∉ kept ++ suffix → v ∉ post.reverse →
      resumed.1.fields.fields.parent v = none ∧ resumed.1.fields.fields.level v = none := by
    intro v hnew hpost
    have hpost' : v ∉ post := by simpa only [List.mem_reverse] using hpost
    have hkeep : v ∉ kept := fun hv => hnew (List.mem_append_left _ hv)
    have holdv : v ∉ pre ++ x :: post := by
      have hh : v ∉ kept ++ post := by
        intro hv
        exact (List.mem_append.mp hv).elim hkeep hpost'
      simpa only [kept,List.append_assoc,List.singleton_append] using hh
    have hframe := FirstHitFrame.resume_outside position kept.length succ v suffix start
      (FirstHitFrame.unreachable_rows Enew r v V kept suffix succ ho hsucc hnew)
    have hheadFrame := HeadProgram.outside ins E r x y v V pre post suffix state pred hm ha ho holdv hnew
    exact ⟨hframe.1.trans hheadFrame.1,hframe.2.trans hheadFrame.2⟩
  have hclean := FirstHitCleanup.model resumed.1.visited post.reverse (kept ++ suffix) resumed.1.fields.fields
    (ParentState.first Enew r (kept ++ suffix)) d hc.1 hselected houtside
  have hout : finish ins state x y succ pred position suffix post =
      (cleaned.1,head.2+resumed.2+cleaned.2+2*post.length+4) := by
    simp only [finish,hpos,Option.getD_some,hT]
    rfl
  rw [hout]
  refine ⟨hclean,?_⟩
  have hheadCost := hhead.2
  have hresumeCost := hc.2.2.2.2
  have hcleanupCost := FirstHitCleanup.charge resumed.1.visited post.reverse resumed.1.fields.fields
  change head.2 ≤ 10*(pred y).length+12 at hheadCost
  change resumed.2 ≤ 17*mass (fun p => (succ p).length) suffix+2*suffix.length at hresumeCost
  change cleaned.2 ≤ 4*post.reverse.length at hcleanupCost
  rw [List.length_reverse] at hcleanupCost
  omega

end DynamicLexBFS.SelectiveFields
