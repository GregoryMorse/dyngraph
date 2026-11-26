module
public import PaperBoundaryFillMean
public import PaperDeferredOrderMean

@[expose] public section

set_option maxRecDepth 2048

/-! D4.2 / LEX:lem:levels, LEX:thm:correct, LEX:thm:complexity.
Finish rank, links and level boundaries from the emitted order and the
repaired tree. The installed position dictionary stays in the caller. -/
namespace DynamicLexBFS.PaperWholeSpaceActiveFinish
open Completion ActualDistances PaperHashBuckets PaperLinearCursor PaperVerifierMeter

structure Output where
  tree : PaperTreeWordState.State
  links : OrderLinks.Store Nat
  rank : RankStore.Store Nat
  bounds : BoundaryArray.State
  count : Nat

def run {width : Nat} (bits r x T oldCount : Nat) (suffix : List Nat)
    (oldLinks : OrderLinks.Store Nat) (oldRank : RankStore.Store Nat) (oldBounds : BoundaryArray.State)
    (seed : PaperAffineHash.Seed width) (tree : PaperTreeWordState.State) : Result Output :=
  let trimmed := PaperBoundaryProgram.trim oldBounds T
  let levels := PaperRequestProgram.run seed
    (PaperBoundaryFillMean.program width bits r trimmed.value x (T+1) suffix) tree.tables.scalar
  let rank := PaperOuterModel.rankReplace oldRank T oldCount suffix
  let links := PaperDeferredOrderMean.links oldLinks x suffix
  let count := PaperRecordingRecord.count suffix
  ⟨⟨{tree with tables := {tree.tables with scalar := levels.value.2}},links.value,rank.value,levels.value.1,T+count.value⟩,
    units trimmed+units levels+units rank+units links+units count+128,0⟩

theorem run_returns {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool)
    (r x y : Nat) (V pre before after : List Nat) (old : CircularCore.State Nat)
    (oldBounds : BoundaryArray.State) (oldModel : CircularCore.Model E r V (pre++x::before) old)
    (boundaryModel : BoundaryArray.Model oldBounds (BoundaryTrace.build r
      (LevelValues.level (CircularCore.project r old)) (pre++x::before)))
    (hr : r∈V) (hn : V.Nodup) (hy : y∉pre++[x])
    (closed : Closed (Dynamic.update ins E x y) V)
    (rooted : RootedOrder (Dynamic.update ins E x y) r V ((pre++[x])++after))
    (tree : CircularTree.State Nat) (d : Nat → Nat)
    (shortest : ShortestOn (Dynamic.update ins E x y) r ((pre++[x])++after) d)
    (fields : AuxFields.Model (CircularTree.fields r tree) ((pre++[x])++after)
      (ParentState.first (Dynamic.update ins E x y) r ((pre++[x])++after)) d)
    (records : PaperTreeWordState.Records) (cursors : PaperTreeWordState.Cursors) (bounds : Nat → Option Nat)
    (current : PaperAffineHash.Seed width → PaperTreeWordState.State)
    (actual : ∀ seed,PaperTreeWordState.Post bits seed records cursors (current seed) tree
      (fun _ => false) (fun _ => false) bounds)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (labels : ∀ v∈V,v<2^bits)
    (room : records.scalar.length+2*after.length<2^(width-2)) :
    let kept := pre++[x]
    let latest := kept++after
    let core := old.base.core.globalOrder
    let call := fun seed => run bits r x kept.length core.count after core.links old.base.rank oldBounds seed (current seed)
    ∃ nextCursor,
      (∀ seed,PaperTreeWordState.Post bits seed records {cursors with scalar := nextCursor} (call seed).value.tree tree
        (fun _ => false) (fun _ => false) bounds ∧
        OrderLinks.Model (call seed).value.links latest ∧ RankStore.Model (call seed).value.rank latest ∧
        BoundaryArray.Model (call seed).value.bounds (BoundaryTrace.build r (fun v => (tree.level v).getD 0) latest) ∧
        (call seed).value.count=latest.length ∧
        (call seed).value.links=(OrderLinks.replace core.links x after).1 ∧
        (call seed).value.rank=(RankStore.replace old.base.rank kept.length core.count after).1 ∧
        (call seed).value.bounds=(PaperBoundaryProgram.run r (fun v => (tree.level v).getD 0)
          (PaperBoundaryProgram.trim oldBounds kept.length).value x (kept.length+1) after).value) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤2097152*(before.length+after.length+1)*PaperAffineHash.samples width := by
  let kept := pre++[x]
  let E' := Dynamic.update ins E x y
  let core := old.base.core.globalOrder
  let oldLevel := LevelValues.level (CircularCore.project r old)
  let level := fun v => (tree.level v).getD 0
  have oldOrder : RootedOrder E r V (kept++before) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using oldModel.core.core.core.rooted
  have head : kept.head?=some r := BoundaryPrefix.head_prefix r kept before (by simp [kept]) oldOrder.1
  have model : BoundaryArray.Model oldBounds (BoundaryTrace.build r oldLevel (kept++before)) := by
    simpa only [oldLevel,kept,List.append_assoc,List.singleton_append] using boundaryModel
  let trim := PaperBoundaryProgram.trim oldBounds kept.length
  have cut := BoundaryPrefix.trim_prefix r oldLevel kept before oldBounds head model
  have sem := PaperBoundaryProgram.trim_refines oldBounds kept.length
  have stable := SettledLevels.prefix_levels ins E r x y V pre before after (CircularCore.project r old) d
    oldModel.core hy hr hn rooted shortest
  have sameLevel (v) (hv : v∈kept) : oldLevel v=level v := by
    have value := fields.2 v
    rw [ite_eq_left (List.mem_append_left _ hv)] at value
    change tree.level v=some (d v) at value
    change oldLevel v=(tree.level v).getD 0
    rw [value,Option.getD_some]
    exact stable v hv
  have trimmed : BoundaryArray.Model trim.value (BoundaryTrace.build r level kept) := by
    rw [←BoundaryTrace.build_congr r oldLevel level kept sameLevel]
    rw [show trim.value=_ from sem.1]
    exact cut.1
  have latestV : kept++after⊆V := fun v hv => reachable_in E' r V closed hr v ((rooted.2.2.1 v).mpr hv)
  have xFits : x<2^bits := labels x (latestV (List.mem_append_left _ (by simp [kept])))
  have suffixFits : ∀ v∈after,v<2^bits := fun v hv => labels v (latestV (List.mem_append_right _ hv))
  let client := PaperBoundaryFillMean.program width bits r trim.value x (kept.length+1) after
  let view := PaperRequestProgram.meaning client cursors.scalar records.scalar
  let fill := fun seed => PaperRequestProgram.run seed client (current seed).tables.scalar
  let probe := PaperAffineHash.sample width 0 0
  have law := PaperBoundaryFillMean.correct_mean bits r x (kept.length+1) after trim.value tree
    (fun _ => false) (fun _ => false) bounds records.scalar cursors.scalar (fun seed => (current seed).tables.scalar)
    (fun seed => (actual seed).dictionaries.scalar) (fun seed => (actual seed).control.scalar)
    (actual probe).represented.scalar hw hb xFits suffixFits room
  have last : BoundaryTrace.last r kept=x := BoundaryTrace.last_singleton r pre x
  have boundary := (BoundaryResume.run_correct_cost r level kept after trim.value head trimmed).1
  rw [last] at boundary
  have emitted := PaperBoundaryProgram.run_refines r level trim.value x (kept.length+1) after
  have modeled (seed) : BoundaryArray.Model (fill seed).value.1 (BoundaryTrace.build r level (kept++after)) := by
    change BoundaryArray.Model (PaperRequestProgram.run seed client (current seed).tables.scalar).value.1 _
    rw [(law.2.1 seed).2.2,emitted.1]
    exact boundary
  have orderModel : OrderCore.Model E r V (pre++x::before) old.base.core := oldModel.core.core.core
  have oldGlobal := orderModel.globalOrder
  have orderLinks : OrderLinks.Model core.links (kept++before) := by
    simpa only [core,kept,List.append_assoc,List.singleton_append] using oldGlobal.1
  have rankModel : RankStore.Model old.base.rank (kept++before) := by
    have ranked : RankStore.Model old.base.rank (pre++x::before) := oldModel.core.core.rank
    simpa only [kept,List.append_assoc,List.singleton_append] using ranked
  have count : core.count=(kept++before).length :=
    by simpa only [core,kept,List.append_assoc,List.singleton_append] using oldGlobal.2.2
  let linked := PaperDeferredOrderMean.links core.links x after
  let ranked := PaperOuterModel.rankReplace old.base.rank kept.length core.count after
  have linkLaw := PaperDeferredOrderMean.links_correct core.links x after
  have linkModel : OrderLinks.Model linked.value (kept++after) := by
    rw [show linked.value=_ from linkLaw.1]
    simpa only [kept,List.append_assoc,List.singleton_append] using (OrderLinks.replace_correct_cost core.links x pre before after
      (by simpa only [kept,List.append_assoc,List.singleton_append] using orderLinks)
      (by simpa only [kept,List.append_assoc,List.singleton_append] using rooted.2.1)).1
  have rankLaw := PaperOuterModel.rankReplace_refines old.base.rank kept.length core.count after
  have replacing := RankStore.replace_correct_cost old.base.rank kept before after rankModel
  have newRank : RankStore.Model ranked.value (kept++after) := by
    rw [show ranked.value=_ from rankLaw.1,count]
    simpa only [List.length_append] using replacing.1
  let counted := PaperRecordingRecord.count after
  have countLaw := PaperRecordingRecord.count_refines after
  have countedEq : counted.value=after.length := by rw [show counted.value=_ from countLaw.1,GraphMeasure.count_correct_cost]
  refine ⟨view.cursor,?_,?_⟩
  · intro seed
    change PaperTreeWordState.Post bits seed records {cursors with scalar := view.cursor}
      {(current seed) with tables := {(current seed).tables with scalar := (fill seed).value.2}} tree
      (fun _ => false) (fun _ => false) bounds ∧ OrderLinks.Model linked.value (kept++after) ∧
      RankStore.Model ranked.value (kept++after) ∧ BoundaryArray.Model (fill seed).value.1
        (BoundaryTrace.build r level (kept++after)) ∧ kept.length+counted.value=(kept++after).length ∧
        linked.value=(OrderLinks.replace core.links x after).1 ∧
        ranked.value=(RankStore.replace old.base.rank kept.length core.count after).1 ∧
        (fill seed).value.1=(PaperBoundaryProgram.run r level trim.value x (kept.length+1) after).value
    have held := actual seed
    have paid := law.2.1 seed
    exact ⟨⟨⟨held.dictionaries.children,held.dictionaries.roots,paid.1⟩,
      ⟨held.control.children,held.control.roots,paid.2.1⟩,held.represented,held.native⟩,
      linkModel,newRank,modeled seed,(by rw [countedEq]; exact List.length_append.symm),linkLaw.1,rankLaw.1,
      (law.2.1 seed).2.2⟩
  · have trimCost : units trim≤65536*(before.length+1) := by
      have h : units trim≤2048*((BoundaryTrim.trim oldBounds kept.length).2+1) := sem.2
      have k : (BoundaryTrim.trim oldBounds kept.length).2≤8*before.length+19 := cut.2
      omega
    have rankCost : units ranked≤2048*(before.length+after.length+1) := by
      have paid : units ranked≤128*((RankStore.replace old.base.rank kept.length core.count after).2+1) := rankLaw.2
      have bound : (RankStore.replace old.base.rank kept.length core.count after).2=2*before.length+2*after.length+2 := by
        rw [count.trans (show (kept++before).length=kept.length+before.length from List.length_append)]
        exact replacing.2
      rw [bound] at paid
      omega
    have countCost : units counted≤256*(after.length+1) := by
      have paid := countLaw.2
      change units counted≤_ at paid
      omega
    have cost : ∀ seed,units (run bits r x kept.length core.count after core.links old.base.rank oldBounds seed (current seed))=
        units (fill seed)+(units trim+units ranked+units linked+units counted+128) := by
      intro seed
      change units trim+units (fill seed)+units ranked+units linked+units counted+128+0=_
      omega
    change PaperAffineHash.mean (fun seed => units (run bits r x kept.length core.count after core.links old.base.rank
      oldBounds seed (current seed)))≤_
    rw [funext cost,PaperAffineHash.mean_add,PaperAffineHash.mean_constant,
      Nat.mul_comm (PaperAffineHash.samples width) (units trim+units ranked+units linked+units counted+128)]
    refine Nat.le_trans (Nat.add_le_add_right law.2.2 _) ?_
    rw [←Nat.add_mul]
    have linkCost : units linked≤2048*(after.length+1) := linkLaw.2
    apply Nat.mul_le_mul_right
    omega

end DynamicLexBFS.PaperWholeSpaceActiveFinish
