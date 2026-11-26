module
public import PaperWholeSpaceTreeSource
public import PaperCleanupTailSource

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 4500000

/-! D4.2 / LEX:lem:aux, LEX:lem:levels, LEX:thm:correct and LEX:thm:complexity.
The paid tree and level pass consumes the emitted suffix and installed
positions. Reverse cleanup consumes the emitted deletion list and the
same execution's done dictionary. -/
namespace DynamicLexBFS.PaperWholeSpaceTreeTail
open Completion ActualDistances IndexedCost PaperHashBuckets PaperLinearCursor
open PaperBankProgram PaperVerifierMeter PaperWholeSpaceBoundaryProgram

structure Output where
  index : PositionedReturn
  tree : PaperTreeWordState.State

def install (p : PositionedReturn) (pass : PaperFirstHitSuffixState.State)
    (cleanup : PaperCleanupRunMean.State) : Output :=
  let banks := put (put p.banks .outgoing pass.graph) .done cleanup.done
  ⟨{p with banks := banks, position := pass.replay.position},cleanup.tree⟩

def execute {width : Nat} (bits r T : Nat) (outgoing : PaperRowWordModel.Native)
    (seed : PaperAffineHash.Seed width) (old : Result PositionedReturn) (tree : PaperTreeWordState.State) :
    Result Output :=
  let p := old.value
  let pass := PaperSuffixMeanProgram.finish bits r T p.suffix seed ⟨⟨tree,p.position⟩,p.banks .outgoing,outgoing⟩
  let cleanup := PaperCleanupRunMean.run bits r p.dead seed ⟨pass.value.replay.tree,p.banks .done⟩
  ⟨install p pass.value cleanup.value,units old+units pass+units cleanup+128,0⟩

theorem fields_after_cleanup (r : Nat) (E : Nat → Nat → Bool)
    (selected dead : List Nat) (rank d : Nat → Nat) (visited : Nat → Bool) (before : VirtualTree.State Nat)
    (safe : VirtualCleanupInvariant.Invariant r rank selected dead before)
    (root : r∈selected) (seen : IndexedReach.Seen visited selected)
    (sorted : dead.Pairwise (fun a b => rank b<rank a))
    (fields : ∀ v∈selected,VirtualTree.parent r before v=ParentState.first E r selected v ∧
      before.level v=some (d v)) :
    let final := (VirtualCleanupRun.run r visited dead before).1
    AuxFields.Model (VirtualTree.fields r final) selected (ParentState.first E r selected) d := by
  let final := (VirtualCleanupRun.run r visited dead before).1
  have done := VirtualCleanupRun.correct_cost r visited rank selected dead before safe root seen sorted
  have values (v : Nat) :
      (VirtualTree.fields r final).parent v=(if v∈selected then ParentState.first E r selected v else none) ∧
      (VirtualTree.fields r final).level v=(if v∈selected then some (d v) else none) := by
    by_cases present : v∈selected
    · have on := (seen v).mpr present
      rw [show VirtualTree.fields r final=_ from done.2.1]
      have stayed := FirstHitCleanup.values visited dead (VirtualTree.fields r before) v
      rw [stayed.1,stayed.2]
      simpa only [on,Bool.true_eq_false,and_false,ite_false,ite_eq_left present,VirtualTree.fields] using fields v present
    · have off : final.present v=false := by
        cases h : final.present v with
        | false => rfl
        | true => exact False.elim (present (((done.1.support v).mp h).elim id (by simp)))
      have parents := VirtualTree.absent_parent r final done.1.valid v off
      have level := VirtualTree.absent_level r final done.1.valid v off
      simp only [VirtualTree.fields,VirtualTree.parent,parents,level,ite_eq_right present,and_self]
  exact ⟨fun v => (values v).1,fun v => (values v).2⟩

theorem execute_with_tree {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre before after dead : List Nat) (old : CircularCore.State Nat) (graph : PaperGraphIndex.State Nat)
    (current : LeafMachine.State Nat) (history : History.Tree Nat)
    (oldModel : CircularCore.Model E r V (pre++pivot::before) old)
    (edited : PaperGraphIndex.Model (Dynamic.update ins E pivot y) graph)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (target : y∉pre++[pivot]) (edge : E pivot y = !ins)
    (closed : Closed (Dynamic.update ins E pivot y) V)
    (rooted : RootedOrder (Dynamic.update ins E pivot y) r V ((pre++[pivot])++after))
    (logical : LeafMachine.Model current ((pre++[pivot])++after) history)
    (ordered : dead=before.reverse.filter (fun v => decide (v∉after)))
    (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors) (bounds : Nat → Option Nat)
    (live : List Nat) (records : Records) (cursors : Cursors) (positions : List Entry) (pc : Cursor)
    (first : PaperAffineHash.Seed width → Result PositionedReturn)
    (head : PaperAffineHash.Seed width → PaperTreeWordState.State)
    (rep : PaperWholeSpaceStoredStep.StoredRep bits records current graph live)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing)
    (onlyDone : PaperWholeSpaceDoneInventory.OnlyDone bits (records .done))
    (oldWork : Nat) (meanBefore : PaperAffineHash.mean (fun seed => units (first seed))≤oldWork*PaperAffineHash.samples width)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (size : V.length<2^bits) (labels : ∀ v,v∈V → v<2^bits)
    (proom : positions.length+1<2^(width-2)) (groom : (records .outgoing).length+2<2^(width-2))
    (doneRoom : (records .done).length+1<2^(width-2)) :
    let kept := pre++[pivot]
    let selected := kept++after
    let E' := Dynamic.update ins E pivot y
    let ctx := context ins r pivot y kept before after old graph
    let U := remaining V kept
    let degree := mass (PaperFirstHitSuffixSource.degree graph.outgoing) after
    let volume := PaperFirstHitSuffixSource.volume graph.outgoing after
    PaperPositionWordModel.Rep bits positions ctx.position →
    (∀ seed,Models seed (first seed).value.banks records cursors ∧
      PaperLinearDictionary.Model seed (first seed).value.position positions ∧ (first seed).value.position.cursor=pc ∧
      (first seed).value.suffix=after ∧ (first seed).value.dead=dead) →
    (∀ seed,PaperTreeWordState.Post bits seed tr tc (head seed) ctx.tree (fun _ => false) (fun _ => false) bounds) →
    PaperTreeWordState.Closed bits ctx.tree (fun _ => false) (fun _ => false) bounds →
    ctx.tree.children.nextId+4*degree+3*U.length<2^bits →
    ctx.tree.roots.nextId+2*degree+U.length<2^bits →
    PaperTreeCallGrowth.Room width tr (64*volume+24*U.length+4) →
    let call := fun seed => execute bits r ctx.cutoff (PaperRowWordModel.native graph.outgoing) seed (first seed) (head seed)
    ∃ tree nr nc outCursors pc' d reference,
      PaperTreeCallGrowth.Growth tr nr (64*volume+24*dead.length) ∧
      PaperTreeWordState.Closed bits tree (fun _ => false) (fun _ => false) bounds ∧
      CircularTree.Related r tree reference ∧ VirtualTree.Model r reference ∧
      (∀ v, reference.present v=true ↔ v∈selected) ∧
      ShortestOn E' r selected d ∧
      AuxFields.Model (CircularTree.fields r tree) selected (ParentState.first E' r selected) d ∧
      PaperWholeSpaceDoneInventory.OnlyDone bits (records .done) ∧
      (∀ seed, PaperTreeWordState.Post bits seed nr nc (call seed).value.tree tree (fun _ => false) (fun _ => false) bounds ∧
        Models seed (call seed).value.index.banks records outCursors ∧
        PaperLinearDictionary.Model seed (call seed).value.index.position positions ∧
        (call seed).value.index.position.cursor=pc' ∧
        (call seed).value.index.suffix=(first seed).value.suffix ∧
        (call seed).value.index.dead=(first seed).value.dead ∧
        (call seed).value.index.nextNode=(first seed).value.nextNode ∧
        (call seed).value.index.nextSlot=(first seed).value.nextSlot ∧
        (call seed).value.index.tip=(first seed).value.tip) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        (oldWork+18000000000*(U.length+mass (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) U+1))*
          PaperAffineHash.samples width ∧
      tree=(PaperBucketProgram.cleanup r current.visited dead (PaperCleanupTailSource.before r ctx)).value := by
  let kept := pre++[pivot]
  let selected := kept++after
  let E' := Dynamic.update ins E pivot y
  let ctx := context ins r pivot y kept before after old graph
  let U := remaining V kept
  let degree := mass (PaperFirstHitSuffixSource.degree graph.outgoing) after
  let volume := PaperFirstHitSuffixSource.volume graph.outgoing after
  dsimp only
  intro positionRep available headed headClosed childBound rootBound treeRoom
  change ctx.tree.children.nextId+4*degree+3*U.length<2^bits at childBound
  change ctx.tree.roots.nextId+2*degree+U.length<2^bits at rootBound
  change PaperTreeCallGrowth.Room width tr (64*volume+24*U.length+4) at treeRoom
  obtain ⟨d,start,reference,established,shortest,related,invariant,seen,root,sorted,field⟩ :=
    establish ins E r pivot y V pre before after dead old graph current history oldModel edited hr hn
      target edge closed rooted logical ordered
  have oldRoot : RootedOrder E r V (kept++before) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using oldModel.core.core.core.rooted
  have oldClosed := PaperActiveSuffixEntry.old_closed ins E pivot y V hy closed
  have staleBefore : dead⊆before := by
    intro v hv
    rw [ordered] at hv
    exact List.mem_reverse.mp (List.mem_filter.mp hv).1
  have deadLen : dead.length≤U.length := by
    have small : dead.length≤before.length := by
      rw [ordered]
      exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_reverse)
    exact Nat.le_trans small (PaperCacheEvents.suffix_length E r V kept before oldClosed hr oldRoot)
  let firstHit := fun seed => (⟨⟨head seed,(first seed).value.position⟩,(first seed).value.banks .outgoing,
    PaperRowWordModel.native graph.outgoing⟩ : PaperFirstHitSuffixState.State)
  have startModels (seed) : PaperFirstHitSuffixState.Post bits seed tr tc pc positions (records .outgoing)
      (cursors .outgoing) (firstHit seed) graph.outgoing ctx.tree (fun _ => false) (fun _ => false) bounds :=
    ⟨⟨headed seed,(available seed).2.1,(available seed).2.2.1⟩,
      ((available seed).1 .outgoing).1,((available seed).1 .outgoing).2,rfl⟩
  have headRoom : PaperTreeCallGrowth.Room width tr (64*volume+4) :=
    PaperTreeCallGrowth.room_mono tr (by omega) treeRoom
  obtain ⟨mid,mc,pc',gc,growth,passClosed,marked,hit,passModels,passMean⟩ :=
    PaperActiveSuffixEntry.phase_mean bits E' r V kept ctx d start established hr hn labels size hw hb
      bounds tr tc pc positions (records .outgoing) (cursors .outgoing) firstHit startModels positionRep
      headClosed rep.word.outgoing outClosed (by change ctx.tree.children.nextId+4*degree<_;omega)
      (by change ctx.tree.roots.nextId+2*degree<_;omega) headRoom proom groom
  let pass := fun seed => PaperSuffixMeanProgram.finish bits r ctx.cutoff after seed (firstHit seed)
  let passTree := (PaperFirstHitFinish.run r ctx.position ctx.cutoff graph.outgoing after ctx.tree).value.fields.tree
  let cleanupInput := fun seed => (⟨(pass seed).value.replay.tree,(first seed).value.banks .done⟩ : PaperCleanupRunMean.State)
  have cleanupModels (seed) : PaperCleanupRunMean.Post bits seed mid mc (records .done) (cursors .done)
      (cleanupInput seed) passTree bounds := by
    have tree := (passModels seed).replay.tree
    rw [marked,hit] at tree
    exact ⟨tree,((available seed).1 .done).1,((available seed).1 .done).2⟩
  have cleanClosed : PaperTreeWordState.Closed bits passTree (fun _ => false) (fun _ => false) bounds := by
    rw [marked,hit] at passClosed
    exact passClosed
  have frontier := PaperCleanupTailSource.before_frontier r ctx
  have child : passTree.children.nextId+3*dead.length<2^bits := by
    have bound : passTree.children.nextId≤ctx.tree.children.nextId+4*degree := frontier.1
    omega
  have rootIds : passTree.roots.nextId+dead.length<2^bits := by
    have bound : passTree.roots.nextId≤ctx.tree.roots.nextId+2*degree := frontier.2
    omega
  have passGrowth : PaperTreeCallGrowth.Growth tr mid (64*volume) := growth
  have reserve : 64*volume+(24*dead.length+1)≤64*volume+24*U.length+4 := by omega
  have safeRoom : PaperTreeCallGrowth.Room width mid (24*dead.length+1) :=
    PaperTreeCallGrowth.room_after tr mid passGrowth (PaperTreeCallGrowth.room_mono tr reserve treeRoom)
  have deadLabels (v) (hv : v∈dead) : v<2^bits := labels v
    (reachable_in E r V oldClosed hr v ((oldRoot.2.2.1 v).mpr (List.mem_append_right _ (staleBefore hv))))
  let rank := fun v => (pre++pivot::before).idxOf v
  obtain ⟨nr,nc,dc,growth',finalClosed,finalRelated,invariant',cleanModels,cleanMean⟩ :=
    PaperCleanupRunMean.correct_mean bits r dead selected rank passTree reference current.visited current.done bounds
      mid mc (records .done) (cursors .done) cleanupInput cleanupModels rep.word.done rep.word.visited cleanClosed
      related invariant root seen sorted hw hb (labels r hr) deadLabels child rootIds safeRoom doneRoom
  let clean := fun seed => PaperCleanupRunMean.run bits r dead seed (cleanupInput seed)
  let final := (PaperBucketProgram.cleanup r current.visited dead passTree).value
  let reference' := (VirtualCleanupRun.run r current.visited dead reference).1
  have fields : AuxFields.Model (CircularTree.fields r final) selected (ParentState.first E' r selected) d := by
    rw [CircularTree.fields_eq r final reference' finalRelated]
    exact fields_after_cleanup r E' selected dead rank d current.visited reference invariant root seen sorted field
  let ncurs := put (put cursors .outgoing gc) .done dc
  let call := fun seed => execute bits r ctx.cutoff (PaperRowWordModel.native graph.outgoing) seed (first seed) (head seed)
  have runs (seed) : call seed =
      ⟨install (first seed).value (pass seed).value (clean seed).value,
        units (first seed)+units (pass seed)+units (clean seed)+128,0⟩ := by
    let actualPass := PaperSuffixMeanProgram.finish bits r ctx.cutoff (first seed).value.suffix seed (firstHit seed)
    have samePass : actualPass=pass seed := by
      dsimp only [actualPass,pass]
      rw [(available seed).2.2.2.1]
    let actualClean := PaperCleanupRunMean.run bits r (first seed).value.dead seed
      ⟨actualPass.value.replay.tree,(first seed).value.banks .done⟩
    have sameClean : actualClean=clean seed := by
      dsimp only [actualClean,clean,cleanupInput]
      rw [(available seed).2.2.2.2,samePass]
    change (⟨install (first seed).value actualPass.value actualClean.value,
        units (first seed)+units actualPass+units actualClean+128,0⟩ : Result Output)=_
    rw [sameClean,samePass]
  refine ⟨final,nr,nc,ncurs,pc',d,reference',PaperTreeControllerSource.growth_add tr mid nr passGrowth growth',
    finalClosed,finalRelated,invariant'.valid,?_,shortest,fields,onlyDone,?_,?_,rfl⟩
  · intro v
    simpa only [List.not_mem_nil,or_false] using invariant'.support v
  · intro seed
    change PaperTreeWordState.Post bits seed nr nc (call seed).value.tree final (fun _ => false) (fun _ => false) bounds ∧
      Models seed (call seed).value.index.banks records ncurs ∧
      PaperLinearDictionary.Model seed (call seed).value.index.position positions ∧
      (call seed).value.index.position.cursor=pc' ∧
      (call seed).value.index.suffix=(first seed).value.suffix ∧ (call seed).value.index.dead=(first seed).value.dead ∧
      (call seed).value.index.nextNode=(first seed).value.nextNode ∧
      (call seed).value.index.nextSlot=(first seed).value.nextSlot ∧ (call seed).value.index.tip=(first seed).value.tip
    rw [runs seed]
    refine ⟨(cleanModels seed).tree,?_,(passModels seed).replay.position,(passModels seed).replay.position_control,
      rfl,rfl,rfl,rfl,rfl⟩
    intro bank
    cases bank with
    | done => exact ⟨(cleanModels seed).done,(cleanModels seed).cursor⟩
    | outgoing => exact ⟨(passModels seed).graph,(passModels seed).graph_control⟩
    | certificate => exact (available seed).1 .certificate
    | incoming => exact (available seed).1 .incoming
  · have sum : (fun seed => units (call seed)) =
        (fun seed => units (first seed)+units (pass seed)+units (clean seed)+128) := by
      funext seed
      rw [runs seed]
      exact Nat.add_zero _
    change PaperAffineHash.mean (fun seed => units (call seed))≤_
    rw [sum,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant,
      Nat.mul_comm (PaperAffineHash.samples width) 128]
    let charged := U.length+mass (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) U+1
    have walked : PaperAffineHash.mean (fun seed => units (pass seed))≤
        17179869184*charged*PaperAffineHash.samples width := passMean
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add meanBefore walked) cleanMean) _) ?_
    rw [←Nat.add_mul,←Nat.add_mul,←Nat.add_mul]
    have bound : oldWork+17179869184*charged+268435456*(dead.length+1)+128≤
        oldWork+18000000000*charged := by
      dsimp only [charged]
      omega
    exact Nat.mul_le_mul_right _ bound

theorem execute_returns {width : Nat} (bits : Nat) (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre before after dead : List Nat) (old : CircularCore.State Nat) (graph : PaperGraphIndex.State Nat)
    (current : LeafMachine.State Nat) (history : History.Tree Nat)
    (oldModel : CircularCore.Model E r V (pre++pivot::before) old)
    (edited : PaperGraphIndex.Model (Dynamic.update ins E pivot y) graph)
    (hr : r∈V) (hn : V.Nodup) (hy : y∈V) (target : y∉pre++[pivot]) (edge : E pivot y = !ins)
    (closed : Closed (Dynamic.update ins E pivot y) V)
    (rooted : RootedOrder (Dynamic.update ins E pivot y) r V ((pre++[pivot])++after))
    (logical : LeafMachine.Model current ((pre++[pivot])++after) history)
    (ordered : dead=before.reverse.filter (fun v => decide (v∉after)))
    (tr : PaperTreeWordState.Records) (tc : PaperTreeWordState.Cursors) (bounds : Nat → Option Nat)
    (live : List Nat) (records : Records) (cursors : Cursors) (positions : List Entry) (pc : Cursor)
    (first : PaperAffineHash.Seed width → Result PositionedReturn)
    (head : PaperAffineHash.Seed width → PaperTreeWordState.State)
    (rep : PaperWholeSpaceStoredStep.StoredRep bits records current graph live)
    (outClosed : PaperRowWordModel.Closed bits graph.outgoing)
    (onlyDone : PaperWholeSpaceDoneInventory.OnlyDone bits (records .done))
    (oldWork : Nat) (meanBefore : PaperAffineHash.mean (fun seed => units (first seed))≤oldWork*PaperAffineHash.samples width)
    (hw : 2*bits+4≤width) (hb : 3≤bits) (size : V.length<2^bits) (labels : ∀ v,v∈V → v<2^bits)
    (proom : positions.length+1<2^(width-2)) (groom : (records .outgoing).length+2<2^(width-2))
    (doneRoom : (records .done).length+1<2^(width-2)) :
    let kept := pre++[pivot]
    let selected := kept++after
    let E' := Dynamic.update ins E pivot y
    let ctx := context ins r pivot y kept before after old graph
    let U := remaining V kept
    let degree := mass (PaperFirstHitSuffixSource.degree graph.outgoing) after
    let volume := PaperFirstHitSuffixSource.volume graph.outgoing after
    PaperPositionWordModel.Rep bits positions ctx.position →
    (∀ seed,Models seed (first seed).value.banks records cursors ∧
      PaperLinearDictionary.Model seed (first seed).value.position positions ∧ (first seed).value.position.cursor=pc ∧
      (first seed).value.suffix=after ∧ (first seed).value.dead=dead) →
    (∀ seed,PaperTreeWordState.Post bits seed tr tc (head seed) ctx.tree (fun _ => false) (fun _ => false) bounds) →
    PaperTreeWordState.Closed bits ctx.tree (fun _ => false) (fun _ => false) bounds →
    ctx.tree.children.nextId+4*degree+3*U.length<2^bits →
    ctx.tree.roots.nextId+2*degree+U.length<2^bits →
    PaperTreeCallGrowth.Room width tr (64*volume+24*U.length+4) →
    let call := fun seed => execute bits r ctx.cutoff (PaperRowWordModel.native graph.outgoing) seed (first seed) (head seed)
    ∃ tree nr nc outCursors pc' d reference,
      PaperTreeCallGrowth.Growth tr nr (64*volume+24*dead.length) ∧
      PaperTreeWordState.Closed bits tree (fun _ => false) (fun _ => false) bounds ∧
      CircularTree.Related r tree reference ∧ VirtualTree.Model r reference ∧
      (∀ v, reference.present v=true ↔ v∈selected) ∧
      ShortestOn E' r selected d ∧
      AuxFields.Model (CircularTree.fields r tree) selected (ParentState.first E' r selected) d ∧
      PaperWholeSpaceDoneInventory.OnlyDone bits (records .done) ∧
      (∀ seed, PaperTreeWordState.Post bits seed nr nc (call seed).value.tree tree (fun _ => false) (fun _ => false) bounds ∧
        Models seed (call seed).value.index.banks records outCursors ∧
        PaperLinearDictionary.Model seed (call seed).value.index.position positions ∧
        (call seed).value.index.position.cursor=pc' ∧
        (call seed).value.index.suffix=(first seed).value.suffix ∧
        (call seed).value.index.dead=(first seed).value.dead ∧
        (call seed).value.index.nextNode=(first seed).value.nextNode ∧
        (call seed).value.index.nextSlot=(first seed).value.nextSlot ∧
        (call seed).value.index.tip=(first seed).value.tip) ∧
      PaperAffineHash.mean (fun seed => units (call seed))≤
        (oldWork+18000000000*(U.length+mass (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) U+1))*
          PaperAffineHash.samples width := by
  dsimp only
  intro positionRep available headed headClosed childBound rootBound treeRoom
  obtain ⟨tree,nr,nc,outCursors,pc',d,reference,growth,finalClosed,related,valid,present,
    shortest,fields,done,returned,mean,_⟩ :=
    execute_with_tree (width:=width) bits ins E r pivot y V pre before after dead old graph
      current history oldModel edited hr hn hy target edge closed rooted logical ordered tr tc bounds
      live records cursors positions pc first head rep outClosed onlyDone oldWork meanBefore hw hb size
      labels proom groom doneRoom positionRep available headed headClosed childBound rootBound treeRoom
  exact ⟨tree,nr,nc,outCursors,pc',d,reference,growth,finalClosed,related,valid,present,
    shortest,fields,done,returned,mean⟩

end DynamicLexBFS.PaperWholeSpaceTreeTail
