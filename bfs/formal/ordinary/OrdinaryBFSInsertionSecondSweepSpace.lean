module
public import OrdinaryBFSInsertionBeforeHeadSpace
public import OrdinaryBFSInsertionAfterHeadSpace
public import OrdinaryBFSIndexedSecondLayer
public import OrdinaryBFSInsertionLabels

@[expose] public section

set_option autoImplicit false

/-! BFS:14. Follow the actual second indexed sweep to the head,
through its relocations and successor scans, and along the retained
owner range with the updated child counts. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionSecondSweepSpace
open OrdinaryBFSInsertionBeforeHeadSpace OrdinaryBFSInsertionAfterHeadSpace OrdinaryBFSInsertionRangeSpace
open OrdinaryBFSInsertionOwnerSpace OrdinaryBFSIndexedSecondLayer OrdinaryBFSIndexedInsertionRange
open OrdinaryBFSIndexedInsertionParent OrdinaryBFSIndexedInsertionRuns OrdinaryBFSIndexedEmission
open OrdinaryBFSState OrdinaryBFSInsertionWindow OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerExit
open OrdinaryBFSNumberingSweep OrdinaryBFSParentLoop OrdinaryBFSInsertionQueues OrdinaryBFSInsertionLabels
open OrdinaryBFSSecondBeforeHead OrdinaryBFSSecondHead OrdinaryBFSSecondWindow OrdinaryBFSPostTailRows
open OrdinaryBFSAfterHeadRows OrdinaryBFSAfterHeadLoop OrdinaryBFSCountedParent OrdinaryBFSCountedSecond
open OrdinaryBFSVirtualTreeStorage OrdinaryBFSRowCounts
open OrdinaryBFSPreTailLoop (runRange)
variable {α : Type} [DecidableEq α]

def SecondSweepFits (succ : α → List α) (r y : α) (target n previous last : Nat)
    (idx : IndexedBody α) (sizes : α → Nat) (out : Run α) : Prop :=
  ∃ rank lead head tail,
    idx.numbering.index y = some rank ∧
    rangeIndexed succ r target false (rank-(previous+1)) previous idx sizes = some lead ∧
    RangeStates succ r target n false (rank-(previous+1)) previous idx sizes lead.body ∧
    lead.body.numbering.read rank = some y ∧
    parentIndexed succ r y (target+1) true lead.body sizes (sizes y) = some head ∧
    OwnerFits succ r y (target+1) n true lead.body sizes head ∧
    rangeIndexed succ r target true (last-rank) rank head.body head.sizes = some tail ∧
    RangeStates succ r target n true (last-rank) rank head.body head.sizes tail.body ∧
    tail.body = out.body

theorem second_sweep_storage (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (successors : ∀ v, v ∈ succ y ↔ Dynamic.update true E x y y v = true)
    (vertices : List α) (all : ∀ v, v ∈ vertices) (rows : ∀ v, (succ v).Nodup)
    (first : LayerResult α) (reference : runFirstLayer succ r old tree sizes x y target = some first)
    (idx : IndexedBody α) (model : BodyMatch idx (rotateState first.run.body.state))
    (sparse : TreeSupport r idx.tree) :
    ∃ w run, window old r x target = some w ∧
      secondIndexed succ r y target w.last first.last idx (afterSizes sizes x (old.parent y)) = some run ∧
      SecondSweepFits succ r y target vertices.length w.last first.last idx (afterSizes sizes x (old.parent y)) run ∧
      TreeSupport r run.body.tree := by
  obtain ⟨w,fst,done,lead,atHead,_,read,ran,cut,last,lower,upper,_,leadRan,approached,_,_,headRead,
    plainRan,_,_,_,_,_,initial,order,_,ties,_⟩ :=
    run_through_head E succ r old valid tree linked sizes counts x y target begins successors
  have same : fst = first := Option.some.inj (ran.symm.trans reference)
  subst fst
  let f := first.run.body.state
  let seed := rotateState f
  let cached := afterSizes sizes x (old.parent y)
  let leading := done.take (done.idxOf y)
  let fuel := done.idxOf y-w.last
  let rank := done.idxOf y+1
  let written := done ++ seenRows r old x y done w.last fuel
  let row := afterRows old x y y
  have member : y ∈ done := List.idxOf_lt_length_iff.mp upper
  have prefixLength : leading.length = done.idxOf y := by
    simp [leading,List.length_take,Nat.min_eq_left (Nat.le_of_lt upper)]
  have prefixShape : leading = done.take leading.length := by rw [prefixLength]
  have earlier (p : α) (inPrefix : p ∈ leading) (known : y ∈ old.order) (level : old.level y = target) :
      old.order.idxOf p < old.order.idxOf y := by
    obtain ⟨i,lo,slot⟩ := List.mem_take_iff_getElem.mp inPrefix
    have atI := ActualDistances.position_index done r cut.ready.written.unique i (by omega)
    rw [Relabel.position_eq done r i (by omega),slot] at atI
    exact ties.before p ((List.take_sublist _ _).subset inPrefix) (by omega) known level
  have stored : ∀ p, cached p = (afterRows old x y p).length := fun p =>
    size_formula E r old valid x y p target begins sizes counts
  have ready : OrdinaryBFSParentBody.Ready r (fromState old w.write)
      (done ++ seenRows r old x y done w.last 0) seed := by
    simpa only [seenRows,List.append_nil] using rotate_ready r (fromState old w.write) done f cut.ready
  have within : w.last+0+fuel ≤ done.idxOf y := by dsimp [fuel]; omega
  obtain ⟨before,beforeRan,beforeTrace,beforeSupport⟩ :=
    prefix_states E succ r old valid vertices all rows x y target w done leading f seed 0 fuel cached begins read cut
      initial order earlier prefixLength.symm prefixShape within rfl rfl stored ready idx model sparse
  rw [Nat.add_zero] at beforeRan beforeTrace
  obtain ⟨check,checkRan,leadMatch,_⟩ :=
    live_range_refines succ r target cached fuel w.last idx seed model ready.marked lead leadRan
  have leadEq : check = before := Option.some.inj (checkRan.symm.trans beforeRan)
  subst check
  have correct : Correct r lead.body.state.tree cached := fun p =>
    ⟨afterRows old x y p,approached.tree.symm ▸ cut.rows p,stored p⟩
  have physical : ChildRow r lead.body.state.tree y row := approached.tree.symm ▸ cut.rows y
  have active : y ∈ written := List.mem_append_left _ member
  obtain ⟨head,plain,headRan,actual,headMatch,_,headSupport,_,headTrace⟩ :=
    owner_fits succ r y (target+1) true E old valid w.write written vertices all rows before.body lead.body.state
      leadMatch.model approached.ready beforeSupport active row physical cached correct approached.distinct approached.aligned
  have plainEq : plain = atHead := Option.some.inj (actual.symm.trans plainRan)
  subst plain
  obtain ⟨counted,countRan,cursorRan,_,_,_,_⟩ :=
    counted_parent succ r (fromState old w.write) written lead.body.state y (target+1) row cached approached.ready
      active physical correct approached.distinct approached.aligned
  have cursorEq : counted.cursor = atHead := Option.some.inj (cursorRan.symm.trans plainRan)
  obtain ⟨charged,chargedRan,_,sizeEq,_⟩ :=
    counted_parent_refines succ r y (target+1) before.body lead.body.state leadMatch.model approached.ready.marked
      cached counted countRan
  have chargedEq : charged = head := Option.some.inj (chargedRan.symm.trans headRan)
  subst charged
  have rankWas : seed.numbering.index y = some rank :=
    cut.ready.written.indexDone _ y (by rw [List.getElem?_eq_getElem upper,List.getElem_idxOf])
  have fuelEq : rank-(w.last+1) = fuel := by dsimp [rank,fuel]; omega
  let together : ReachedHead α := ⟨join ⟨lead,cached,fuel⟩ counted,rank⟩
  have logicalLead : runRange succ r target cached fuel w.last seed = some lead := leadRan
  have headLookup : lead.body.state.numbering.read rank = some y := headRead
  have togetherRan : runCountedToHead succ r y target w.last first cached = some together := by
    rw [runCountedToHead]
    show (do
      let headRank ← seed.numbering.index y
      let before ← runRange succ r target cached (headRank-(w.last+1)) w.last seed
      let owner ← before.body.state.numbering.read headRank
      let after ← runCountedParent succ r owner (target+1) before.body.state cached
      return ⟨join ⟨before,cached,headRank-(w.last+1)⟩ after,headRank⟩) = some together
    simp [rankWas,fuelEq,logicalLead,headLookup,countRan,together]
  obtain ⟨w',first',done',exactHead,read',reference',cut',_,run',_,_,countsHead,headReady,_,_,_,effects,_,
    keptRows,initial',order',arcs,ties',_,_,_,_,_,_⟩ :=
    counted_second_head E succ r old valid tree linked sizes counts x y target begins successors
  have wEq : w' = w := Option.some.inj (read'.symm.trans read)
  subst w'
  have firstEq : first' = first := Option.some.inj (reference'.symm.trans reference)
  subst first'
  have doneEq : done' = done := prefix_order_eq (fromState old w.write) f.numbering _ _
    cut'.ready.written cut.ready.written
  subst done'
  have headEq : exactHead = together := Option.some.inj (run'.symm.trans togetherRan)
  subst exactHead
  have scanExit : together.passed.cursor.body.state = atHead.body.state := by
    change counted.cursor.body.state = atHead.body.state
    rw [cursorEq]
  have countSame : head.sizes = together.passed.sizes := sizeEq
  let t := together.passed.cursor.body.state
  have post : Seed E r old x y target w done f t := ⟨begins,read,cut,effects,initial',order',arcs,ties',keptRows⟩
  have zeroReady : OrdinaryBFSParentBody.Ready r (fromState old w.write) (tailWritten r old x y w done f 0) t := by
    simpa only [tailWritten,segment,List.append_nil,headWritten,headChildren,pending] using headReady
  have tmodel : BodyMatch head.body t := by rw [show t = atHead.body.state from scanExit]; exact headMatch.model
  have bound : done.idxOf y+1+0+(first.last-rank) ≤ done.length := by dsimp [rank]; omega
  obtain ⟨tail,tailRan,tailTrace,tailSupport⟩ :=
    tail_states E succ r old valid vertices all rows x y target w done f t t post 0 (first.last-rank) bound
      together.passed.sizes countsHead rfl rfl zeroReady head.body tmodel headSupport
  rw [Nat.add_zero,←countSame] at tailRan tailTrace
  change rangeIndexed succ r target true (first.last-rank) rank head.body head.sizes = some tail at tailRan
  have index : idx.numbering.index y = some rank := by rw [model.numbering]; exact rankWas
  have atY : before.body.numbering.read rank = some y := by rw [leadMatch.model.numbering]; exact headRead
  rw [←fuelEq] at beforeRan beforeTrace
  let out := joinRuns before (joinRuns head tail 8) 24
  have executed : secondIndexed succ r y target w.last first.last idx cached = some out := by
    simp [secondIndexed,index,beforeRan,atY,headRan,tailRan,out]
  exact ⟨w,out,read,executed,⟨rank,before,head,tail,index,beforeRan,beforeTrace,atY,headRan,headTrace,tailRan,tailTrace,rfl⟩,
    tailSupport⟩

end DynamicLexBFS.OrdinaryBFSInsertionSecondSweepSpace
