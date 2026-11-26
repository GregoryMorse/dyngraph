module
public import OrdinaryBFSInsertionSweepReads

@[expose] public section

set_option autoImplicit false

/-! BFS:23-25, BFS:37 and BFS:revised:accounting. The read trace includes
the actual endpoint tests, number ranges and each resumed layer. Finishing,
rotating and releasing the queues preserves the measured owner and arc counts. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionWholeReads
open OrdinaryBFSInsertionReadTrace OrdinaryBFSInsertionSweepReads
open OrdinaryBFSInsertionActiveSpace OrdinaryBFSInsertionSuffixSpace OrdinaryBFSIndexedInsertionSuffix
open OrdinaryBFSIndexedActiveInsertion OrdinaryBFSIndexedFirstLayer OrdinaryBFSIndexedSecondLayer
open OrdinaryBFSIndexedInsertionQueues OrdinaryBFSIndexedInsertionRuns OrdinaryBFSIndexedInsertionParent
open OrdinaryBFSIndexedInsertionRange OrdinaryBFSIndexedLevelExit
open OrdinaryBFSIndexedEmission OrdinaryBFSInsertionWindow OrdinaryBFSNumberingSweep OrdinaryBFSMixedStep
open OrdinaryBFSInsertionCost OrdinaryBFSState OrdinaryBFSVirtualTreeStorage
open OrdinaryBFSFirstLayerMetric (active_bounds)
open OrdinaryBFSPostTailRows (afterSizes)
open OrdinaryBFSDeletionCost (storedWindow)
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem joined_read_counts (a b : Reads α) (first second : Run α) (units : Nat)
    (left : ReadCounts a first) (right : ReadCounts b second) : ReadCounts (a.append b) (joinRuns first second units) := by
  simp [ReadCounts,Reads.append,joinRuns,left.1,left.2,right.1,right.2]

inductive LaterReads (succ : α → List α) (r : α) (newNode : Bool) :
    Nat → Nat → Nat → Array Nat → IndexedBody α → (α → Nat) → List (Reads α) → Prop where
  | stop {first last depth ends s sizes out reads}
      (ran : layerIndexed succ r newNode first last depth ends s sizes = some out)
      (visits : RangeReads succ r depth true (first-1) s sizes out.run.body reads.owners reads.arcs)
      (width : reads.owners.length = last+1-first)
      (finished : out.boundary.exit.action ≠ .keepGoing) : LaterReads succ r newNode first last depth ends s sizes [reads]
  | next {first last depth ends s sizes out reads rest}
      (ran : layerIndexed succ r newNode first last depth ends s sizes = some out)
      (visits : RangeReads succ r depth true (first-1) s sizes out.run.body reads.owners reads.arcs)
      (width : reads.owners.length = last+1-first)
      (continued : out.boundary.exit.action = .keepGoing)
      (tail : LaterReads succ r newNode out.boundary.exit.first out.boundary.exit.last out.boundary.exit.depth
        out.boundary.exit.ends (rotateBody out.run.body) out.run.sizes rest) :
      LaterReads succ r newNode first last depth ends s sizes (reads::rest)

def flattenReads : List (Reads α) → Reads α
  | [] => ⟨[],[]⟩
  | here::rest => here.append (flattenReads rest)

theorem layer_reads (succ : α → List α) (r : α) (newNode : Bool) (n first last depth : Nat)
    (ends : Array Nat) (s : IndexedBody α) (sizes : α → Nat) (out : Layer α)
    (trace : LayerFits succ r newNode n first last depth ends s sizes out)
    (ran : layerIndexed succ r newNode first last depth ends s sizes = some out) :
    ∃ reads, RangeReads succ r depth true (first-1) s sizes out.run.body reads.owners reads.arcs ∧
      reads.owners.length = last+1-first ∧ ReadCounts reads out.run := by
  cases found : rangeIndexed succ r depth true (last+1-first) (first-1) s sizes with
  | none => simp [layerIndexed,found] at ran
  | some run =>
    have same : run = out.run := by
      cases closed : finishIndexed ends newNode run.body.queues.laterPending depth s.numbering run.body.numbering with
      | none => simp [layerIndexed,found,closed] at ran
      | some record =>
        have pair : (⟨run,record⟩ : Layer α) = out := by simpa [layerIndexed,found,closed] using ran
        exact congrArg Layer.run pair
    rw [same] at found
    obtain ⟨owners,arcs,visits,p,x,width⟩ := range_reads succ r depth n true _ _ s sizes out.run trace.2.1 found
    exact ⟨⟨owners,arcs⟩,visits,p.trans width,p,x⟩

theorem suffix_reads (succ : α → List α) (r : α) (newNode : Bool) (n fuel first last depth : Nat)
    (ends : Array Nat) (s : IndexedBody α) (sizes : α → Nat) (out : Suffix α)
    (trace : SuffixStorage succ r newNode n fuel first last depth ends s sizes out.run.body)
    (executed : suffixIndexed succ r newNode fuel first last depth ends s sizes = some out) :
    ∃ batches, LaterReads succ r newNode first last depth ends s sizes batches ∧ batches.length = out.levels ∧
      ReadCounts (flattenReads batches) out.run := by
  generalize bodyEq : out.run.body = lastBody at trace
  induction trace generalizing out with
  | stop ran fit stopped =>
    obtain ⟨reads,visits,width,count⟩ := layer_reads succ r newNode n _ _ _ _ _ _ _ fit ran
    simp [suffixIndexed,ran,stopped] at executed
    rw [←executed]
    refine ⟨[reads],.stop ran visits width stopped,rfl,?_⟩
    simpa [ReadCounts,flattenReads,Reads.append] using count
  | @next fuel first last depth ends s sizes layer final ran fit continued _ _ ih =>
    obtain ⟨reads,visits,width,count⟩ := layer_reads succ r newNode n _ _ _ _ _ _ _ fit ran
    let exit := layer.boundary.exit
    cases next : suffixIndexed succ r newNode fuel exit.first exit.last exit.depth exit.ends
        (rotateBody layer.run.body) layer.run.sizes with
    | none =>
      dsimp only [exit,rotateBody] at next
      simp [suffixIndexed,ran,continued,next] at executed
    | some after =>
      have shape : prependStage layer.run layer.boundary after = out := by
        dsimp only [exit,rotateBody] at next
        simpa [suffixIndexed,ran,continued,next,prependStage] using executed
      have same : after.run.body = final := (congrArg (fun v : Suffix α => v.run.body) shape).trans bodyEq
      obtain ⟨tail,checked,layers,counts⟩ := ih after next same
      rw [←shape]
      exact ⟨reads::tail,.next ran visits width continued checked,by simp [prependStage,layers],
        joined_read_counts _ _ _ _ (layer.boundary.units+12) count counts⟩

def InsertionReads (succ : α → List α) (r x y : α) (c : Certificate α) (target : Nat)
    (batches : List (Reads α)) : Prop :=
  let cached := fromState c.view 1
  let newNode := (c.tree.level y).isNone
  ∃ w first a head rest,
    storedWindow c.ends r x target = some w ∧
    firstIndexed succ r c.tree cached c.sizes c.ends x y target = some first ∧
    SplitReads succ r x (target-1) w.first (w.first-1) (c.view.order.idxOf x+1) w.last false
      ⟨c.tree,{cached with next := w.write},(startIndexed x y).1⟩ c.sizes
      (fun _ => afterSizes c.sizes x (VirtualTree.parent r c.tree y)) first.run head ∧
    finishIndexed c.ends newNode first.run.body.queues.laterPending (target-1)
      {cached with next := w.write} first.run.body.numbering = some a ∧
    batches = head::rest ∧
    ((a.exit.action ≠ .keepGoing ∧ rest = []) ∨
      (a.exit.action = .keepGoing ∧ ∃ rank second b reads tail,
        secondIndexed succ r y target (a.exit.first-1) first.last (rotateBody first.run.body) first.run.sizes = some second ∧
        (rotateBody first.run.body).numbering.index y = some rank ∧
        SplitReads succ r y target ((a.exit.first-1)+1) (a.exit.first-1) rank first.last true
          (rotateBody first.run.body) first.run.sizes Run.sizes second reads ∧
        finishIndexed a.exit.ends newNode second.body.queues.laterPending target first.run.body.numbering
          second.body.numbering = some b ∧ rest = reads::tail ∧
        ((b.exit.action ≠ .keepGoing ∧ tail = []) ∨
          (b.exit.action = .keepGoing ∧ LaterReads succ r newNode b.exit.first b.exit.last b.exit.depth
            b.exit.ends (rotateBody second.body) second.sizes tail))))

theorem active_reads (E : α → α → Bool) (succ : α → List α) (r x y : α) (c : Certificate α)
    (valid : ValidCertificate E r c) (target n fuel : Nat) (out : Suffix α)
    (begins : ArxivBFSInsertionGuard.start (guardState c.view) x y = .sweep target)
    (trace : ActiveStorage succ r x y c target fuel n out)
    (executed : activeIndexed succ r c.tree (fromState c.view 1) c.sizes c.ends x y target fuel = some out) :
    ∃ batches, InsertionReads succ r x y c target batches ∧ batches.length = out.levels ∧
      ReadCounts (flattenReads batches) out.run := by
  let cached := fromState c.view 1
  let newNode := (c.tree.level y).isNone
  obtain ⟨w,first,a,stored,ran,fit,capacity,more⟩ := trace
  have exitA : finishIndexed c.ends newNode first.run.body.queues.laterPending (target-1)
      {cached with next := w.write} first.run.body.numbering = some a := capacity.1.1
  have rank : c.view.index x = some (c.view.order.idxOf x+1) := by
    simp [valid.view.index x,(active_bounds c.view x y target begins).1]
  obtain ⟨_,_,level,_⟩ := active_window E r c.view valid.view x y target begins
  obtain ⟨reads,readA,countsA⟩ := first_reads succ r x y c target n w first fit stored rank ran (by omega)
  rcases more with ⟨stops,_⟩ | ⟨go,_,second,ranB,fitB,capacityB,later⟩
  · have shape : payEntry (stopStage first.run a) = out := by
      simpa [activeIndexed,stored,ran,exitA,stops,cached,newNode] using executed
    rw [←shape]
    refine ⟨[reads],⟨w,first,a,reads,[],stored,ran,readA,exitA,rfl,.inl ⟨stops,rfl⟩⟩,rfl,?_⟩
    simpa [ReadCounts,flattenReads,Reads.append,payEntry,stopStage] using countsA
  · have exitB : finishIndexed a.exit.ends newNode second.run.body.queues.laterPending target first.run.body.numbering
        second.run.body.numbering = some second.boundary := capacityB.1.1
    obtain ⟨rank,mid,index,readB,countsB⟩ := second_reads succ r y target n _ _ _ _ second.run fitB ranB
    rcases later with ⟨stops,_⟩ | ⟨goB,_,tailFit⟩
    · have shape : payEntry (prependStage first.run a (stopStage second.run second.boundary)) = out := by
        simpa [activeIndexed,stored,ran,exitA,go,cached,newNode,continueIndexed,ranB,exitB,stops] using executed
      rw [←shape]
      refine ⟨[reads,mid],⟨w,first,a,reads,_,stored,ran,readA,exitA,rfl,
        .inr ⟨go,rank,second.run,second.boundary,mid,[],ranB,index,readB,exitB,rfl,.inl ⟨stops,rfl⟩⟩⟩,rfl,?_⟩
      have stopped : ReadCounts (flattenReads [mid]) (stopStage second.run second.boundary).run := by
        simpa [ReadCounts,flattenReads,Reads.append,stopStage] using countsB
      exact joined_read_counts _ _ _ _ (a.units+12) countsA stopped
    · let b := second.boundary.exit
      cases sent : suffixIndexed succ r newNode fuel b.first b.last b.depth b.ends (rotateBody second.run.body) second.run.sizes with
      | none =>
        dsimp only [b,newNode] at sent
        simp [activeIndexed,stored,ran,exitA,go,cached,newNode,continueIndexed,ranB,exitB,goB,sent] at executed
      | some tail =>
        have shape : payEntry (prependStage first.run a (prependStage second.run second.boundary tail)) = out := by
          dsimp only [b,newNode] at sent
          simpa [activeIndexed,stored,ran,exitA,go,cached,newNode,continueIndexed,ranB,exitB,goB,sent] using executed
        rw [←shape] at tailFit
        obtain ⟨rest,readTail,layers,countTail⟩ := suffix_reads succ r newNode n fuel _ _ _ _ _ _ tail tailFit sent
        rw [←shape]
        refine ⟨reads::mid::rest,⟨w,first,a,reads,_,stored,ran,readA,exitA,rfl,
          .inr ⟨go,rank,second.run,second.boundary,mid,rest,ranB,index,readB,exitB,rfl,.inr ⟨goB,readTail⟩⟩⟩,?_,?_⟩
        · simp [payEntry,prependStage,layers]
        · exact joined_read_counts _ _ _ _ (a.units+12) countsA
            (joined_read_counts _ _ _ _ (second.boundary.units+12) countsB countTail)

def MeteredReadTrace (succ : α → List α) (r x y : α) (c : Certificate α) : InsertWork α → Prop
  | .unchanged _ => ArxivBFSInsertionGuard.start (guardState c.view) x y = .unchanged
  | .repaired out => ∃ target batches, ArxivBFSInsertionGuard.start (guardState c.view) x y = .sweep target ∧
      InsertionReads succ r x y c target batches ∧ batches.length = out.levels ∧ ReadCounts (flattenReads batches) out.run

theorem metered_reads (E : α → α → Bool) (r x y : α) (c : Certificate α) (valid : ValidCertificate E r c)
    (sparse : TreeSupport r c.tree) (succ : α → List α)
    (edges : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (vertices : List α) (all : ∀ v, v ∈ vertices) (unique : ∀ p, (succ p).Nodup)
    (fuel : Nat) (result : InsertWork α)
    (ran : insertMetered succ r c.tree (fromState c.view 1) c.sizes c.ends x y fuel = some result) :
    MeteredReadTrace succ r x y c result := by
  have guard := guard_refines E r c.view valid.view c.tree valid.linked (fromState c.view 1) rfl
  cases begin : ArxivBFSInsertionGuard.start (guardState c.view) x y with
  | unchanged =>
    simp [insertMetered,insertIndexed,guard,begin,finalize] at ran
    rw [←ran]
    exact begin
  | missing => simp [insertMetered,insertIndexed,guard,begin] at ran
  | sweep target =>
    cases active : activeIndexed succ r c.tree (fromState c.view 1) c.sizes c.ends x y target fuel with
    | none => simp [insertMetered,insertIndexed,guard,begin,active] at ran
    | some out =>
      obtain ⟨trace,_⟩ := active_storage E r x y c valid sparse target fuel begin succ edges vertices all unique out active
      obtain ⟨batches,footprint,layers,counts⟩ := active_reads E succ r x y c valid target vertices.length fuel out begin trace active
      simp [insertMetered,insertIndexed,guard,begin,active,finalize] at ran
      rw [←ran]
      exact ⟨target,batches,begin,footprint,layers,counts⟩

end DynamicLexBFS.OrdinaryBFSInsertionWholeReads
