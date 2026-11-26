module
public import OrdinaryBFSSecondBeforeHead
public import OrdinaryBFSHeadEffects

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. Execute the second sweep through the head. An offered
vertex at the same depth could still be in its former owner's row.
The checked tie rule implies that this owner has yet to be processed. -/
namespace DynamicLexBFS.OrdinaryBFSSecondHead
open OrdinaryBFSState OrdinaryBFSInitialParent OrdinaryBFSInsertionWindow OrdinaryBFSNumberingSweep
open OrdinaryBFSInsertionQueues OrdinaryBFSRemainingLayer OrdinaryBFSFirstLayerMetric
open OrdinaryBFSFirstLayerExit OrdinaryBFSSecondWindow OrdinaryBFSSecondFrontier
open OrdinaryBFSSecondOrder OrdinaryBFSSecondBeforeHead OrdinaryBFSPostTailRows OrdinaryBFSAfterTailCut
open OrdinaryBFSParentEntry OrdinaryBFSParentLoop OrdinaryBFSLiveParent OrdinaryBFSLiveChildChain
open OrdinaryBFSPreTailLoop OrdinaryBFSHeadOffer OrdinaryBFSHeadQueue OrdinaryBFSHeadQueueExit
open OrdinaryBFSFirstLayerTree
open OrdinaryBFSHeadEffects OrdinaryBFSFirstLayerParents OrdinaryBFSRowCounts
variable {α : Type} [DecidableEq α]

theorem run_range_join (succ : α → List α) (r : α) (lvl : Nat) (sizes : α → Nat)
    (m n i : Nat) (s : OrdinaryBFSParentBody.State α) (a b : CursorResult α)
    (early : runRange succ r lvl sizes m i s = some a)
    (late : runRange succ r lvl sizes n (i+m) a.body.state = some b) :
    runRange succ r lvl sizes (m+n) i s = some ⟨combine a.body b.body,a.linkReads+b.linkReads⟩ := by
  induction m generalizing i s a with
  | zero =>
    change some ⟨⟨s,0,0,0⟩,0⟩ = some a at early
    cases early
    simpa [combine] using late
  | succ m ih =>
    cases read : s.numbering.read (i+1) with
    | none => simp [runRange,read] at early
    | some p =>
      cases dispatch : runLiveParent succ r p (lvl+1) s (sizes p) with
      | none => simp [runRange,read,dispatch] at early
      | some first =>
        cases remainder : runRange succ r lvl sizes m (i+1) first.body.state with
        | none => simp [runRange,read,dispatch,remainder] at early
        | some rest =>
          have exactA : (⟨combine first.body rest.body,first.linkReads+rest.linkReads⟩ : CursorResult α) = a := by
            simpa [runRange,read,dispatch,remainder] using early
          subst a
          have start : i+1+m = i+(m+1) := by omega
          have finish := ih (i+1) first.body.state rest remainder (by simpa only [start,combine] using late)
          rw [show (m+1)+n = (m+n)+1 by omega]
          simp [runRange,read,dispatch,finish,combine,Nat.add_assoc]

theorem rank_in_drop (done : List α) (unique : done.Nodup) (v : α) (cut : Nat)
    (member : v ∈ done.drop cut) : cut ≤ done.idxOf v := by
  obtain ⟨k,_,point⟩ := List.mem_iff_getElem.mp member
  rw [List.getElem_drop] at point
  rw [←point,unique.idxOf_getElem]
  omega

theorem dispatch_head (E : α → α → Bool) (succ : α → List α) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α)
    (first s : OrdinaryBFSParentBody.State α) (fuel : Nat) (sizes : α → Nat) (select : α → Bool)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (read : window old r x target = some w) (cut : AtCut r old x y target w w.last done first)
    (frontier : InitialRows (Dynamic.update true E x y) r old x y target done (rotateState first))
    (description : Described x y select first.tree.parent (succ y) first.queues)
    (tie : ∀ v p, v ≠ y → first.tree.level v = some (target+1) → first.tree.parent v = some p → p ≠ y →
      (select v = true ↔ done.idxOf y < done.idxOf p))
    (reached : w.last+fuel = done.idxOf y) (tree : s.tree = first.tree)
    (queues : s.queues = (rotateState first).queues)
    (stored : ∀ p, sizes p = (afterRows old x y p).length)
    (ready : OrdinaryBFSParentBody.Ready r (fromState old w.write)
      (done ++ seenRows r old x y done w.last fuel) s) :
    ∃ out, s.numbering.read (done.idxOf y+1) = some y ∧
      runLiveParent succ r y (target+1) s (sizes y) = some out ∧
      OrdinaryBFSParentBody.Ready r (fromState old w.write)
        ((done ++ seenRows r old x y done w.last fuel) ++
          (afterRows old x y y ++ bucket (rotateState first).queues.here y)) out.body.state ∧
      out.body.childVisits ≤ (afterRows old x y y ++ bucket (rotateState first).queues.here y).length ∧
      out.linkReads ≤ out.body.childVisits+2 ∧ out.body.treeUnits ≤ 36*out.body.childVisits ∧
      ((done ++ seenRows r old x y done w.last fuel) ++
        (afterRows old x y y ++ bucket s.queues.here y)).Nodup ∧
      (fast s y (afterRows old x y y) → Aligned s.numbering (afterRows old x y y)) := by
  let G := Dynamic.update true E x y
  let row := afterRows old x y y
  let written := done ++ seenRows r old x y done w.last fuel
  have head : AtDistance G r y target := (first_distances E r old h x y target begins y target (Nat.le_refl _)).mpr
    (Or.inl ⟨rfl,rfl⟩)
  obtain ⟨_,depth,indices⟩ := second_window E r old h x y target w done first begins read cut
  have yMem : y ∈ done := (List.drop_sublist w.last done).subset ((depth y).mpr head)
  have bound := List.idxOf_lt_length_of_mem yMem
  have headRows : (done ++ (row ++ bucket s.queues.here y)).Nodup := by
    rw [queues]
    exact frontier.rowDistinct y head
  have yNotTail := owner_not_tail E r old h x y y target begins head
  have yPhysical : ChildRow r s.tree y row := tree.symm ▸ cut.rows y
  have whole : (written ++ (row ++ bucket s.queues.here y)).Nodup := by
    refine List.nodup_append.mpr ⟨ready.written.unique,(List.nodup_append.mp headRows).2.1,?_⟩
    intro v doneV u member same
    subst u
    rcases List.mem_append.mp doneV with early | past
    · exact (List.nodup_append.mp headRows).2.2 v early v member rfl
    · obtain ⟨j,lower,upper,seen⟩ := (seen_rows r old x y v done w.last fuel).mp past
      let p := Relabel.position done r j
      have parentBound : j < done.length := by omega
      have pRank : done.idxOf p = j := ActualDistances.position_index done r cut.ready.written.unique j parentBound
      have pOther : p ≠ y := by intro eq; rw [eq] at pRank; omega
      obtain ⟨q,found,_,qDepth⟩ := indices j lower parentBound
      have atP : p = q := by
        have placed : done[j]? = some p := (List.getElem?_eq_getElem parentBound).trans
          (congrArg some (Relabel.position_eq done r j parentBound).symm)
        exact Option.some.inj (((cut.ready.written.readDone j parentBound).trans placed).symm.trans found)
      have pDepth : AtDistance G r p target := atP.symm ▸ qDepth
      have pNotTail := owner_not_tail E r old h x y p target begins pDepth
      have pNotRoot : p ≠ r := by
        intro eq
        have value : AtDistance G r r target := eq ▸ pDepth
        have zero := value.2 0 .root
        have positive := (active_bounds old x y target begins).2.1
        omega
      obtain ⟨kept,away⟩ := (later_mem E r old h x y p v pNotTail).mp seen
      obtain ⟨oldMem,previous,oldDepth⟩ := child_depth E r old h p v kept
      rcases List.mem_append.mp member with headChild | offered
      · have yOwn := (child_depth E r old h y v ((later_mem E r old h x y y v yNotTail).mp headChild).1).2.1
        exact pOther (Option.some.inj (previous.symm.trans yOwn))
      · have before : v ∈ bucket (rotate first.queues).here y := by rw [queues] at offered; exact offered
        have picked := (description.offers v).mp before
        have level := (((first_distances E r old h x y target begins p target (Nat.le_refl _)).mp pDepth).resolve_left
          (fun eq => pOther eq.1)).2.2
        have depthEq : old.level v = target+1 := by omega
        have value := congrArg (fun f : AuxFields.State α => f.level v) cut.fields
        have liveDepth : first.tree.level v = some (target+1) := by
          simpa [VirtualTree.fields,AuxFields.put,oldFields,guardState,away,oldMem,depthEq] using value
        have own := row_parent E r old h x y p v target first cut.fields pNotTail pNotRoot seen
        have later := (tie v p away liveDepth own pOther).mp picked.1.2
        omega
  have aligned : fast s y row → Aligned s.numbering row := by
    intro quick
    have sleep := quick.1
    rw [queues] at sleep
    have empty : row = [] := frontier.awakeHead sleep
    intro j v found
    simp [empty] at found
  obtain ⟨out,actual,next,_,reads,quick,slow⟩ := live_correct succ r (fromState old w.write) written s y (target+1)
    row (sizes y) ready (List.mem_append_left _ yMem) yPhysical (stored y) whole aligned
  have headRead : s.numbering.read (done.idxOf y+1) = some y := by
    rw [ready.written.readDone _ (by rw [List.length_append]; omega),List.getElem?_append_left bound,
      List.getElem?_eq_getElem bound,List.getElem_idxOf]
  have guard : guardReads s y (sizes y) ≤ 1 := by unfold guardReads; split <;> omega
  refine ⟨out,headRead,actual,by simpa only [queues] using next,?_,?_,?_,whole,aligned⟩
  · by_cases f : fast s y row
    · simp [(quick f).1]
    · rw [(slow f).1,queues]
      exact Nat.le_refl _
  · by_cases f : fast s y row
    · rw [reads,ite_eq_left f]
      omega
    · have width := (slow f).1
      rw [reads,ite_eq_right f]
      simp only [List.length_append] at width
      omega
  · by_cases f : fast s y row
    · simp [(quick f).2.2]
    · exact (slow f).2

structure Approached (r : α) (old : State α) (x y : α) (target : Nat) (w : Window) (done : List α)
    (first lead : OrdinaryBFSParentBody.State α) : Prop where
  tree : lead.tree = first.tree
  queues : lead.queues = (rotateState first).queues
  ready : OrdinaryBFSParentBody.Ready r (fromState old w.write)
    (done ++ seenRows r old x y done w.last (done.idxOf y-w.last)) lead
  distinct : ((done ++ seenRows r old x y done w.last (done.idxOf y-w.last)) ++
    (afterRows old x y y ++ bucket lead.queues.here y)).Nodup
  aligned : fast lead y (afterRows old x y y) → Aligned lead.numbering (afterRows old x y y)
  other : y ≠ r
  depth : lead.tree.level y = some target
  kinds : ∀ v ∈ afterRows old x y y ++ bucket lead.queues.here y, Kind lead y v
  sleep : lead.queues.here y = none → afterRows old x y y = []

structure HeadTies (G : α → α → Bool) (old : State α) (y : α) (target : Nat) (done : List α)
    (f : OrdinaryBFSParentBody.State α) : Prop where
  offers : ∀ v p, v ≠ y → f.tree.level v = some (target+1) → f.tree.parent v = some p → p ≠ y →
    (v ∈ bucket (rotateState f).queues.here y ↔ G y v = true ∧ done.idxOf y < done.idxOf p)
  before : ∀ q ∈ done, done.idxOf q < done.idxOf y → y ∈ old.order → old.level y = target →
    old.order.idxOf q < old.order.idxOf y

theorem run_through_head (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (h : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (successors : ∀ v, v ∈ succ y ↔ Dynamic.update true E x y y v = true) :
    ∃ w first done lead atHead out, window old r x target = some w ∧
      runFirstLayer succ r old tree sizes x y target = some first ∧
      AtCut r old x y target w w.last done first.run.body.state ∧ first.last = done.length ∧
      w.last ≤ done.idxOf y ∧ done.idxOf y < done.length ∧
      (∀ v, v ∈ done.drop w.last ↔ AtDistance (Dynamic.update true E x y) r v target) ∧
      let nextSizes := afterSizes sizes x (old.parent y)
      let fuel := done.idxOf y-w.last
      let s := rotateState first.run.body.state
      runRange succ r target nextSizes fuel w.last s = some lead ∧
      Approached r old x y target w done first.run.body.state lead.body.state ∧
      lead.body.adjacencyVisits = 0 ∧ lead.body.treeUnits = 0 ∧
      lead.body.state.numbering.read (done.idxOf y+1) = some y ∧
      runLiveParent succ r y (target+1) lead.body.state (nextSizes y) = some atHead ∧
      runRange succ r target nextSizes (fuel+1) w.last s = some out ∧
      OrdinaryBFSParentBody.Ready r (fromState old w.write)
        ((done ++ seenRows r old x y done w.last fuel) ++
          (afterRows old x y y ++ bucket s.queues.here y)) out.body.state ∧
      out.body.adjacencyVisits = atHead.body.adjacencyVisits ∧
      out.linkReads ≤ out.body.childVisits+2*(fuel+1) ∧
      out.body.treeUnits ≤ 36*out.body.childVisits ∧
      InitialRows (Dynamic.update true E x y) r old x y target done s ∧
      (∀ p q, p ∈ done → q ∈ done → p ≠ y → q ≠ y →
        old.order.idxOf p < old.order.idxOf q → done.idxOf p < done.idxOf q) ∧
      (∀ v ∈ afterRows old x y y ++ bucket s.queues.here y, Dynamic.update true E x y y v = true) ∧
      HeadTies (Dynamic.update true E x y) old y target done first.run.body.state ∧
      (∀ v, s.queues.exclude v = true ↔ v = y ∨ v ∈ afterRows old x y y ++ bucket s.queues.here y) := by
  obtain ⟨w,first,done,prior,read,ran,cut,last,retained,shape,_,description,_,_,_,_,sound,_,headChildren,tie⟩ :=
    first_layer_head_queue E succ r old h tree rel sizes counts x y target begins successors
  let f := first.run.body.state
  let s := rotateState f
  let leading := prior ++ old.children x
  let nextSizes := afterSizes sizes x (old.parent y)
  let fuel := done.idxOf y-w.last
  let select := selected f.tree.level f.tree.parent y target (leading ++ [y])
  have available := second_window E r old h x y target w done f begins read cut
  have headDepth := (first_distances E r old h x y target begins y target (Nat.le_refl _)).mpr (Or.inl ⟨rfl,rfl⟩)
  have headIn := (available.2.1 y).mpr headDepth
  have lower := rank_in_drop done cut.ready.written.unique y w.last headIn
  have upper := List.idxOf_lt_length_of_mem ((List.drop_sublist w.last done).subset headIn)
  have reached : w.last+fuel = done.idxOf y := by dsimp [fuel]; omega
  obtain ⟨order,earlyHead⟩ :=
    first_order E r old h x y target w done prior begins read cut.ready.written.unique retained shape
  have fresh : y ∉ leading := by
    have unique := cut.ready.written.unique
    rw [shape] at unique
    exact fun member => (List.nodup_append.mp unique).2.2 y member y (by simp) rfl
  have index : done.idxOf y = leading.length := by
    rw [shape]
    change (leading ++ _).idxOf y = leading.length
    simp [List.idxOf_append,fresh]
  have take : leading = done.take leading.length := by
    rw [shape]
    change leading = (leading ++ _).take leading.length
    simp only [List.take_left]
  have new (v : α) (next : AtDistance (Dynamic.update true E x y) r v (target+1))
      (shorter : ∀ _ : v ∈ old.order, target+1 < old.level v) : Picked select (succ y) v :=
    new_at_next_distance E succ r old h x y v target _ f begins cut.fields (successors v) next shorter
  have rows := build_rows E succ r old h x y target w done f select begins read cut description sound
    new headChildren
  have stored (p : α) : nextSizes p = (afterRows old x y p).length :=
    size_formula E r old h x y p target begins sizes counts
  have start : OrdinaryBFSParentBody.Ready r (fromState old w.write)
      (done ++ seenRows r old x y done w.last 0) s := by
    simpa only [seenRows,List.append_nil] using rotate_ready r (fromState old w.write) done f cut.ready
  obtain ⟨lead,early,sameTree,sameQueues,ready,_,scans,units,credit⟩ :=
    run_prefix E succ r old h x y target w done leading f s 0 fuel nextSizes begins read cut rows order
      earlyHead index take (by omega) rfl rfl stored start
  have leadRun : runRange succ r target nextSizes fuel w.last s = some lead := by simpa using early
  have readyLead : OrdinaryBFSParentBody.Ready r (fromState old w.write)
      (done ++ seenRows r old x y done w.last fuel) lead.body.state := by simpa only [Nat.zero_add] using ready
  obtain ⟨head,headRead,headRun,finished,_,headReads,headUnits,distinct,aligned⟩ :=
    dispatch_head E succ r old h x y target w done f lead.body.state fuel nextSizes select begins read cut rows
      description tie reached sameTree sameQueues stored readyLead
  have single : runRange succ r target nextSizes 1 (w.last+fuel) lead.body.state = some head := by
    rw [reached]
    simp [runRange,headRead,headRun,combine]
  let out : CursorResult α := ⟨combine lead.body head.body,lead.linkReads+head.linkReads⟩
  have full : runRange succ r target nextSizes (fuel+1) w.last s = some out :=
    run_range_join succ r target nextSizes fuel 1 w.last s lead head leadRun single
  have nonroot : y ≠ r := by
    intro eq
    have atRoot : AtDistance (Dynamic.update true E x y) r r target := eq ▸ headDepth
    have zero := atRoot.2 0 .root
    have positive := (active_bounds old x y target begins).2.1
    omega
  have yMem := (List.drop_sublist w.last done).subset headIn
  have yDepth : f.tree.level y = some target := by
    simpa [movedLevel] using ((layer_semantics E r old h x y target w done f begins read cut).2 y yMem).1
  have kinds (v : α) (mem : v ∈ afterRows old x y y ++ bucket lead.body.state.queues.here y) :
      Kind lead.body.state y v := by
    rw [sameQueues] at mem
    unfold Kind
    rw [sameQueues,sameTree]
    by_cases pending : v ∈ bucket s.queues.here y
    · have away := ((description.offers v).mp pending).2
      have quiet : s.queues.monitor v = false :=
        Bool.eq_false_iff.mpr (fun active => away ((description.watched v).mp active).2)
      rw [ite_eq_left pending]
      exact ⟨away,quiet⟩
    · have child := (List.mem_append.mp mem).resolve_right pending
      have parent := row_parent E r old h x y y v target f cut.fields
        (owner_not_tail E r old h x y y target begins headDepth) nonroot child
      have watch := rows.headWatched v child
      rw [ite_eq_right pending]
      exact ⟨parent,watch⟩
  have approach : Approached r old x y target w done f lead.body.state :=
    ⟨sameTree,sameQueues,readyLead,distinct,aligned,nonroot,by rw [sameTree]; exact yDepth,
      kinds,by rw [sameQueues]; exact rows.awakeHead⟩
  have arcs (v : α) (mem : v ∈ afterRows old x y y ++ bucket s.queues.here y) :
      Dynamic.update true E x y y v = true := by
    rcases List.mem_append.mp mem with retained | offered
    · exact (successors v).mp ((description.watched v).mp (rows.headWatched v retained)).1.1
    · exact (successors v).mp ((description.offers v).mp offered).1.1
  have transfers : HeadTies (Dynamic.update true E x y) old y target done f := by
    constructor
    · intro v p away depth raw other
      have priority := tie v p away depth raw other
      constructor
      · intro mem
        have recorded := (description.offers v).mp mem
        exact ⟨(successors v).mp recorded.1.1,priority.mp recorded.1.2⟩
      · rintro ⟨edge,earlier⟩
        exact (description.offers v).mpr ⟨⟨(successors v).mpr edge,priority.mpr earlier⟩,
          fun recorded => other (Option.some.inj (raw.symm.trans recorded))⟩
    · intro q mem early known depth
      have inBounds := List.idxOf_lt_length_of_mem mem
      have before : q ∈ leading := take.symm ▸ List.mem_take_iff_getElem.mpr
        ⟨_,by rw [←index]; omega,List.getElem_idxOf _⟩
      exact earlyHead q before known depth
  have exclusion (v : α) : s.queues.exclude v = true ↔
      v = y ∨ v ∈ afterRows old x y y ++ bucket s.queues.here y := by
    change f.queues.exclude v = true ↔ _
    rw [description.excluded v]
    apply or_congr Iff.rfl
    constructor
    · intro picked
      by_cases child : f.tree.parent v = some y
      · have logical := (VirtualTree.raw_nonroot r f.tree v y nonroot).mpr child
        exact List.mem_append_left _ ((row_spec r f.tree cut.ready.tree y _ (cut.rows y)).2 v |>.mpr logical)
      · exact List.mem_append_right _ ((description.offers v).mpr ⟨picked,child⟩)
    · intro mem
      rcases List.mem_append.mp mem with child | queued
      · exact ((description.watched v).mp (rows.headWatched v child)).1
      · exact ((description.offers v).mp queued).1
  refine ⟨w,first,done,lead,head,out,read,ran,cut,last,lower,upper,available.2.1,leadRun,approach,scans,units,
    headRead,headRun,full,finished,by simp [out,combine,scans],?_,?_,rows,order,arcs,transfers,exclusion⟩
  · change lead.linkReads+head.linkReads ≤ lead.body.childVisits+head.body.childVisits+2*(fuel+1)
    omega
  · change lead.body.treeUnits+head.body.treeUnits ≤ 36*(lead.body.childVisits+head.body.childVisits)
    omega

end DynamicLexBFS.OrdinaryBFSSecondHead
