module
public import OrdinaryBFSLiveSweepOrder
public import OrdinaryBFSInsertionLabels

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. The actual counted range reads each owner from the
written parent layer, dispatches its live row, and charges exactly
the adjacency entries in its ordered scan trace. -/
namespace DynamicLexBFS.OrdinaryBFSLiveSweepRun
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerParents OrdinaryBFSFrontierPriority
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSFastAlignment
open OrdinaryBFSLiveSweepRows OrdinaryBFSLiveSweepStep OrdinaryBFSMixedChildren OrdinaryBFSRowCounts
open OrdinaryBFSLiveSweepOrder
open OrdinaryBFSInsertionLabels
open OrdinaryBFSCountedParent OrdinaryBFSLiveChildChain OrdinaryBFSDispatchEntry
open OrdinaryBFSInsertionWindow OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerExit
open OrdinaryBFSSecondComplete OrdinaryBFSSecondWindow OrdinaryBFSCountedSecond
open OrdinaryBFSPostTailRows OrdinaryBFSAfterHeadRows Completion
open OrdinaryBFSInsertionOwnerRows
variable {α : Type} [DecidableEq α]

theorem run_live_sweep (E : α → α → Bool) (succ : α → List α) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (lvl baseNext i fuel : Nat) (done layer scans emitted : List α)
    (start s : OrdinaryBFSParentBody.State α) (sizes : α → Nat) (positive : 0 < lvl)
    (within : i+fuel ≤ layer.length)
    (entry : SweepEntry (Dynamic.update true E x y) r old lvl (done ++ layer) layer scans start)
    (cut : BeforeOwner (Dynamic.update true E x y) r old lvl (done ++ layer) layer emitted i start s)
    (ready : OrdinaryBFSParentBody.Ready r (fromState old baseNext) ((done ++ layer) ++ emitted) s)
    (counts : Correct r s.tree sizes) (levels : ∀ p ∈ layer, s.tree.level p = some lvl) :
    ∃ out written seen, runCountedRange succ r lvl fuel (done.length+i) s sizes = some out ∧
      OrdinaryBFSParentBody.Ready r (fromState old baseNext) ((done ++ layer) ++ (emitted ++ written))
        out.cursor.body.state ∧ Correct r out.cursor.body.state.tree out.sizes ∧
      BeforeOwner (Dynamic.update true E x y) r old lvl (done ++ layer) layer (emitted ++ written) (i+fuel)
        start out.cursor.body.state ∧
      (∀ v ∈ written, ∃ p, i ≤ layer.idxOf p ∧ Earliest (Dynamic.update true E x y) layer p v ∧
        VirtualTree.parent r out.cursor.body.state.tree v = some p ∧ out.cursor.body.state.tree.level v = some (lvl+1)) ∧
      Writes succ r (lvl+1) (fromState old baseNext) ((done ++ layer) ++ emitted) written seen s
        out.cursor.body.state ∧
      out.cursor.body.adjacencyVisits = (seen.map (fun v => (succ v).length)).sum ∧
      (∀ v, v ∈ seen ↔ v ∈ written ∧ start.queues.exclude v = true) ∧
      written.Pairwise (QuietBefore old (lvl+1) start.queues) ∧
      written.Pairwise (ParentOrder r out.cursor.body.state.tree layer) ∧
      (∀ q, (q ∈ layer ∧ i ≤ layer.idxOf q ∧ layer.idxOf q < i+fuel) ∨
          PrefixRow r s.tree ((done ++ layer) ++ emitted) q →
        PrefixRow r out.cursor.body.state.tree ((done ++ layer) ++ (emitted ++ written)) q) := by
  let base := fromState old baseNext
  induction fuel generalizing i emitted s sizes with
  | zero =>
    refine ⟨⟨⟨⟨s,0,0,0⟩,0⟩,sizes,0⟩,[],[],rfl,by simpa using ready,counts,
      by simpa using cut,by simp,.empty _ _,rfl,by simp,.nil,.nil,?_⟩
    intro q settled
    rcases settled with ⟨_,before,after⟩ | old
    · omega
    · simpa only [List.append_nil] using old
  | succ fuel ih =>
    have inside : i < layer.length := by omega
    let p := Relabel.position layer r i
    have pMem : p ∈ layer := Relabel.position_mem layer r i inside
    have parentsUnique := (List.nodup_append.mp (List.nodup_append.mp ready.written.unique).1).2.1
    have pRank : layer.idxOf p = i := ActualDistances.position_index layer r parentsUnique i inside
    have inParent : done.length+i < (done ++ layer).length := by rw [List.length_append]; omega
    have inWritten : done.length+i < ((done ++ layer) ++ emitted).length := by simp only [List.length_append] at *; omega
    have read := ready.written.readDone (done.length+i) inWritten
    have ownerRead : s.numbering.read (done.length+i+1) = some p := by
      rw [List.getElem?_append_left inParent,List.getElem?_append_right (show done.length ≤ done.length+i by omega),
        Nat.add_sub_cancel_left,List.getElem?_eq_getElem inside,←Relabel.position_eq layer r i inside] at read
      exact read
    let entries := retained old p ((done ++ layer) ++ emitted) ++ bucket s.queues.here p
    obtain ⟨first,firstRun,firstReady,firstSizes,firstLevels,afterFirst,firstLabels,trace,firstVisits,firstFlags,firstRows⟩ :=
      advance_owner E succ r old h x y lvl i baseNext (done ++ layer) layer scans emitted start s sizes
        p pMem pRank positive entry cut ready counts levels
    have remaining : i+1+fuel ≤ layer.length := by omega
    obtain ⟨tail,rest,scanned,tailRun,lastReady,lastSizes,lastCut,lastLabels,tailTrace,tailVisits,lastFlags,tailOrder,tailParents,tailRows⟩ :=
      ih (i+1) (emitted ++ entries) first.cursor.body.state first.sizes remaining afterFirst firstReady firstSizes firstLevels
    have firstParent (v : α) (hit : v ∈ entries) : VirtualTree.parent r tail.cursor.body.state.tree v = some p ∧
        tail.cursor.body.state.tree.level v = some (lvl+1) := by
      have allUnique : ((((done ++ layer) ++ (emitted ++ entries)) ++ rest)).Nodup := by
        simpa only [List.append_assoc] using lastReady.written.unique
      have outside : v ∉ rest := fun later =>
        (List.nodup_append.mp allUnique).2.2 v
          (List.mem_append_right _ (List.mem_append_right _ hit)) v later rfl
      have preserved := unvisited_fields succ r (lvl+1) base _ rest scanned _ _ tailTrace v outside
      obtain ⟨_,owns,stored⟩ := firstLabels v hit
      exact ⟨preserved.1.trans owns,preserved.2.trans stored⟩
    have exactCut : i+1+fuel = i+(fuel+1) := by omega
    have exactRead : done.length+(i+1) = done.length+i+1 := by omega
    rw [exactCut] at lastCut
    rw [exactRead] at tailRun
    refine ⟨join first tail,entries ++ rest,scanList s p entries ++ scanned,?_,?_,lastSizes,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp [runCountedRange,ownerRead,firstRun,tailRun]
    · simpa only [List.append_assoc,join,combine] using lastReady
    · simpa only [List.append_assoc,join,combine] using lastCut
    · intro v member
      rcases List.mem_append.mp member with firstHit | laterHit
      · exact ⟨p,by omega,(firstLabels v firstHit).1,firstParent v firstHit⟩
      · obtain ⟨q,lower,earliest,owns,stored⟩ := lastLabels v laterHit
        exact ⟨q,by omega,earliest,owns,stored⟩
    · have continuation : Writes succ r (lvl+1) base (((done ++ layer) ++ emitted) ++ entries) rest scanned
          first.cursor.body.state tail.cursor.body.state := by simpa only [List.append_assoc] using tailTrace
      exact append_writes succ r (lvl+1) base _ entries rest _ scanned s _ _ trace continuation
    · simp only [join,combine,List.map_append,List.sum_append,firstVisits,tailVisits] <;> rfl
    · intro v
      have firstFor : v ∈ scanList s p entries ↔ v ∈ entries ∧ start.queues.exclude v = true :=
        firstFlags v
      constructor
      · intro member
        rcases List.mem_append.mp member with firstHit | laterHit
        · obtain ⟨hit,marked⟩ := firstFor.mp firstHit
          exact ⟨List.mem_append_left _ hit,marked⟩
        · obtain ⟨hit,marked⟩ := (lastFlags v).mp laterHit
          exact ⟨List.mem_append_right _ hit,marked⟩
      · rintro ⟨member,marked⟩
        rcases List.mem_append.mp member with firstHit | laterHit
        · exact List.mem_append_left _ (firstFor.mpr ⟨firstHit,marked⟩)
        · exact List.mem_append_right _ ((lastFlags v).mpr ⟨laterHit,marked⟩)
    · refine List.pairwise_append.mpr
        ⟨quiet_row E r old h x y lvl i (done ++ layer) layer scans emitted start s p pMem pRank entry cut,
          tailOrder,?_⟩
      intro a aMem b bMem
      obtain ⟨am,pa⟩ :=
        (owner_entries E r old h x y lvl i (done ++ layer) layer scans emitted start s p pMem pRank entry cut a).mp aMem
      obtain ⟨q,qRank,qb,_,_⟩ := lastLabels b bMem
      have bm := ((lastCut.previous b).mp (by
        simpa only [List.append_assoc] using List.mem_append_right (emitted ++ entries) bMem)).1
      exact quiet_compare E r old h x y lvl (done ++ layer) layer scans start entry p q a b am bm pa qb
        (by omega) (fun same _ => by rw [←same,pRank] at qRank; omega)
    · refine List.pairwise_append.mpr ⟨?_,tailParents,?_⟩
      · apply List.pairwise_iff_getElem.mpr
        intro a b ai bi _ u v au bv
        have ua := Option.some.inj (au.symm.trans (firstParent entries[a] (List.getElem_mem ai)).1)
        have vb := Option.some.inj (bv.symm.trans (firstParent entries[b] (List.getElem_mem bi)).1)
        rw [ua,vb]
        exact Nat.le_refl _
      · intro a aMem b bMem u v au bv
        have ua := Option.some.inj (au.symm.trans (firstParent a aMem).1)
        obtain ⟨q,late,_,chosen,_⟩ := lastLabels b bMem
        have vb := Option.some.inj (bv.symm.trans chosen)
        rw [ua,vb,pRank]
        omega
    · intro q settled
      have next : (q ∈ layer ∧ i+1 ≤ layer.idxOf q ∧ layer.idxOf q < i+1+fuel) ∨
          PrefixRow r first.cursor.body.state.tree ((done ++ layer) ++ (emitted ++ entries)) q := by
        rcases settled with ⟨member,lower,upper⟩ | old
        · by_cases first : layer.idxOf q = i
          · have same := equal_rank r layer q p member pMem (first.trans pRank.symm)
            exact Or.inr (firstRows q (Or.inl same))
          · exact Or.inl ⟨member,by omega,by omega⟩
        · exact Or.inr (firstRows q (Or.inr old))
      simpa only [List.append_assoc,join,combine] using tailRows q next

theorem actual_counted_third (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (h : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true) :
    ∃ w first done second third written seen, window old r x target = some w ∧
      runFirstLayer succ r old tree sizes x y target = some first ∧ first.last = done.length ∧
      let layer := secondLayer r old x y w done first.run.body.state
      let start := rotateState second.cursor.body.state
      runCountedSecond succ r y target w.last first (afterSizes sizes x (old.parent y)) = some second ∧
      runCountedRange succ r (target+1) layer.length done.length start second.sizes = some third ∧
      OrdinaryBFSParentBody.Ready r (fromState old w.write) ((done ++ layer) ++ written)
        third.cursor.body.state ∧ Correct r third.cursor.body.state.tree third.sizes ∧
      (∀ v, v ∈ written ↔ AtDistance (Dynamic.update true E x y) r v (target+2)) ∧
      (∀ v ∈ written, ∃ p, Earliest (Dynamic.update true E x y) layer p v ∧
        VirtualTree.parent r third.cursor.body.state.tree v = some p ∧
        third.cursor.body.state.tree.level v = some (target+2)) ∧
      Writes succ r (target+2) (fromState old w.write) (done ++ layer) written seen start
        third.cursor.body.state ∧
      third.cursor.body.adjacencyVisits = (seen.map (fun v => (succ v).length)).sum ∧
      (∀ v, v ∈ seen ↔ v ∈ written ∧ start.queues.exclude v = true) ∧
      written.Pairwise (QuietBefore old (target+2) start.queues) ∧
      start.queues.exclude y = true ∧
      SweepEntry (Dynamic.update true E x y) r old (target+1) (done ++ layer) layer
        (headChildren old x y first.run.body.state) start := by
  obtain ⟨w,first,done,second,read,firstRun,last,secondRun,ready,sizesOk,_,levels,_,_,_,head,entry⟩ :=
    actual_third_dispatch_entry E succ r old h tree rel sizes counts x y target begins successors
  let layer := secondLayer r old x y w done first.run.body.state
  let start := rotateState second.cursor.body.state
  have cut := initial_cut _ r old _ (done ++ layer) layer _ start entry
  obtain ⟨third,written,seen,run,post,newSizes,lastCut,labels,trace,visits,flags,order,_,_⟩ :=
    run_live_sweep E succ r old h x y (target+1) w.write 0 layer.length done layer _ [] start start second.sizes
      (by omega) (by simp) entry cut (by simpa only [List.append_nil] using ready) sizesOk
      (fun p member => (levels p member).2)
  refine ⟨w,first,done,second,third,written,seen,read,firstRun,last,secondRun,by simpa using run,
    by simpa only [List.nil_append] using post,newSizes,?_,?_,by simpa only [List.append_nil] using trace,
    visits,flags,order,head,entry⟩
  · intro v
    have exactAt := lastCut.previous v
    simp only [List.nil_append,Nat.zero_add] at exactAt
    rw [exactAt]
    constructor
    · exact And.left
    · intro distance
      obtain ⟨p,earliest,_⟩ := entry.route v distance
      exact ⟨distance,p,List.idxOf_lt_length_of_mem earliest.1,earliest⟩
  · intro v member
    obtain ⟨p,_,earliest,owns,stored⟩ := labels v member
    exact ⟨p,earliest,owns,stored⟩

end DynamicLexBFS.OrdinaryBFSLiveSweepRun
