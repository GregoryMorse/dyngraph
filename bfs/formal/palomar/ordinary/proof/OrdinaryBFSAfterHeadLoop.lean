module
public import OrdinaryBFSAfterHeadRows

@[expose] public section

set_option autoImplicit false

/-! BFS:22–25. Execute each later parent from the head's updated state.
Its current row is disjoint from the numbered prefix. If its first link
matches the cursor, the old ranks certify the entire fast skip. -/
namespace DynamicLexBFS.OrdinaryBFSAfterHeadLoop
open OrdinaryBFSState OrdinaryBFSInsertionWindow OrdinaryBFSInitialParent OrdinaryBFSNumberingSweep
open OrdinaryBFSInsertionQueues OrdinaryBFSFirstLayerMetric OrdinaryBFSSecondWindow OrdinaryBFSSecondHead
open OrdinaryBFSSecondBeforeHead OrdinaryBFSAfterHeadRows OrdinaryBFSSecondFrontier OrdinaryBFSAfterTailCut
open OrdinaryBFSFastAlignment OrdinaryBFSPostTailRows OrdinaryBFSParentLoop OrdinaryBFSLiveParent
open OrdinaryBFSRowCounts OrdinaryBFSCountedParent OrdinaryBFSLiveChildChain
variable {α : Type} [DecidableEq α]

def tailWritten (r : α) (old : State α) (x y : α) (w : Window) (done : List α)
    (f : OrdinaryBFSParentBody.State α) (i : Nat) : List α :=
  headWritten r old x y w done f ++ segment r (keptRows old x y f) done (done.idxOf y+1) i

theorem owner_at (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α) (f t : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t) (j : Nat) (after : done.idxOf y < j) (inside : j < done.length) :
    let p := Relabel.position done r j
    p ∈ done ∧ done.idxOf p = j ∧ p ≠ y ∧ p ≠ x ∧
      AtDistance (Dynamic.update true E x y) r p target ∧ p ∈ old.order ∧ old.level p = target := by
  let p := Relabel.position done r j
  have pos : done.idxOf p = j := ActualDistances.position_index done r seed.cut.ready.written.unique j inside
  have different : p ≠ y := fun eq => by rw [eq] at pos; omega
  have lower := (head_bounds E r old h x y target w done f t seed).1
  have depth := at_rank E r old h x y target w done f t seed j (by omega) inside
  obtain ⟨_,member,level⟩ := ((first_distances E r old h x y target seed.begins p target (Nat.le_refl _)).mp
    depth).resolve_left (fun equal => different equal.1)
  exact ⟨Relabel.position_mem done r j inside,pos,different,
    owner_not_tail E r old h x y p target seed.begins depth,depth,member,level⟩

theorem kept_fresh (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α) (f t : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t) (i : Nat) (inside : done.idxOf y+1+i < done.length) :
    let p := Relabel.position done r (done.idxOf y+1+i)
    ∀ v ∈ keptRows old x y f p, v ∉ tailWritten r old x y w done f i := by
  let j := done.idxOf y+1+i
  let p := Relabel.position done r j
  obtain ⟨_,position,different,pTail,depth,_,_⟩ := owner_at E r old h x y target w done f t seed j (by dsimp [j]; omega) inside
  change done.idxOf p = j at position
  change ∀ v ∈ keptRows old x y f p, v ∉ tailWritten r old x y w done f i
  intro v kept seen
  obtain ⟨child,away,unmoved⟩ := (member_kept E r old h x y p v f pTail).mp kept
  have row := (later_mem E r old h x y p v pTail).mpr ⟨child,away⟩
  have before := (child_depth E r old h p v child).2.1
  have conflict (k : Nat) (lo : w.last ≤ k) (hi : k < j)
      (another : v ∈ afterRows old x y (Relabel.position done r k)) : False := by
    let q := Relabel.position done r k
    have short : k < done.length := by omega
    have qDepth := at_rank E r old h x y target w done f t seed k lo short
    have qTail := owner_not_tail E r old h x y q target seed.begins qDepth
    have parent := (child_depth E r old h q v ((later_mem E r old h x y q v qTail).mp another).1).2.1
    have rank : done.idxOf q = k := ActualDistances.position_index done r seed.cut.ready.written.unique k short
    have equal := Option.some.inj (before.symm.trans parent)
    rw [equal,rank] at position
    omega
  rcases List.mem_append.mp seen with first | latter
  · rcases List.mem_append.mp first with earlier | head
    · rcases List.mem_append.mp earlier with initial | pre
      · have entire := seed.initial.rowDistinct p depth
        exact (List.nodup_append.mp entire).2.2 v initial v (List.mem_append_left _ row) rfl
      · obtain ⟨k,lo,hi,another⟩ := (seen_rows r old x y v done w.last (done.idxOf y-w.last)).mp pre
        exact conflict k lo (by dsimp [j]; omega) another
    · rcases List.mem_append.mp head with ordinary | offered
      · have yDepth := (head_bounds E r old h x y target w done f t seed).2.2
        have yTail := owner_not_tail E r old h x y y target seed.begins yDepth
        have own := (child_depth E r old h y v ((later_mem E r old h x y y v yTail).mp ordinary).1).2.1
        exact different (Option.some.inj (before.symm.trans own))
      · exact unmoved offered
  · obtain ⟨k,lo,hi,another⟩ := (in_segment r (keptRows old x y f) done (done.idxOf y+1) i v).mp latter
    have lower := (head_bounds E r old h x y target w done f t seed).1
    exact conflict k (by omega) hi (List.mem_filter.mp another).1

theorem earlier_row_written (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y v q : α) (target : Nat) (w : Window) (done : List α) (f t : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t) (i : Nat)
    (known : q ∈ old.order) (depth : old.level q = target) (child : v ∈ old.children q)
    (earlier : done.idxOf q < done.idxOf y+1+i ∨ q = y) :
    v ∈ tailWritten r old x y w done f i := by
  have yBounds := head_bounds E r old h x y target w done f t seed
  have yMem : y ∈ done := List.idxOf_lt_length_iff.mp yBounds.2.1
  by_cases isHead : v = y
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (isHead.symm ▸ yMem)))
  by_cases offered : v ∈ pending f y
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ offered))
  by_cases isOwner : q = y
  · subst q
    have other := owner_not_tail E r old h x y y target seed.begins yBounds.2.2
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
      ((later_mem E r old h x y y v other).mpr ⟨child,isHead⟩)))
  have depthNow := (first_distances E r old h x y target seed.begins q target (Nat.le_refl _)).mpr
    (Or.inr ⟨isOwner,known,depth⟩)
  have region := ((second_window E r old h x y target w done f seed.begins seed.read seed.cut).2.1 q).mpr depthNow
  have member := (List.drop_sublist w.last done).subset region
  have lower := rank_in_drop done seed.cut.ready.written.unique q w.last region
  have atPoint := at_index done r q member
  have other := owner_not_tail E r old h x y q target seed.begins depthNow
  have childRow := (later_mem E r old h x y q v other).mpr ⟨child,isHead⟩
  by_cases before : done.idxOf q < done.idxOf y
  · have row : v ∈ seenRows r old x y done w.last (done.idxOf y-w.last) :=
      (seen_rows r old x y v done w.last _).mpr ⟨_,lower,by omega,atPoint.symm ▸ childRow⟩
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ row))
  · have different : done.idxOf q ≠ done.idxOf y := by
      intro equal
      apply isOwner
      simpa only [at_index done r q member,at_index done r y yMem]
        using congrArg (Relabel.position done r) equal
    have rankEarlier := earlier.resolve_right isOwner
    have row := (member_kept E r old h x y q v f other).mpr ⟨child,isHead,offered⟩
    exact List.mem_append_right _ ((in_segment r (keptRows old x y f) done (done.idxOf y+1) i v).mpr
      ⟨done.idxOf q,by omega,rankEarlier,atPoint.symm ▸ row⟩)

theorem align_kept (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α) (f t s : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t) (i : Nat) (inside : done.idxOf y+1+i < done.length)
    (ready : OrdinaryBFSParentBody.Ready r (fromState old w.write) (tailWritten r old x y w done f i) s) :
    let p := Relabel.position done r (done.idxOf y+1+i)
    fast s p (keptRows old x y f p) → Aligned s.numbering (keptRows old x y f p) := by
  let j := done.idxOf y+1+i
  let p := Relabel.position done r j
  let written := tailWritten r old x y w done f i
  obtain ⟨pMem,pRank,pOther,pTail,_,pOld,pDepth⟩ := owner_at E r old h x y target w done f t seed j (by dsimp [j]; omega) inside
  change done.idxOf p = j at pRank
  change old.level p = target at pDepth
  change fast s p (keptRows old x y f p) → Aligned s.numbering (keptRows old x y f p)
  have yBounds := head_bounds E r old h x y target w done f t seed
  have yMem : y ∈ done := List.idxOf_lt_length_iff.mp yBounds.2.1
  have yWritten : y ∈ written :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ yMem))
  have pendingWritten (v : α) (mem : v ∈ pending f y) : v ∈ written :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ mem))
  have remaining : retained old p written = keptRows old x y f p := by
    rw [retained,keptRows,later_row E r old h x y p pTail,List.filter_filter]
    apply List.filter_congr
    intro v child
    by_cases same : v = y
    · subst v
      simp [yWritten]
    · by_cases offer : v ∈ pending f y
      · simp [same,offer,pendingWritten v offer]
      · have untouched := kept_fresh E r old h x y target w done f t seed i inside v
          ((member_kept E r old h x y p v f pTail).mpr ⟨child,same,offer⟩)
        simp [same,offer,show v ∉ written from untouched]
  cases actual : keptRows old x y f p with
  | nil => intro _ k v lookup; simp at lookup
  | cons first rest =>
    intro quick
    have orig := ((member_kept E r old h x y p first f pTail).mp (by simp [actual])).1
    obtain ⟨firstOld,firstOwn,firstDepth⟩ := child_depth E r old h p first orig
    have firstNotRoot : first ≠ r := by intro eq; rw [eq,h.view.root_parent] at firstOwn; cases firstOwn
    have earlier (v : α) (mem : v ∈ old.order.take (old.order.idxOf first)) : v ∈ written := by
      have vOld := (List.take_sublist _ _).subset mem
      have rank := rank_of_take E r old h _ v mem
      by_cases shallow : old.level v ≤ target
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (original_covered E r old h x y v target w done f t seed vOld shallow)))
      have oneStep : old.level v = target+1 := by
        have sorted := h.view.sorted (old.order.idxOf v) (old.order.idxOf first) (by omega)
          (List.idxOf_lt_length_of_mem firstOld)
        rw [at_index old.order r v vOld,at_index old.order r first firstOld] at sorted
        omega
      have notRoot : v ≠ r := by intro same; rw [same,h.view.root_level] at oneStep; omega
      obtain ⟨q,qOld,_,qOwn,levels⟩ := h.view.parents v vOld notRoot
      have qDepth : old.level q = target := by omega
      have member : v ∈ old.children q := by rw [h.childLists]; simp [vOld,qOwn]
      by_cases equal : q = p
      · subst q
        by_cases included : v ∈ written
        · exact included
        · have vIn : v ∈ keptRows old x y f p := by rw [←remaining]; simp [retained,member,included]
          rw [actual] at vIn
          have ranks := (old_ranks_ordered E r old h).sublist (List.filter_sublist (p := fun a => decide (old.parent a = some p)))
          have rowRanks : (first::rest).Pairwise (fun a b => old.order.idxOf a < old.order.idxOf b) := by
            rw [←actual,←remaining,retained]
            have original : (old.children p).Pairwise (fun a b => old.order.idxOf a < old.order.idxOf b) := by
              rw [h.childLists]
              exact ranks
            exact original.sublist List.filter_sublist
          rcases List.mem_cons.mp vIn with same | next
          · rw [same] at rank
            omega
          · have impossible := (List.pairwise_cons.mp rowRanks).1 v next
            omega
      · have qPrior := parent_order E r old h v first q p vOld firstOld notRoot firstNotRoot qOwn firstOwn rank
        have strict : old.order.idxOf q < old.order.idxOf p := by
          apply Nat.lt_of_le_of_ne qPrior
          intro tied
          apply equal
          simpa only [at_index old.order r q qOld,at_index old.order r p pOld]
            using congrArg (Relabel.position old.order r) tied
        by_cases isY : q = y
        · exact earlier_row_written E r old h x y v q target w done f t seed i qOld qDepth member (Or.inr isY)
        · have actualDepth := (first_distances E r old h x y target seed.begins q target (Nat.le_refl _)).mpr
            (Or.inr ⟨isY,qOld,qDepth⟩)
          have qMem := ((OrdinaryBFSFirstLayerExit.layer_semantics E r old h x y target w done f
            seed.begins seed.read seed.cut).1 q).mpr ⟨_,Nat.le_refl _,actualDepth⟩
          have firstNow := seed.order q p qMem pMem isY pOther strict
          exact earlier_row_written E r old h x y v q target w done f t seed i qOld qDepth member
            (Or.inl (by change done.idxOf q < j; rw [←pRank]; exact firstNow))
    exact retained_aligned E r old h w.write s.numbering written p first rest ready.written
      (remaining.trans actual) quick.2 earlier

theorem tail_step (E : α → α → Bool) (succ : α → List α) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α) (f t s : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t) (i : Nat) (inside : done.idxOf y+1+i < done.length)
    (sizes : α → Nat) (counts : Correct r t.tree sizes) (physical : s.tree = t.tree) (queues : s.queues = t.queues)
    (ready : OrdinaryBFSParentBody.Ready r (fromState old w.write) (tailWritten r old x y w done f i) s) :
    let j := done.idxOf y+1+i
    let p := Relabel.position done r j
    ∃ out, s.numbering.read (j+1) = some p ∧ runCountedParent succ r p (target+1) s sizes = some ⟨out,sizes,1⟩ ∧
      out.body.state.tree = t.tree ∧ out.body.state.queues = t.queues ∧
      OrdinaryBFSParentBody.Ready r (fromState old w.write) (tailWritten r old x y w done f (i+1)) out.body.state ∧
      out.body.childVisits ≤ (keptRows old x y f p).length ∧ out.body.adjacencyVisits = 0 ∧
      out.body.treeUnits = 0 ∧ out.linkReads ≤ out.body.childVisits+2 := by
  let j := done.idxOf y+1+i
  let p := Relabel.position done r j
  let row := keptRows old x y f p
  let written := tailWritten r old x y w done f i
  obtain ⟨member,_,different,_,depth,_,_⟩ := owner_at E r old h x y target w done f t seed j (by dsimp [j]; omega) inside
  have represented : ChildRow r s.tree p row := physical.symm ▸ seed.rows p different
  have actualSizes : Correct r s.tree sizes := physical.symm ▸ counts
  have count := correct_read r s.tree sizes p row ready.tree actualSizes represented
  have quiet := kept_quiet E r old h x y p target w done f t seed member different depth
  have noBucket : s.queues.here p = none := by rw [queues]; exact quiet.1
  have noWatch (v : α) (mem : v ∈ row) : s.queues.monitor v = false := by rw [queues]; exact quiet.2 v mem
  have nodup := (row_spec r s.tree ready.tree p row represented).1
  have apart : (written ++ row).Nodup := List.nodup_append.mpr ⟨ready.written.unique,nodup,
    fun v before u child equal => kept_fresh E r old h x y target w done f t seed i inside u child (equal ▸ before)⟩
  have active : p ∈ written :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member))
  have aligned := align_kept E r old h x y target w done f t s seed i inside ready
  obtain ⟨out,ran,shape,finished,visits,arcs,edits,reads⟩ :=
    quiet_dispatch succ r (fromState old w.write) written row s p (target+1) (sizes p) ready active represented
      count noBucket noWatch apart aligned
  have entered : s.numbering.read (j+1) = some p := by
    change s.numbering.read (j+1) = some (Relabel.position done r j)
    rw [ready.written.readDone _ (by simp only [tailWritten,headWritten,List.length_append]; omega)]
    rw [tailWritten,headWritten,List.getElem?_append_left (by simp only [List.length_append]; omega),
      List.getElem?_append_left (by simp only [List.length_append]; omega),List.getElem?_append_left inside,
      List.getElem?_eq_getElem inside,Relabel.position_eq done r j inside]
  exact ⟨out,entered,quiet_lift succ r p (target+1) s sizes out noBucket ran,by rw [shape]; exact physical,
    by rw [shape]; exact queues,by simpa only [written,tailWritten,segment,List.append_assoc,row,p,j] using finished,
    visits,arcs,edits,reads⟩

theorem tail_range (E : α → α → Bool) (succ : α → List α) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α) (f t s : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t) (i fuel : Nat) (inside : done.idxOf y+1+i+fuel ≤ done.length)
    (sizes : α → Nat) (counts : Correct r t.tree sizes) (physical : s.tree = t.tree) (queues : s.queues = t.queues)
    (ready : OrdinaryBFSParentBody.Ready r (fromState old w.write) (tailWritten r old x y w done f i) s) :
    ∃ out, runCountedRange succ r target fuel (done.idxOf y+1+i) s sizes = some out ∧
      out.cursor.body.state.tree = t.tree ∧ out.cursor.body.state.queues = t.queues ∧ out.sizes = sizes ∧
      OrdinaryBFSParentBody.Ready r (fromState old w.write) (tailWritten r old x y w done f (i+fuel))
        out.cursor.body.state ∧
      out.cursor.body.childVisits + (segment r (keptRows old x y f) done (done.idxOf y+1) i).length ≤
        (segment r (keptRows old x y f) done (done.idxOf y+1) (i+fuel)).length ∧
      out.cursor.body.adjacencyVisits = 0 ∧ out.cursor.body.treeUnits = 0 ∧
      out.cursor.linkReads ≤ out.cursor.body.childVisits+2*fuel ∧ out.countUnits = fuel := by
  induction fuel generalizing i s with
  | zero =>
    exact ⟨⟨⟨⟨s,0,0,0⟩,0⟩,sizes,0⟩,rfl,physical,queues,rfl,
      by simpa only [Nat.add_zero] using ready,by simp,rfl,rfl,by simp,rfl⟩
  | succ fuel ih =>
    obtain ⟨first,read,ran,firstTree,firstQueues,next,visits,arcs,edits,reads⟩ :=
      tail_step E succ r old h x y target w done f t s seed i (by omega) sizes counts physical queues ready
    obtain ⟨later,traversed,lastTree,lastQueues,lastSizes,lastReady,lastVisits,lastArcs,lastEdits,lastReads,lastUnits⟩ :=
      ih (s := first.body.state) (i := i+1) (by omega) firstTree firstQueues next
    have start : done.idxOf y+1+(i+1) = done.idxOf y+1+i+1 := by omega
    rw [start] at traversed
    have nextOffset : i+(fuel+1) = i+1+fuel := by omega
    refine ⟨join ⟨first,sizes,1⟩ later,?_,lastTree,lastQueues,lastSizes,?_,?_,?_,?_,?_,?_⟩
    · simp [runCountedRange,read,ran,traversed]
    · simpa only [join,combine,nextOffset] using lastReady
    · change first.body.childVisits+later.cursor.body.childVisits+
        (segment r (keptRows old x y f) done (done.idxOf y+1) i).length ≤ _
      simp only [segment,List.length_append] at lastVisits
      rw [nextOffset]
      omega
    · simp [join,combine,arcs,lastArcs]
    · simp [join,combine,edits,lastEdits]
    · change first.linkReads+later.cursor.linkReads ≤
        first.body.childVisits+later.cursor.body.childVisits+2*(fuel+1)
      omega
    · simp [join,lastUnits,Nat.add_comm]

end DynamicLexBFS.OrdinaryBFSAfterHeadLoop
