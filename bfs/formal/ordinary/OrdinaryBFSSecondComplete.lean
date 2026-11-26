module
public import OrdinaryBFSAfterHeadLoop

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. The complete counted second sweep emits exactly the next
shortest-distance layer. Every emitted vertex has the stored level and
a real parent edge from the preceding layer. -/
namespace DynamicLexBFS.OrdinaryBFSSecondComplete
open OrdinaryBFSState OrdinaryBFSInsertionWindow OrdinaryBFSInitialParent OrdinaryBFSNumberingSweep
open OrdinaryBFSInsertionQueues OrdinaryBFSFirstLayerMetric OrdinaryBFSSecondWindow OrdinaryBFSSecondHead
open OrdinaryBFSSecondBeforeHead OrdinaryBFSAfterHeadRows OrdinaryBFSAfterHeadLoop OrdinaryBFSSecondFrontier
open OrdinaryBFSPostTailRows OrdinaryBFSAfterTailCut OrdinaryBFSFirstLayerExit OrdinaryBFSFirstLayerTree
open OrdinaryBFSCountedParent OrdinaryBFSCountedSecond OrdinaryBFSLiveChildChain OrdinaryBFSRowCounts OrdinaryBFSParentLoop
open OrdinaryBFSFirstLayerParents OrdinaryBFSLayerTrace OrdinaryBFSRemainingLayer Completion
variable {α : Type} [DecidableEq α]

def secondLayer (r : α) (old : State α) (x y : α) (w : Window) (done : List α)
    (f : OrdinaryBFSParentBody.State α) : List α :=
  (seenRows r old x y done w.last (done.idxOf y-w.last) ++ headChildren old x y f) ++
    segment r (keptRows old x y f) done (done.idxOf y+1) (done.length-(done.idxOf y+1))

theorem final_written (r : α) (old : State α) (x y : α) (w : Window) (done : List α)
    (f : OrdinaryBFSParentBody.State α) :
    tailWritten r old x y w done f (done.length-(done.idxOf y+1)) =
      done ++ secondLayer r old x y w done f := by
  simp only [tailWritten,headWritten,secondLayer,List.append_assoc]

theorem layer_coverage (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α) (f t : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t) (v : α) :
    v ∈ secondLayer r old x y w done f ↔ AtDistance (Dynamic.update true E x y) r v (target+1) := by
  obtain ⟨lower,upper,headDistance⟩ := head_bounds E r old h x y target w done f t seed
  let fuel := done.length-(done.idxOf y+1)
  have stop : done.idxOf y+1+fuel = done.length := by dsimp [fuel]; omega
  constructor
  · intro member
    rcases List.mem_append.mp member with early | late
    · rcases List.mem_append.mp early with before | head
      · obtain ⟨j,lo,hi,row⟩ := (seen_rows r old x y v done w.last (done.idxOf y-w.last)).mp before
        have layer := at_rank E r old h x y target w done f t seed j lo (by omega)
        exact seed.initial.rowDepth _ layer v (List.mem_append_left _ row)
      · exact seed.initial.rowDepth y headDistance v head
    · obtain ⟨j,lo,hi,row⟩ := (in_segment r (keptRows old x y f) done (done.idxOf y+1) fuel v).mp late
      have active := at_rank E r old h x y target w done f t seed j (by omega) (by omega)
      exact seed.initial.rowDepth _ active v (List.mem_append_left _ (List.mem_filter.mp row).1)
  · intro depth
    obtain ⟨p,pDistance,pSource⟩ := seed.initial.cover v depth
    by_cases isHead : p = y
    · subst p
      exact List.mem_append_left _ (List.mem_append_right _ pSource)
    · have outDepth := ((first_distances E r old h x y target seed.begins p target (Nat.le_refl _)).mp
        pDistance).resolve_left (fun eq => isHead eq.1)
      have pres := ((second_window E r old h x y target w done f seed.begins seed.read seed.cut).2.1 p).mpr pDistance
      have pRank := List.idxOf_lt_length_of_mem ((List.drop_sublist w.last done).subset pres)
      have inOld : v ∈ afterRows old x y p := by
        have none := seed.initial.emptyOthers p isHead
        simpa [bucket,none] using pSource
      have owner := owner_not_tail E r old h x y p target seed.begins pDistance
      have child := ((later_mem E r old h x y p v owner).mp inOld).1
      have written := earlier_row_written E r old h x y v p target w done f t seed fuel
        outDepth.2.1 outDepth.2.2 child (Or.inl (by omega))
      rw [final_written r old x y w done f] at written
      refine (List.mem_append.mp written).resolve_left ?_
      intro oldMem
      obtain ⟨d,bd,early⟩ := ((layer_semantics E r old h x y target w done f seed.begins seed.read seed.cut).1 v).mp oldMem
      have impossible := distance_determined _ r v d (target+1) early depth
      omega

theorem layer_fields (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α) (f t : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t)
    (headReady : OrdinaryBFSParentBody.Ready r (fromState old w.write) (headWritten r old x y w done f) t)
    (v : α) (member : v ∈ secondLayer r old x y w done f) :
    t.tree.level v = some (target+1) ∧ ∃ p, AtDistance (Dynamic.update true E x y) r p target ∧
      VirtualTree.parent r t.tree v = some p ∧ Dynamic.update true E x y p v = true := by
  obtain ⟨lower,upper,yDistance⟩ := head_bounds E r old h x y target w done f t seed
  let fuel := done.length-(done.idxOf y+1)
  have stop : done.idxOf y+1+fuel = done.length := by dsimp [fuel]; omega
  have ordinary (p : α) (other : p ≠ y) (pDistance : AtDistance (Dynamic.update true E x y) r p target)
      (row : v ∈ afterRows old x y p) (outside : v ∉ headChildren old x y f) :
      t.tree.level v = some (target+1) ∧ ∃ p, AtDistance (Dynamic.update true E x y) r p target ∧
        VirtualTree.parent r t.tree v = some p ∧ Dynamic.update true E x y p v = true := by
    have tail := owner_not_tail E r old h x y p target seed.begins pDistance
    obtain ⟨oldRow,away⟩ := (later_mem E r old h x y p v tail).mp row
    obtain ⟨seen,previous,childDepth⟩ := child_depth E r old h p v oldRow
    have pOldDepth := (((first_distances E r old h x y target seed.begins p target (Nat.le_refl _)).mp
      pDistance).resolve_left (fun eq => other eq.1)).2.2
    have exactDepth : old.level v = target+1 := by omega
    have value := congrArg (fun a : AuxFields.State α => a.level v) seed.cut.fields
    have before : f.tree.level v = some (target+1) := by
      simpa [VirtualTree.fields,AuxFields.put,oldFields,guardState,seen,away,exactDepth] using value
    have belongs := ((row_spec r f.tree seed.cut.ready.tree p _ (seed.cut.rows p)).2 v).mp row
    have nonroot : v ≠ r := by intro eq; rw [eq,h.view.root_parent] at previous; cases previous
    obtain ⟨q,_,edge,owns,_⟩ := h.view.parents v seen nonroot
    have same := Option.some.inj (owns.symm.trans previous)
    exact ⟨(seed.effects.level v outside).trans before,p,pDistance,(seed.effects.parent v outside).trans belongs,
      ArxivBFSMonotonic.insert_includes E x y p v (same ▸ edge)⟩
  rcases List.mem_append.mp member with early | late
  · rcases List.mem_append.mp early with before | head
    · obtain ⟨j,lo,hi,row⟩ := (seen_rows r old x y v done w.last (done.idxOf y-w.last)).mp before
      let p := Relabel.position done r j
      have inside : j < done.length := by omega
      have pos : done.idxOf p = j := ActualDistances.position_index done r seed.cut.ready.written.unique j inside
      have other : p ≠ y := by intro eq; rw [eq] at pos; omega
      have q := at_rank E r old h x y target w done f t seed j lo inside
      have apart := (List.nodup_append.mp headReady.written.unique).2.2
      exact ordinary p other q row (fun both => apart v (List.mem_append_right _ before) v both rfl)
    · obtain ⟨parent,level⟩ := seed.effects.written v head
      exact ⟨level,y,yDistance,parent,seed.arcs v head⟩
  · obtain ⟨j,lo,hi,kept⟩ := (in_segment r (keptRows old x y f) done (done.idxOf y+1) fuel v).mp late
    let p := Relabel.position done r j
    obtain ⟨_,_,other,tail,depth,_,_⟩ := owner_at E r old h x y target w done f t seed j (by omega) (by omega)
    obtain ⟨child,_,unmoved⟩ := (member_kept E r old h x y p v f tail).mp kept
    have outside : v ∉ headChildren old x y f := by
      intro hit
      rcases List.mem_append.mp hit with sameRow | offered
      · have yTail := owner_not_tail E r old h x y y target seed.begins yDistance
        have there := (child_depth E r old h y v ((later_mem E r old h x y y v yTail).mp sameRow).1).2.1
        have here := (child_depth E r old h p v child).2.1
        exact other (Option.some.inj (here.symm.trans there))
      · exact unmoved offered
    exact ordinary p other depth (List.mem_filter.mp kept).1 outside

theorem new_layer_scanned (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y : α) (target : Nat) (w : Window) (done : List α) (f t : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t) (v : α)
    (depth : AtDistance (Dynamic.update true E x y) r v (target+1))
    (new : ∀ _ : v ∈ old.order, target+1 < old.level v) :
    v ∈ headChildren old x y f := by
  obtain ⟨p,parentDepth,found⟩ := seed.initial.cover v depth
  by_cases head : p = y
  · exact head ▸ found
  · have empty := seed.initial.emptyOthers p head
    have row : v ∈ afterRows old x y p := by simpa [bucket,empty] using found
    have owner := owner_not_tail E r old h x y p target seed.begins parentDepth
    have child := ((later_mem E r old h x y p v owner).mp row).1
    have original := ((first_distances E r old h x y target seed.begins p target (Nat.le_refl _)).mp
      parentDepth).resolve_left (fun eq => head eq.1)
    obtain ⟨seen,_,levels⟩ := child_depth E r old h p v child
    have bound := new seen
    have pLevel := original.2.2
    omega

theorem earliest_label (E : α → α → Bool) (r : α) (old : State α) (h : Valid E r old)
    (x y p v : α) (target : Nat) (w : Window) (done : List α) (f t : OrdinaryBFSParentBody.State α)
    (seed : Seed E r old x y target w done f t)
    (depth : AtDistance (Dynamic.update true E x y) r v (target+1))
    (pDepth : AtDistance (Dynamic.update true E x y) r p target)
    (stored : VirtualTree.parent r t.tree v = some p) (edge : Dynamic.update true E x y p v = true) :
    Earliest (Dynamic.update true E x y) done p v := by
  let G := Dynamic.update true E x y
  have yDepth := (head_bounds E r old h x y target w done f t seed).2.2
  have vOther : v ≠ y := by
    intro eq
    have value : AtDistance G r y (target+1) := eq ▸ depth
    have bad := distance_determined G r y (target+1) target value yDepth
    omega
  have vRoot : v ≠ r := by
    intro eq
    have value : AtDistance G r r (target+1) := eq ▸ depth
    have bad := value.2 0 .root
    omega
  have atParents (q : α) (parentDepth : AtDistance G r q target) : q ∈ done :=
    ((layer_semantics E r old h x y target w done f seed.begins seed.read seed.cut).1 q).mpr
      ⟨target,Nat.le_refl _,parentDepth⟩
  have pMem := atParents p pDepth
  have pOld (q : α) (neq : q ≠ y) (distance : AtDistance G r q target) :
      q ∈ old.order ∧ old.level q = target :=
    (((first_distances E r old h x y target seed.begins q target (Nat.le_refl _)).mp distance).resolve_left
      (fun same => neq same.1)).2
  have pRoot (q : α) (distance : AtDistance G r q target) : q ≠ r := by
    intro eq
    have atRoot : AtDistance G r r target := eq ▸ distance
    have zero := atRoot.2 0 .root
    have positive := (active_bounds old x y target seed.begins).2.1
    omega
  have parentField : VirtualTree.parent r f.tree v = old.parent v := by
    simpa [VirtualTree.fields,AuxFields.put,oldFields,vOther] using
      congrArg (fun fields : AuxFields.State α => fields.parent v) seed.cut.fields
  have levelField (member : v ∈ old.order) (distance : old.level v = target+1) :
      f.tree.level v = some (target+1) := by
    simpa [VirtualTree.fields,AuxFields.put,oldFields,guardState,vOther,member,distance] using
      congrArg (fun fields : AuxFields.State α => fields.level v) seed.cut.fields
  have compare (a b : α) (am : a ∈ done) (bm : b ∈ done) (oldA : a ∈ old.order) (oldB : b ∈ old.order)
      (an : a ≠ y) (bn : b ≠ y) (prior : old.order.idxOf a ≤ old.order.idxOf b) :
      done.idxOf a ≤ done.idxOf b := by
    rcases Nat.lt_or_eq_of_le prior with less | equal
    · exact Nat.le_of_lt (seed.order a b am bm an bn less)
    · have same : a = b := by
        simpa only [at_index old.order r a oldA,at_index old.order r b oldB]
          using congrArg (Relabel.position old.order r) equal
      simp [same]
  have yTail := owner_not_tail E r old h x y y target seed.begins yDepth
  refine ⟨pMem,edge,?_⟩
  intro q qMem opponent
  apply Nat.le_of_not_gt
  intro beats
  obtain ⟨qd,limited,shortest⟩ :=
    ((layer_semantics E r old h x y target w done f seed.begins seed.read seed.cut).1 q).mp qMem
  have candidate : AtDistance G r q target := by
    have walk : Metric.Walk G r v (qd+1) := .step shortest.1 opponent
    have bound := depth.2 _ walk
    have eq : qd = target := by omega
    exact eq ▸ shortest
  have otherTail := owner_not_tail E r old h x y q target seed.begins candidate
  have oldEdge : E q v = true := by simpa [Dynamic.update,otherTail] using opponent
  by_cases chosenHead : p = y
  · subst p
    have qOther : q ≠ y := by intro eq; rw [eq] at beats; omega
    obtain ⟨qOld,qLevel⟩ := pOld q qOther candidate
    have previousWalk : Metric.Walk E r v (target+1) := by
      rw [←qLevel]
      exact .step (h.view.shortest q qOld).1 oldEdge
    have seen := (h.view.bfs.2.2.1 v).mp (Metric.walk_reachable E r previousWalk)
    have originalShortest := h.view.shortest v seen
    have upper := originalShortest.2 _ previousWalk
    have lower := depth.2 _ (ArxivBFSMonotonic.walk_mono E G
      (ArxivBFSMonotonic.insert_includes E x y) r v _ originalShortest.1)
    have vLevel : old.level v = target+1 := by omega
    obtain ⟨a,aOld,_,chosen,aLevels⟩ := h.view.parents v seen vRoot
    have aLevel : old.level a = target := by omega
    have oldFirst : ParentState.first E r old.order v = some a := h.earliest ▸ chosen
    have original := earliest_le E r old.order v a q h.view.bfs.2.1 vRoot oldFirst qOld oldEdge
    by_cases same : a = y
    · subst a
      have prior := seed.ties.before q qMem beats aOld aLevel
      omega
    · have aDepth := (first_distances E r old h x y target seed.begins a target (Nat.le_refl _)).mpr
        (Or.inr ⟨same,aOld,aLevel⟩)
      have oldRecorded : VirtualTree.parent r f.tree v = some a := parentField.trans chosen
      have raw := (VirtualTree.raw_nonroot r f.tree v a (pRoot a aDepth)).mp oldRecorded
      have assigned : v ∈ headChildren old x y f := by
        apply Classical.byContradiction
        intro outside
        have before := (seed.effects.parent v outside).trans oldRecorded
        exact same (Option.some.inj (before.symm.trans stored))
      have move : v ∈ pending f y := by
        refine (List.mem_append.mp assigned).resolve_left ?_
        intro child
        have ownerY := (child_depth E r old h y v ((later_mem E r old h x y y v yTail).mp child).1).2.1
        exact same (Option.some.inj (chosen.symm.trans ownerY))
      have earlier := ((seed.ties.offers v a vOther (levelField seen vLevel) raw same).mp move).2
      have stillEarlier := compare a q (atParents a aDepth) qMem aOld qOld same qOther original
      omega
  · have outside : v ∉ headChildren old x y f := by
      intro child
      exact chosenHead (Option.some.inj (stored.symm.trans (seed.effects.written v child).1))
    have oldRecorded : VirtualTree.parent r f.tree v = some p := (seed.effects.parent v outside).symm.trans stored
    have recorded : old.parent v = some p := parentField.symm.trans oldRecorded
    have seen : v ∈ old.order := by
      by_cases member : v ∈ old.order
      · exact member
      · rw [h.view.outside v member] at recorded
        cases recorded
    obtain ⟨prior,_,_,previous,levels⟩ := h.view.parents v seen vRoot
    have eq : prior = p := Option.some.inj (previous.symm.trans recorded)
    subst prior
    obtain ⟨ownerOld,ownerLevel⟩ := pOld p chosenHead pDepth
    have vLevel : old.level v = target+1 := by omega
    by_cases challenger : q = y
    · subst q
      have raw := (VirtualTree.raw_nonroot r f.tree v p (pRoot p pDepth)).mp oldRecorded
      have pending := (seed.ties.offers v p vOther (levelField seen vLevel) raw chosenHead).mpr ⟨opponent,beats⟩
      exact outside (List.mem_append_right _ pending)
    · have qOld := (pOld q challenger candidate).1
      have oldFirst : ParentState.first E r old.order v = some p := h.earliest ▸ recorded
      have original := earliest_le E r old.order v p q h.view.bfs.2.1 vRoot oldFirst qOld oldEdge
      have earlier := compare p q pMem qMem ownerOld qOld chosenHead challenger original
      omega

theorem counted_second_complete (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (h : Valid E r old) (tree : VirtualTree.State α) (rel : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (successors : ∀ v, v ∈ succ y ↔ Dynamic.update true E x y y v = true) :
    ∃ w first done out, window old r x target = some w ∧
      runFirstLayer succ r old tree sizes x y target = some first ∧ first.last = done.length ∧
      AtCut r old x y target w w.last done first.run.body.state ∧
      let f := first.run.body.state
      let layer := secondLayer r old x y w done f
      runCountedSecond succ r y target w.last first (afterSizes sizes x (old.parent y)) = some out ∧
      Correct r out.cursor.body.state.tree out.sizes ∧
      OrdinaryBFSParentBody.Ready r (fromState old w.write) (done ++ layer) out.cursor.body.state ∧
      out.cursor.body.state.numbering.next - 1 = done.length+layer.length ∧
      (∀ v, v ∈ layer ↔ AtDistance (Dynamic.update true E x y) r v (target+1)) ∧
      (∀ v ∈ layer, out.cursor.body.state.tree.level v = some (target+1) ∧
        ∃ p, AtDistance (Dynamic.update true E x y) r p target ∧
          VirtualTree.parent r out.cursor.body.state.tree v = some p ∧
          Earliest (Dynamic.update true E x y) done p v) ∧
      out.cursor.body.adjacencyVisits = ((headChildren old x y f).map (fun v => (succ v).length)).sum ∧
      out.cursor.linkReads ≤ out.cursor.body.childVisits + 2*(done.length-w.last) ∧
      out.cursor.body.treeUnits ≤ 36*out.cursor.body.childVisits ∧
      out.countUnits ≤ done.length-w.last+9*(pending f y).length ∧
      (∀ v, (rotateState f).queues.exclude v = true ↔ v = y ∨ v ∈ headChildren old x y f) ∧
      (∀ v, AtDistance (Dynamic.update true E x y) r v (target+1) →
        (∀ _ : v ∈ old.order, target+1 < old.level v) → v ∈ headChildren old x y f) ∧
      (∃ lead scanExit, lead.tree = f.tree ∧ lead.queues = (rotateState f).queues ∧
        scanExit.tree = out.cursor.body.state.tree ∧ scanExit.queues = out.cursor.body.state.queues ∧
        Seed E r old x y target w done f scanExit ∧
        Trace succ r y (target+1) (fromState old w.write) (done ++ seenRows r old x y done w.last (done.idxOf y-w.last))
          (headChildren old x y f) lead scanExit ∧ ChildRow r scanExit.tree y (headChildren old x y f)) := by
  obtain ⟨w,first,done,head,read,firstRan,cut,last,headRan,_,headRank,countsHead,ready,headUnits,_,_,effects,headArcs,
    rows,initial,order,edges,ties,exclusion,scans,headReads,headEdits,headRow,_⟩ :=
    counted_second_head E succ r old h tree rel sizes counts x y target begins successors
  let f := first.run.body.state
  let t := head.passed.cursor.body.state
  let fuel := done.length-(done.idxOf y+1)
  let written := secondLayer r old x y w done f
  have seed : Seed E r old x y target w done f t := ⟨begins,read,cut,effects,initial,order,edges,ties,rows⟩
  obtain ⟨lo,hi,_⟩ := head_bounds E r old h x y target w done f t seed
  have exactFuel : first.last-head.last=fuel := by rw [last,headRank]
  have mark : OrdinaryBFSParentBody.Ready r (fromState old w.write) (headWritten r old x y w done f) t := ready
  have zeroReady : OrdinaryBFSParentBody.Ready r (fromState old w.write) (tailWritten r old x y w done f 0) t := by
    simpa only [tailWritten,segment,List.append_nil] using mark
  obtain ⟨tail,run,tailTree,tailQueues,tailSizes,result,_,tailArcs,tailEdits,tailReads,tailUnits⟩ :=
    tail_range E succ r old h x y target w done f t t seed 0 fuel (by dsimp [fuel]; omega) head.passed.sizes
      countsHead rfl rfl zeroReady
  let out := join head.passed tail
  have continuation : runCountedRange succ r target (first.last-head.last) head.last t head.passed.sizes =
      some tail := by
    rw [exactFuel,headRank]
    simpa only [Nat.add_zero] using run
  have actual : runCountedSecond succ r y target w.last first (afterSizes sizes x (old.parent y)) = some out := by
    rw [resume_from_head succ r y target w.last first _ head headRan,continuation]
    rfl
  have finalReady : OrdinaryBFSParentBody.Ready r (fromState old w.write) (done ++ written) out.cursor.body.state := by
    change OrdinaryBFSParentBody.Ready r (fromState old w.write) (done ++ written) tail.cursor.body.state
    simpa only [Nat.zero_add,fuel,final_written,written] using result
  have cursor : out.cursor.body.state.numbering.next - 1 = done.length+written.length := by
    rw [finalReady.written.next,List.length_append]
    omega
  have finalCounts : Correct r out.cursor.body.state.tree out.sizes := by
    simpa only [out,join,combine,tailTree,tailSizes] using countsHead
  refine ⟨w,first,done,out,read,firstRan,last,cut,actual,finalCounts,finalReady,cursor,
    layer_coverage E r old h x y target w done f t seed,?_,?_,?_,?_,?_,exclusion,
    new_layer_scanned E r old h x y target w done f t seed,?_⟩
  · intro v mem
    obtain ⟨level,p,parentDepth,owner,arc⟩ := layer_fields E r old h x y target w done f t seed mark v mem
    have distance := (layer_coverage E r old h x y target w done f t seed v).mp mem
    have earliest := earliest_label E r old h x y p v target w done f t seed distance parentDepth owner arc
    change tail.cursor.body.state.tree.level v = some (target+1) ∧ _
    refine ⟨tailTree.symm ▸ level,p,parentDepth,?_,earliest⟩
    change VirtualTree.parent r tail.cursor.body.state.tree v = some p
    rw [tailTree]
    exact owner
  · change head.passed.cursor.body.adjacencyVisits+tail.cursor.body.adjacencyVisits = _
    rw [tailArcs,Nat.add_zero]
    exact headArcs
  · change head.passed.cursor.linkReads+tail.cursor.linkReads ≤
      head.passed.cursor.body.childVisits+tail.cursor.body.childVisits+2*(done.length-w.last)
    dsimp [fuel] at tailReads
    omega
  · change head.passed.cursor.body.treeUnits+tail.cursor.body.treeUnits ≤
      36*(head.passed.cursor.body.childVisits+tail.cursor.body.childVisits)
    omega
  · change head.passed.countUnits+tail.countUnits ≤ done.length-w.last+9*(pending f y).length
    change head.passed.countUnits ≤ done.idxOf y - w.last + 1 + 9*(pending f y).length at headUnits
    rw [tailUnits]
    dsimp [fuel]
    omega
  · obtain ⟨lead,startTree,startQueues,traced⟩ := scans
    exact ⟨lead,t,startTree,startQueues,tailTree.symm,tailQueues.symm,seed,traced,headRow⟩

end DynamicLexBFS.OrdinaryBFSSecondComplete
