module
public import OrdinaryBFSInsertionFirstExit
public import OrdinaryBFSInsertionSuffix
public import OrdinaryBFSInsertionSecondOrder
public import OrdinaryBFSInsertionSecondRows

@[expose] public section

set_option autoImplicit false

/-! BFS:25. The second sweep either finishes with the complete reachable
prefix or supplies the numeric entry of the checked repeated phase. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionSecondExit
open OrdinaryBFSState OrdinaryBFSNumberingSweep OrdinaryBFSInsertionWindow
open OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerExit
open OrdinaryBFSCountedParent OrdinaryBFSCountedSecond OrdinaryBFSSecondComplete OrdinaryBFSSecondWindow
open OrdinaryBFSFrontierPriority OrdinaryBFSAfterHeadRows OrdinaryBFSPostTailRows OrdinaryBFSRowCounts
open OrdinaryBFSInsertionBounds OrdinaryBFSInsertionStop OrdinaryBFSInsertionFirstExit OrdinaryBFSInsertionSuffix
open OrdinaryBFSInsertionLabels OrdinaryBFSInsertionQueues
open OrdinaryBFSInsertionSecondOrder OrdinaryBFSFirstLayerParents OrdinaryBFSRepeatSweep
open OrdinaryBFSInsertionLevelArray
open OrdinaryBFSInsertionOwnerRows OrdinaryBFSInsertionSecondRows
variable {α : Type} [DecidableEq α]

theorem second_exit_exact (E : α → α → Bool) (succ : α → List α) (r : α)
    (old : State α) (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length) (x y : α) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (newNode : Bool) (newFlag : newNode = true ↔ y ∉ old.order)
    (w : Window) (first : LayerResult α) (firstExit : LevelExit) (firstDone : List α)
    (read : window old r x target = some w) (ranFirst : runFirstLayer succ r old tree sizes x y target = some first)
    (stage : FirstStage (Dynamic.update true E x y) r old w target first firstExit firstDone)
    (continued : firstExit.action = .keepGoing) :
    ∃ out exit done layer,
      runCountedSecond succ r y target (firstExit.first-1) first (afterSizes sizes x (old.parent y)) = some out ∧
      let raw := out.cursor.body.state
      finishLevel firstExit.ends newNode raw.queues.laterPending target first.run.body.state.numbering
        raw.numbering = some exit ∧
      OrdinaryBFSParentBody.Ready r (fromState old w.write) (done ++ layer) raw ∧
      Labels (Dynamic.update true E x y) r (done ++ layer) raw.tree ∧
      (done ++ layer).Pairwise (ParentOrder r raw.tree (done ++ layer)) ∧
      Correct r raw.tree out.sizes ∧ exit.depth = target+1 ∧ exit.last = (done ++ layer).length ∧
      exit.first ≤ exit.last ∧
      EndsAtExit exit ((done ++ layer).map (storedLevel raw.tree)) ∧
      (∀ p, p ∈ done ∨ (p ∈ done ++ layer ∧ storedLevel raw.tree p < exit.depth) →
        PrefixRow r raw.tree (done ++ layer) p) ∧
      (exit.action ≠ .keepGoing → ∀ v, Completion.Reachable (Dynamic.update true E x y) r v ↔ v ∈ done ++ layer) ∧
      (exit.action = .keepGoing → Invariant (Dynamic.update true E x y) r y old w.write done layer
        (headChildren old x y first.run.body.state) (nextFrame ⟨out,exit⟩)) := by
  obtain ⟨other,first',done,out,log,otherRead,otherRun,last,ran,ready,correct,byDistance,levels,rotated,
    _,sound,_,_,head,entry⟩ :=
    actual_third_frontier_priority E succ r old valid tree linked sizes counts x y target begins successors
  have same : other = w := Option.some.inj (otherRead.symm.trans read)
  subst other
  have firstSame : first' = first := Option.some.inj (otherRun.symm.trans ranFirst)
  subst first'
  let G := Dynamic.update true E x y
  let f := first.run.body.state
  let t := out.cursor.body.state
  let layer := secondLayer r old x y w done f
  have nonempty : layer ≠ [] := by
    obtain ⟨v,metric⟩ := stage.nextExists continued
    exact fun empty => by
      have member := (byDistance v).mpr metric
      change v ∈ layer at member
      rw [empty] at member
      cases member
  obtain ⟨w₁,f₁,done₁,out₁,wRead,fRun,fLast,cut,oRun,_,oReady,_,_,childLabels,_,_,_,_,_,_,
    ⟨_,scanEnd,_,_,endTree,_,seed,_,headRow⟩⟩ :=
    counted_second_complete E succ r old valid tree linked sizes counts x y target begins (successors y)
  have wEq : w₁ = w := Option.some.inj (wRead.symm.trans read)
  subst w₁
  have fEq : f₁ = first := Option.some.inj (fRun.symm.trans ranFirst)
  subst f₁
  have oEq : out₁ = out := Option.some.inj (oRun.symm.trans ran)
  subst out₁
  have completeOrder := prefix_order_eq (fromState old w.write) t.numbering _ _ oReady.written ready.written
  have firstLength : done₁.length = done.length := fLast.symm.trans last
  have split : done₁ = done := by
    have takes := congrArg (List.take done₁.length) completeOrder
    rwa [List.take_left,List.take_left' firstLength.symm] at takes
  subst done₁
  have sameFirstOrder : done = firstDone :=
    prefix_order_eq (fromState old w.write) f.numbering done firstDone cut.ready.written stage.ready.written
  have preserve (v : α) (mem : v ∈ done) :
      VirtualTree.parent r t.tree v = VirtualTree.parent r f.tree v ∧ t.tree.level v = f.tree.level v := by
    have outside : v ∉ headChildren old x y f := by
      intro child
      have next : v ∈ layer := List.mem_append_left _ (List.mem_append_right _ child)
      exact (List.nodup_append.mp ready.written.unique).2.2 v mem v next rfl
    have parent := seed.effects.parent v outside
    have depth := seed.effects.level v outside
    exact ⟨by simpa only [endTree,rotateState] using parent,by simpa only [endTree,rotateState] using depth⟩
  have owners (v : α) (mem : v ∈ layer) : ∃ p, Earliest G done p v ∧ VirtualTree.parent r t.tree v = some p := by
    obtain ⟨p,_,owner,earliest⟩ := (childLabels v mem).2
    exact ⟨p,earliest,owner⟩
  have bothLabels : Labels G r (done ++ layer) t.tree := by
    refine append_labels G r done layer f.tree t.tree (target+1) (sameFirstOrder.symm ▸ stage.labels)
      preserve ?_ ?_ owners
    · intro v member
      exact (entry.through v).mp (List.mem_append_left _ member)
    · intro v mem
      exact ⟨(childLabels v mem).1,(byDistance v).mp mem⟩
  have doneLength : firstDone.length = done.length := stage.returnedEnd.symm.trans last
  have startWrite : f.numbering.next = done.length+1 := by rw [←doneLength]; exact stage.ready.written.next
  have capacity := stage.continues continued
  have previous : firstExit.ends[target]? = some done.length := by
    rw [←doneLength,←stage.last,←stage.depth]
    exact stage.endpoints.last
  have support (p : α) (active : t.queues.later p ≠ none) : p ∈ layer := by
    by_cases scanned : p ∈ headChildren old x y f
    · exact List.mem_append_left _ (List.mem_append_right _ scanned)
    · exact False.elim (active (rotated.emptyOthers p scanned))
  have stop := stop_on_layer E r old valid x y w.write (target+1) newNode done layer _ t newFlag
    ready.written entry ready.marked support
  let lastWrite := (done ++ layer).length
  let action := decideExit newNode t.queues.laterPending lastWrite t.numbering.indexSize t.numbering.readSize done.length
  let updated := writeEnd firstExit.ends newNode (target+1) lastWrite
  let exit : LevelExit := ⟨done.length+1,lastWrite,target+1,action,trim updated (target+1) action⟩
  have result := finish_with_lengths f.numbering t.numbering done.length lastWrite startWrite ready.written.next
    firstExit.ends newNode t.queues.laterPending target previous
  have firstCoverage := (layer_semantics E r old valid x y target w done f begins read cut).1
  have firstLabels : Labels G r done f.tree := sameFirstOrder.symm ▸ stage.labels
  have lowerRows : ∀ p ∈ done, storedLevel f.tree p < target → PrefixRow r f.tree done p :=
    sameFirstOrder.symm ▸ stage.rows
  have priorOwners (p : α) (mem : p ∈ done) : PrefixRow r t.tree (done ++ layer) p := by
    have headModel : VirtualTree.Model r scanEnd.tree := endTree.symm ▸ ready.tree
    have rows := second_processed_rows E r old valid x y target w done f scanEnd seed firstLabels lowerRows
      headRow headModel ready.written.unique p mem
    simpa only [endTree] using rows
  have firstTable : WrittenEnds firstExit.ends target (done.map (storedLevel f.tree)) := by
    rw [sameFirstOrder,←stage.depth]
    exact stage.endpoints.written
  have allocated := (Array.getElem?_eq_some_iff.mp previous).1
  have current := write_reachable_end E r old valid x y newNode newFlag firstExit.ends target lastWrite
    allocated capacity (stage.nextExists continued)
  have endpoints : EndsAtExit exit ((done ++ layer).map (storedLevel t.tree)) :=
    finish_written_layer firstExit.ends newNode t.queues.laterPending target
      t.numbering.indexSize t.numbering.readSize done layer (storedLevel f.tree) (storedLevel t.tree)
      firstTable allocated (fun v mem => congrArg (fun d : Option Nat => d.getD 0) (preserve v mem).2)
      (stored_levels_bounded G r done f.tree firstLabels target (fun v mem => (firstCoverage v).mp mem))
      (fun v mem => by
        have stored : t.tree.level v = some (target+1) := (childLabels v mem).1
        simp only [storedLevel,stored,Option.getD_some])
      nonempty current
  have ordered : layer.Pairwise (ParentOrder r t.tree done) := by
    simpa only [endTree] using second_parent_order E r old valid x y target w done f scanEnd seed
      (List.nodup_append.mp ready.written.unique).2.1
  have wholeOrder : (done ++ layer).Pairwise (ParentOrder r t.tree (done ++ layer)) :=
    OrdinaryBFSInsertionLayerOrder.append_parent_order G r done layer f.tree t.tree target
      firstLabels (VirtualTree.root_normalized r f.tree cut.ready.tree) firstCoverage
      (fun v mem => (preserve v mem).1) (sameFirstOrder.symm ▸ stage.parentOrder)
      ordered owners (fun v mem => (byDistance v).mp mem)
  refine ⟨out,exit,done,layer,?_,result,ready,bothLabels,wholeOrder,correct,rfl,rfl,?_,endpoints,?_,stop.1,?_⟩
  · rw [stage.nextRead,Nat.add_sub_cancel]
    exact ran
  · have written := List.length_pos_iff.mpr nonempty
    change done.length+1 ≤ (done ++ layer).length
    rw [List.length_append]
    omega
  · intro p claim
    rcases claim with already | ⟨member,below⟩
    · exact priorOwners p already
    · rcases List.mem_append.mp member with before | atExit
      · exact priorOwners p before
      · have level : t.tree.level p = some (target+1) := (childLabels p atExit).1
        change storedLevel t.tree p < target+1 at below
        simp only [storedLevel,level,Option.getD_some,Nat.lt_irrefl] at below
  · intro keepsGoing
    have continues : action = .keepGoing := keepsGoing
    refine ⟨⟨rotate_ready r _ _ t ready,correct,levels,head,fun _ => rfl,entry⟩,bothLabels,wholeOrder,rfl,rfl,
      endpoints.last,endpoints.written,?_,?_⟩
    · exact OrdinaryBFSInsertionNextDepth.continuing_has_next E r old valid x y w.write (target+1)
        newNode done layer t ready.written entry.through ready.marked
        (pending_at_next G r old (target+1) _ _ _ log rotated (fun v mem => (sound v mem).1)) continues
    · intro v known
      change old.level v < (trim updated (target+1) action).size
      rw [continues]
      exact Nat.lt_of_lt_of_le (capacity v known) (write_size_mono firstExit.ends newNode (target+1) lastWrite)

end DynamicLexBFS.OrdinaryBFSInsertionSecondExit
