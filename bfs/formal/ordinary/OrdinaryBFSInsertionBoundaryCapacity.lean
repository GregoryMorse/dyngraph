module
public import OrdinaryBFSIndexedInsertionSuffix
public import OrdinaryBFSInsertionQueueSpace
public import OrdinaryBFSGraphHistory

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. At an actual indexed insertion exit,
the shortest path to the written layer supplies its capacity witness.
The endpoint write and all subsequent tail pops fit that capacity. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionBoundaryCapacity
open OrdinaryBFSIndexedInsertionSuffix OrdinaryBFSIndexedInsertionRuns OrdinaryBFSIndexedLevelExit
open OrdinaryBFSIndexedEmission
open OrdinaryBFSFirstLayerMetric OrdinaryBFSInsertionStop OrdinaryBFSSecondWindow
open OrdinaryBFSInsertionBounds OrdinaryBFSInsertionLevelArray OrdinaryBFSInsertionLabels
open OrdinaryBFSInsertionSuffix OrdinaryBFSNumberingSweep
open OrdinaryBFSBoundaryEdits (popSteps pop_steps)
open OrdinaryBFSIndexedInsertionParent OrdinaryBFSIndexedInsertionQueues
open OrdinaryBFSState OrdinaryBFSInsertionQueues
open OrdinaryBFSIndexedActiveInsertion OrdinaryBFSInsertionQueueSpace OrdinaryBFSNumberingCapacity
open OrdinaryBFSIndexedFirstLayer OrdinaryBFSInsertionFirstExit OrdinaryBFSFirstLayerExit
open OrdinaryBFSIndexedSecondLayer OrdinaryBFSInsertionSecondExit OrdinaryBFSCountedSecond
open OrdinaryBFSPostTailRows OrdinaryBFSCountedParent
open OrdinaryBFSFirstLayerTree OrdinaryBFSInsertionWindow OrdinaryBFSMixedStep OrdinaryBFSCertificateCounts
open OrdinaryBFSGraphEdit OrdinaryBFSGraphStep OrdinaryBFSGraphHistory OrdinaryBFSInsertionCost
open OrdinaryBFSDeletionCost (storedWindow stored_window)
variable {α : Type}

theorem distance_fits (G : α → α → Bool) (r v : α) (d : Nat) (atDepth : AtDistance G r v d)
    (vertices : List α) (allVertices : ∀ u, u ∈ vertices) : d < vertices.length := by
  classical
  let label (u : α) := if found : ∃ k, AtDistance G r u k then Classical.choose found else 0
  have covered : List.range (d+1) ⊆ vertices.map label := by
    intro k inRange
    obtain ⟨w,shortest⟩ := shortest_prefix G r k d v atDepth (by have := List.mem_range.mp inRange; omega)
    refine List.mem_map.mpr ⟨w,allVertices w,?_⟩
    have found : ∃ i, AtDistance G r w i := ⟨k,shortest⟩
    simpa only [label,dite_eq_left found] using distance_determined G r w _ k (Classical.choose_spec found) shortest
  have count := List.nodup_range.length_le_of_subset covered
  simp only [List.length_range,List.length_map] at count
  omega

theorem written_distance [DecidableEq α] (G : α → α → Bool) (r : α)
    (order : List α) (tree : VirtualTree.State α) (out : LevelExit)
    (labels : Labels G r order tree) (ends : EndsAtExit out (order.map (storedLevel tree))) :
    ∃ v, AtDistance G r v out.depth := by
  have nonempty := ends.last
  rw [ends.written out.depth (Nat.le_refl _)] at nonempty
  by_cases found : out.depth ∈ order.map (storedLevel tree)
  · obtain ⟨v,member,atLevel⟩ := List.mem_map.mp found
    obtain ⟨d,value,shortest⟩ := labels.shortest v member
    have same : d = out.depth := by simpa only [storedLevel,value,Option.getD_some] using atLevel
    exact ⟨v,same ▸ shortest⟩
  · simp [LevelEnds.endpoint,found] at nonempty

theorem write_fits (ends : Array Nat) (newNode : Bool) (depth last n : Nat)
    (before : ends.size ≤ n) (current : depth < n) : (writeIndexed ends newNode depth last).1.size ≤ n := by
  unfold writeIndexed
  split
  · simpa only [Array.size_setIfInBounds] using before
  · rename_i outside
    split
    · simp only [Array.size_push]
      omega
    · exact before

theorem finish_fits (ends : Array Nat) (newNode pending : Bool) (depth n : Nat) (s t : Numbering α)
    (before : ends.size ≤ n) (current : depth+1 < n) (out : ExitWork)
    (ran : finishIndexed ends newNode pending depth s t = some out) :
    let updated := (writeIndexed ends newNode (depth+1) (t.next-1)).1
    updated.size ≤ n ∧ out.exit.ends.size ≤ n ∧ ∀ k, (popSteps k updated).1.size ≤ n := by
  let updated := (writeIndexed ends newNode (depth+1) (t.next-1)).1
  have cap : updated.size ≤ n := write_fits ends newNode _ _ _ before current
  have pops (k : Nat) : (popSteps k updated).1.size ≤ n := by
    have size := (pop_steps k updated).1
    omega
  refine ⟨cap,?_,pops⟩
  cases read : updated[depth]? with
  | none =>
    have readBack : (writeIndexed ends newNode (depth+1) (t.next-1)).1[depth]? = none := read
    simp [finishIndexed,readBack] at ran
  | some prior =>
    let action := decideExit newNode pending (t.next-1) t.indexSize t.readSize prior
    have readBack : (writeIndexed ends newNode (depth+1) (t.next-1)).1[depth]? = some prior := read
    simp [finishIndexed,readBack] at ran
    rw [←ran]
    change (trimIndexed updated (depth+1) action).1.size ≤ n
    rw [(trim_refines updated (depth+1) action).1]
    cases action
    · exact cap
    · rw [(trim_sizes updated (depth+1)).1]
      omega
    · rw [(trim_sizes updated (depth+1)).2]
      omega

theorem certified_finish_fits [DecidableEq α] (G : α → α → Bool) (r : α)
    (order : List α) (tree : VirtualTree.State α) (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (ends : Array Nat) (newNode pending : Bool) (depth : Nat) (s t : Numbering α) (out : LevelExit)
    (before : ends.size ≤ vertices.length) (labels : Labels G r order tree)
    (exactEnds : EndsAtExit out (order.map (storedLevel tree))) (atDepth : out.depth = depth+1)
    (ran : finishLevel ends newNode pending depth s t = some out) :
    ∃ checked, finishIndexed ends newNode pending depth s t = some checked ∧ checked.exit = out ∧
      let updated := (writeIndexed ends newNode (depth+1) (t.next-1)).1
      updated.size ≤ vertices.length ∧ checked.exit.ends.size ≤ vertices.length ∧
        ∀ k, (popSteps k updated).1.size ≤ vertices.length := by
  obtain ⟨v,metric⟩ := written_distance G r order tree out labels exactEnds
  have cap := distance_fits G r v out.depth metric vertices allVertices
  rw [atDepth] at cap
  obtain ⟨checked,actual,eq,_,_⟩ := finish_refines ends newNode pending depth s t out ran
  exact ⟨checked,actual,eq,finish_fits ends newNode pending depth vertices.length s t before cap checked actual⟩

def LayerEndsFit (n : Nat) (ends : Array Nat) (newNode : Bool) (depth : Nat)
    (s : IndexedBody α) (out : Layer α) : Prop :=
  let updated := (writeIndexed ends newNode (depth+1) (out.run.body.numbering.next-1)).1
  finishIndexed ends newNode out.run.body.queues.laterPending depth s.numbering out.run.body.numbering =
    some out.boundary ∧
    updated.size ≤ n ∧ out.boundary.exit.ends.size ≤ n ∧ ∀ k, (popSteps k updated).1.size ≤ n

theorem layer_fits [DecidableEq α] (succ : α → List α) (r : α) (newNode : Bool)
    (G : α → α → Bool) (vertices order : List α) (allVertices : ∀ v, v ∈ vertices)
    (f : Frame α) (s : IndexedBody α) (model : BodyMatch s f.state) (marked : Marked f.state.queues)
    (out : LayerReturn α) (ran : runLayer succ r newNode f = some out)
    (depth : out.exit.depth = f.ownerDepth+1) (before : f.ends.size ≤ vertices.length)
    (labels : Labels G r order out.raw.cursor.body.state.tree)
    (exactEnds : EndsAtExit out.exit (order.map (storedLevel out.raw.cursor.body.state.tree))) :
    ∃ checked, layerIndexed succ r newNode f.first f.last f.ownerDepth f.ends s f.sizes = some checked ∧
      Matches checked.run out.raw.cursor.body ∧ checked.run.sizes = out.raw.sizes ∧
      checked.boundary.exit = out.exit ∧ LayerEndsFit vertices.length f.ends newNode f.ownerDepth s checked := by
  obtain ⟨checked,metered,related,sizes,ends,_⟩ := layer_refines succ r newNode f s model marked out ran
  let raw := out.raw.cursor.body.state
  have arms : ∃ capacity, finishIndexed f.ends newNode checked.run.body.queues.laterPending f.ownerDepth
      s.numbering checked.run.body.numbering = some capacity ∧ capacity = checked.boundary := by
    unfold layerIndexed at metered
    cases ranRange : OrdinaryBFSIndexedInsertionRange.rangeIndexed succ r f.ownerDepth true
        (f.last+1-f.first) (f.first-1) s f.sizes with
    | none => simp [ranRange] at metered
    | some run =>
      cases cut : finishIndexed f.ends newNode run.body.queues.laterPending f.ownerDepth s.numbering
          run.body.numbering with
      | none => simp [ranRange,cut] at metered
      | some exit =>
        have equal : (⟨run,exit⟩ : Layer α) = checked := by simpa [ranRange,cut] using metered
        subst checked
        exact ⟨exit,cut,rfl⟩
  obtain ⟨capacity,finish,eq⟩ := arms
  rw [eq] at finish
  obtain ⟨v,shortest⟩ := written_distance G r order raw.tree out.exit labels exactEnds
  have shape := distance_fits G r v out.exit.depth shortest vertices allVertices
  rw [depth] at shape
  exact ⟨checked,metered,related,sizes,ends,finish,
    finish_fits f.ends newNode checked.run.body.queues.laterPending f.ownerDepth vertices.length
      s.numbering checked.run.body.numbering before shape checked.boundary finish⟩

def SweepExitFit (n : Nat) (ends : Array Nat) (newNode : Bool) (depth : Nat)
    (s : IndexedBody α) (out : Layer α) : Prop :=
  LayerEndsFit n ends newNode depth s out ∧ QueueFits out.run.body.queues n ∧
    out.run.body.numbering.indexSize ≤ n ∧ out.run.body.numbering.readSize ≤ n

inductive SuffixStages [DecidableEq α] (succ : α → List α) (r : α) (newNode : Bool) (n : Nat) :
    Nat → Nat → Nat → Nat → Array Nat → IndexedBody α → (α → Nat) → Prop where
  | stop {fuel first last depth ends s sizes out}
      (ran : layerIndexed succ r newNode first last depth ends s sizes = some out)
      (fit : SweepExitFit n ends newNode depth s out) (finished : out.boundary.exit.action ≠ .keepGoing) :
      SuffixStages succ r newNode n (fuel+1) first last depth ends s sizes
  | next {fuel first last depth ends s sizes out}
      (ran : layerIndexed succ r newNode first last depth ends s sizes = some out)
      (fit : SweepExitFit n ends newNode depth s out) (continued : out.boundary.exit.action = .keepGoing)
      (tail : SuffixStages succ r newNode n fuel out.boundary.exit.first out.boundary.exit.last
        out.boundary.exit.depth out.boundary.exit.ends (rotateBody out.run.body) out.run.sizes) :
      SuffixStages succ r newNode n (fuel+1) first last depth ends s sizes

theorem indexed_suffix_stages [DecidableEq α] (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (succ : α → List α) (x y : α) (target baseWrite : Nat) (newNode : Bool)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (newFlag : newNode = true ↔ y ∉ old.order)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) (fuel : Nat) (done layer scanned : List α)
    (f : Frame α) (inv : Invariant (Dynamic.update true E x y) r y old baseWrite done layer scanned f)
    (positive : 0 < f.ownerDepth) (past : target ≤ f.ownerDepth+1)
    (s : IndexedBody α) (model : BodyMatch s f.state) (marked : Marked f.state.queues)
    (fits : f.ends.size ≤ vertices.length) (returned : Suffix α)
    (executed : suffixIndexed succ r newNode fuel f.first f.last f.ownerDepth f.ends s f.sizes = some returned) :
    SuffixStages succ r newNode vertices.length fuel f.first f.last f.ownerDepth f.ends s f.sizes := by
  induction fuel generalizing done layer scanned f s returned with
  | zero => simp [suffixIndexed] at executed
  | succ fuel ih =>
    obtain ⟨raw,written,seen,ran,depth,_,_,ends,_,ready,labels,_,next,_,_⟩ :=
      run_layer_exact E r old valid succ x y target baseWrite newNode done layer scanned f inv
        begins positive past newFlag successors
    obtain ⟨out,actual,related,sizes,exit,peak⟩ :=
      layer_fits succ r newNode _ vertices _ allVertices f s model marked raw ran depth fits labels ends
    obtain ⟨forward,reverse,_⟩ := indexed_prefix_capacity E r old valid baseWrite _ _ related.model
      ((done ++ layer) ++ written) vertices ready.written allVertices
    have budget : SweepExitFit vertices.length f.ends newNode f.ownerDepth s out :=
      ⟨peak,queue_fits _ _ related.model.queues vertices allVertices,forward,reverse⟩
    by_cases keepGoing : out.boundary.exit.action = .keepGoing
    · obtain ⟨_,future⟩ := next (exit ▸ keepGoing)
      have nextDepth : 0 < (nextFrame raw).ownerDepth := by
        change 0 < raw.exit.depth
        omega
      have nextTarget : target ≤ (nextFrame raw).ownerDepth+1 := by
        change target ≤ raw.exit.depth+1
        omega
      have newSize : (nextFrame raw).ends.size ≤ vertices.length := by
        change raw.exit.ends.size ≤ vertices.length
        rw [←exit]
        exact peak.2.2.1
      let after := rotateBody out.run.body
      have body : BodyMatch after (nextFrame raw).state := rotate_body out.run.body _ related.model
      have tagged : Marked (nextFrame raw).state.queues := rotate_marked _ related.marked
      have call : ∃ last, suffixIndexed succ r newNode fuel out.boundary.exit.first out.boundary.exit.last
          out.boundary.exit.depth out.boundary.exit.ends after out.run.sizes = some last := by
        cases later : suffixIndexed succ r newNode fuel out.boundary.exit.first out.boundary.exit.last
            out.boundary.exit.depth out.boundary.exit.ends after out.run.sizes with
        | none =>
          change suffixIndexed succ r newNode fuel out.boundary.exit.first out.boundary.exit.last
            out.boundary.exit.depth out.boundary.exit.ends
            {out.run.body with queues := rotateIndexed out.run.body.queues} out.run.sizes = none at later
          simp [suffixIndexed,actual,keepGoing,later] at executed
        | some value => exact ⟨value,rfl⟩
      obtain ⟨later,executedNext⟩ := call
      rw [exit,sizes] at executedNext
      have laterStages := ih (done ++ layer) written seen (nextFrame raw) future nextDepth nextTarget
        after body tagged newSize later executedNext
      change SuffixStages succ r newNode vertices.length fuel raw.exit.first raw.exit.last raw.exit.depth
        raw.exit.ends after raw.raw.sizes at laterStages
      rw [←exit,←sizes] at laterStages
      exact .next actual budget keepGoing laterStages
    · exact .stop actual budget keepGoing

theorem indexed_first_boundary [DecidableEq α] (E : α → α → Bool) (r x y : α) (c : Certificate α)
    (valid : ValidCertificate E r c) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState c.view) x y = .sweep target)
    (succ : α → List α) (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) :
    let cached := fromState c.view 1
    let newNode := (c.tree.level y).isNone
    ∃ w first raw done exit,
      storedWindow c.ends r x target = some w ∧
      firstIndexed succ r c.tree cached c.sizes c.ends x y target = some first ∧
      runFirstLayer succ r c.view c.tree c.sizes x y target = some raw ∧
      Matches first.run raw.run.body ∧ first.last = raw.last ∧
      first.run.sizes = afterSizes c.sizes x (c.view.parent y) ∧
      FirstStage (Dynamic.update true E x y) r c.view w target raw exit.exit done ∧
      SweepExitFit vertices.length c.ends newNode (target-1)
        ⟨c.tree,{cached with next := w.write},(startIndexed x y).1⟩ ⟨first.run,exit⟩ := by
  let cached := fromState c.view 1
  let newNode := (c.tree.level y).isNone
  obtain ⟨w,raw,exit,done,read,ran,finish,_,stage⟩ := first_exit_exact E succ r c.view valid.view c.tree
    valid.linked c.sizes valid.cached x y target begins (successors y) c.ends valid.endpoints newNode
    (new_flag r c.view c.tree valid.linked y)
  have position : c.view.index x = some (c.view.order.idxOf x+1) := by
    simp [valid.view.index x,(active_bounds c.view x y target begins).1]
  have parent := congrArg (fun fields : AuxFields.State α => fields.parent y)
    (linked_fields E r c.view c.tree valid.view valid.linked)
  obtain ⟨first,actual,matched,last,sizes,_⟩ := first_refines succ r c.view c.tree cached rfl c.sizes c.ends
    valid.endpoints x y target parent w read _ position raw ran
  have readWindow := (stored_window c.view c.ends valid.endpoints r x target).trans read
  have initial := Nat.le_trans (boundaries_le_order E r c valid)
    (valid.view.view.bfs.2.1.length_le_of_subset (fun v _ => allVertices v))
  obtain ⟨v,metric⟩ := written_distance _ r done raw.run.body.state.tree exit stage.labels stage.endpoints
  have indexFits := distance_fits _ r v exit.depth metric vertices allVertices
  have targetFits : target-1+1 < vertices.length := by
    have equality := stage.depth
    have positive := (active_bounds c.view x y target begins).2.1
    omega
  obtain ⟨boundary,metered,equal,_,_⟩ := finish_refines c.ends newNode raw.run.body.state.queues.laterPending
    (target-1) (fromState c.view w.write) raw.run.body.state.numbering exit finish
  have meteredExit : finishIndexed c.ends newNode first.run.body.queues.laterPending (target-1)
      {cached with next := w.write} first.run.body.numbering = some boundary := by
    rw [matched.model.queues.pending,matched.model.numbering]
    exact metered
  obtain ⟨forward,reverse,_⟩ := indexed_prefix_capacity E r c.view valid.view w.write _ _ matched.model
    done vertices stage.ready.written allVertices
  refine ⟨w,first,raw,done,boundary,readWindow,actual,ran,matched,last,sizes,equal.symm ▸ stage,?_,
    queue_fits _ _ matched.model.queues vertices allVertices,forward,reverse⟩
  exact ⟨meteredExit,finish_fits c.ends newNode first.run.body.queues.laterPending _ _ _ _
    initial targetFits boundary meteredExit⟩

theorem indexed_second_boundary [DecidableEq α] (E : α → α → Bool) (r x y : α) (c : Certificate α)
    (valid : ValidCertificate E r c) (target : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState c.view) x y = .sweep target)
    (succ : α → List α) (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices)
    (w : Window) (read : storedWindow c.ends r x target = some w) (first : FirstLayer α)
    (raw : LayerResult α) (ran : runFirstLayer succ r c.view c.tree c.sizes x y target = some raw)
    (matched : Matches first.run raw.run.body) (last : first.last = raw.last)
    (sizes : first.run.sizes = afterSizes c.sizes x (c.view.parent y)) (done : List α) (exit : LevelExit)
    (stage : FirstStage (Dynamic.update true E x y) r c.view w target raw exit done)
    (keepGoing : exit.action = .keepGoing) (fits : exit.ends.size ≤ vertices.length) :
    let newNode := (c.tree.level y).isNone
    ∃ second rawSecond earlier written,
      secondIndexed succ r y target (exit.first-1) first.last (rotateBody first.run.body) first.run.sizes =
        some second.run ∧
      Matches second.run rawSecond.raw.cursor.body ∧ second.run.sizes = rawSecond.raw.sizes ∧
      second.boundary.exit = rawSecond.exit ∧ rawSecond.exit.depth = target+1 ∧
      SweepExitFit vertices.length exit.ends newNode target (rotateBody first.run.body) second ∧
      (rawSecond.exit.action = .keepGoing →
        Invariant (Dynamic.update true E x y) r y c.view w.write earlier written
          (OrdinaryBFSAfterHeadRows.headChildren c.view x y raw.run.body.state) (nextFrame rawSecond)) := by
  let newNode := (c.tree.level y).isNone
  have interval := (stored_window c.view c.ends valid.endpoints r x target).symm.trans read
  obtain ⟨plain,b,earlier,written,plainRan,finish,ready,labels,_,_,depth,_,_,exactEnds,_,_,next⟩ :=
    second_exit_exact E succ r c.view valid.view c.tree valid.linked c.sizes valid.cached x y target begins
      successors newNode (new_flag r c.view c.tree valid.linked y) w raw exit done interval ran stage keepGoing
  have rolled := rotate_body first.run.body raw.run.body.state matched.model
  have marked := rotate_marked _ matched.marked
  obtain ⟨run,_,actual,_,related,counts,_,_⟩ := second_refines succ r y target (exit.first-1) raw
    (rotateBody first.run.body) rolled marked (afterSizes c.sizes x (c.view.parent y)) plain plainRan
  obtain ⟨checked,metered,equal,_,_⟩ := finish_refines exit.ends newNode plain.cursor.body.state.queues.laterPending
    target raw.run.body.state.numbering plain.cursor.body.state.numbering b finish
  have actualFinish : finishIndexed exit.ends newNode run.body.queues.laterPending target
      (rotateBody first.run.body).numbering run.body.numbering = some checked := by
    rw [related.model.queues.pending,related.model.numbering,rolled.numbering]
    exact metered
  obtain ⟨v,shortest⟩ := written_distance _ r (earlier ++ written) plain.cursor.body.state.tree b labels exactEnds
  have capacity := distance_fits _ r v b.depth shortest vertices allVertices
  rw [depth] at capacity
  obtain ⟨forward,reverse,_⟩ := indexed_prefix_capacity E r c.view valid.view w.write _ _ related.model
    (earlier ++ written) vertices ready.written allVertices
  have boundaryFit : LayerEndsFit vertices.length exit.ends newNode target (rotateBody first.run.body) ⟨run,checked⟩ :=
    ⟨actualFinish,finish_fits exit.ends newNode _ _ _ _ _ fits capacity checked actualFinish⟩
  have sweepFit : SweepExitFit vertices.length exit.ends newNode target (rotateBody first.run.body) ⟨run,checked⟩ :=
    ⟨boundaryFit,queue_fits _ _ related.model.queues vertices allVertices,forward,reverse⟩
  exact ⟨⟨run,checked⟩,⟨plain,b⟩,earlier,written,by simpa only [last,sizes] using actual,
    related,counts,equal,depth,sweepFit,next⟩

def ActiveBoundaryTrace [DecidableEq α] (succ : α → List α) (r x y : α) (c : Certificate α)
    (target fuel n : Nat) : Prop :=
    let cached := fromState c.view 1
    let newNode := (c.tree.level y).isNone
    ∃ w first a,
      storedWindow c.ends r x target = some w ∧
      firstIndexed succ r c.tree cached c.sizes c.ends x y target = some first ∧
      SweepExitFit n c.ends newNode (target-1) ⟨c.tree,{cached with next := w.write},(startIndexed x y).1⟩ ⟨first.run,a⟩ ∧
      (a.exit.action = .keepGoing → ∃ second,
        secondIndexed succ r y target (a.exit.first-1) first.last (rotateBody first.run.body) first.run.sizes = some second.run ∧
        SweepExitFit n a.exit.ends newNode target (rotateBody first.run.body) second ∧
        (second.boundary.exit.action = .keepGoing →
          SuffixStages succ r newNode n fuel second.boundary.exit.first second.boundary.exit.last
            second.boundary.exit.depth second.boundary.exit.ends (rotateBody second.run.body) second.run.sizes))

theorem active_boundaries [DecidableEq α] (E : α → α → Bool) (r x y : α) (c : Certificate α)
    (valid : ValidCertificate E r c) (target fuel : Nat)
    (begins : ArxivBFSInsertionGuard.start (guardState c.view) x y = .sweep target)
    (succ : α → List α) (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (vertices : List α) (allVertices : ∀ v, v ∈ vertices) (result : Suffix α)
    (executed : activeIndexed succ r c.tree (fromState c.view 1) c.sizes c.ends x y target fuel = some result) :
    ActiveBoundaryTrace succ r x y c target fuel vertices.length := by
  let cached := fromState c.view 1
  let newNode := (c.tree.level y).isNone
  obtain ⟨w,first,raw,done,a,window,ran,reference,matched,last,sizes,stage,peak⟩ :=
    indexed_first_boundary E r x y c valid target begins succ successors vertices allVertices
  have initialExit : finishIndexed c.ends newNode first.run.body.queues.laterPending (target-1)
      {cached with next := w.write} first.run.body.numbering = some a := peak.1.1
  refine ⟨w,first,a,window,ran,peak,?_⟩
  intro keepGoing
  obtain ⟨second,rawSecond,earlier,written,ranSecond,related,counts,exit,depth,budget,next⟩ :=
    indexed_second_boundary E r x y c valid target begins succ successors vertices allVertices
      w window first raw reference matched last sizes done a.exit stage keepGoing peak.1.2.2.1
  refine ⟨second,ranSecond,budget,?_⟩
  intro more
  have edited : finishIndexed a.exit.ends newNode second.run.body.queues.laterPending target
      first.run.body.numbering second.run.body.numbering = some second.boundary := budget.1.1
  have continuation : ∃ rest, continueIndexed succ r y target fuel newNode first a.exit = some rest := by
    cases continued : continueIndexed succ r y target fuel newNode first a.exit with
    | none => simp [activeIndexed,window,ran,initialExit,keepGoing,continued,cached,newNode] at executed
    | some rest => exact ⟨rest,rfl⟩
  obtain ⟨rest,ranRest⟩ := continuation
  let later := rotateBody second.run.body
  have suffix : ∃ out, suffixIndexed succ r newNode fuel second.boundary.exit.first second.boundary.exit.last
      second.boundary.exit.depth second.boundary.exit.ends later second.run.sizes = some out := by
    cases after : suffixIndexed succ r newNode fuel second.boundary.exit.first second.boundary.exit.last
        second.boundary.exit.depth second.boundary.exit.ends later second.run.sizes with
    | none => simp [continueIndexed,ranSecond,edited,more,after,later] at ranRest
    | some out => exact ⟨out,rfl⟩
  obtain ⟨out,ranSuffix⟩ := suffix
  have inv := next (exit ▸ more)
  have now := rotate_body second.run.body rawSecond.raw.cursor.body.state related.model
  have marked := rotate_marked _ related.marked
  have nextDepth : 0 < (nextFrame rawSecond).ownerDepth := by change 0 < rawSecond.exit.depth; omega
  have fromTarget : target ≤ (nextFrame rawSecond).ownerDepth+1 := by
    change target ≤ rawSecond.exit.depth+1
    omega
  have capacity : (nextFrame rawSecond).ends.size ≤ vertices.length := by
    change rawSecond.exit.ends.size ≤ vertices.length
    rw [←exit]
    exact budget.1.2.2.1
  rw [exit,counts] at ranSuffix
  have checked := indexed_suffix_stages E r c.view valid.view succ x y target w.write newNode begins
    (new_flag r c.view c.tree valid.linked y) successors vertices allVertices fuel earlier written
    (OrdinaryBFSAfterHeadRows.headChildren c.view x y raw.run.body.state) (nextFrame rawSecond) inv
    nextDepth fromTarget later now marked capacity out ranSuffix
  change SuffixStages succ r newNode vertices.length fuel rawSecond.exit.first rawSecond.exit.last
    rawSecond.exit.depth rawSecond.exit.ends later rawSecond.raw.sizes at checked
  rwa [←exit,←counts] at checked

theorem indexed_insertion_boundaries [DecidableEq α] (E : α → α → Bool) (r x y : α)
    (start : Snapshot α) (initial : Maintains E r start) (vertices : List α)
    (allVertices : ∀ v, v ∈ vertices) (distinct : vertices.Nodup) :
    let edited := (edit true start.graph x y).1
    let c := start.cert
    let rows := rowsOf edited.successor
    let cached := fromState c.view 1
    let n := vertices.length
    let m := (OrdinaryBFSAdjacencyStorage.outgoing vertices rows).length
    TableFits edited.successor n m ∧ TableFits edited.predecessor n m ∧
      (insertMetered rows r c.tree cached c.sizes c.ends x y (n+1) = some (.unchanged 16) ∨
      ∃ work target,
        insertIndexed rows r c.tree cached c.sizes c.ends x y (n+1) = some (.repaired work) ∧
        insertMetered rows r c.tree cached c.sizes c.ends x y (n+1) = some (.repaired (releaseScratch work)) ∧
        ActiveBoundaryTrace rows r x y c target (n+1) n ∧ ReleaseFits n work ∧
        Closed (releaseScratch work).run.body.queues) := by
  let c := start.cert
  let cached := fromState c.view 1
  let edited := (edit true start.graph x y).1
  let rows := rowsOf edited.successor
  obtain ⟨forward,reverse,result⟩ := indexed_insert_release_space E r x y start.graph _ _ initial.graph
    c initial.valid initial.sparse vertices allVertices distinct
  refine ⟨forward,reverse,?_⟩
  rcases result with idle | ⟨work,indexed,metered,fit,closed⟩
  · exact .inl idle
  have guard := guard_refines E r c.view initial.valid.view c.tree initial.valid.linked cached rfl
  have reference := (edit_correct true E start.graph _ _ initial.graph x y).1
  have current := exact_of_stores _ _ _ _ reference
  cases next : ArxivBFSInsertionGuard.start (guardState c.view) x y with
  | unchanged => simp [insertIndexed,guard,next,cached] at indexed
  | missing => simp [insertIndexed,guard,next,cached] at indexed
  | sweep target =>
    have chosen : ∃ out, activeIndexed rows r c.tree cached c.sizes c.ends x y target (vertices.length+1) = some out := by
      cases ran : activeIndexed rows r c.tree cached c.sizes c.ends x y target (vertices.length+1) with
      | none => simp [insertIndexed,guard,next,ran,rows,edited,cached] at indexed
      | some out => exact ⟨out,rfl⟩
    obtain ⟨out,ran⟩ := chosen
    have traced := active_boundaries E r x y c initial.valid target (vertices.length+1) next rows
      current.successor vertices allVertices out ran
    exact .inr ⟨work,target,indexed,metered,traced,fit,closed⟩

end DynamicLexBFS.OrdinaryBFSInsertionBoundaryCapacity
