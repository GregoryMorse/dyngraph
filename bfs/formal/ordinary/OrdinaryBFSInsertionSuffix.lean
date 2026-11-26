module
public import OrdinaryBFSInsertionLayerOrder
public import OrdinaryBFSInsertionNextDepth
public import OrdinaryBFSInsertionLevelArray

@[expose] public section

set_option autoImplicit false

/-! BFS:25. Execute the later insertion sweeps from the numeric
read interval. The finite fuel is an upper bound on the appendix
while loop, whose own exit conditions select the returned state. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionSuffix
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSNumberingSweep OrdinaryBFSInsertionBounds
open OrdinaryBFSFrontierPriority OrdinaryBFSRepeatSweep OrdinaryBFSInsertionStop OrdinaryBFSSecondWindow
open OrdinaryBFSCountedParent OrdinaryBFSRowCounts Completion
open OrdinaryBFSInsertionLabels OrdinaryBFSMixedChildren OrdinaryBFSInsertionLayerOrder
open OrdinaryBFSInsertionNextDepth OrdinaryBFSFirstLayerParents
open OrdinaryBFSInsertionLevelArray
open OrdinaryBFSInsertionOwnerRows
variable {α : Type} [DecidableEq α]

structure Frame (α : Type) where
  first : Nat
  last : Nat
  ownerDepth : Nat
  ends : Array Nat
  state : OrdinaryBFSParentBody.State α
  sizes : α → Nat

structure LayerReturn (α : Type) where
  raw : CountedCursor α
  exit : LevelExit

def runLayer (succ : α → List α) (r : α) (newNode : Bool) (f : Frame α) : Option (LayerReturn α) := do
  let out ← runCountedRange succ r f.ownerDepth (f.last+1-f.first) (f.first-1) f.state f.sizes
  let exit ← finishLevel f.ends newNode out.cursor.body.state.queues.laterPending f.ownerDepth
    f.state.numbering out.cursor.body.state.numbering
  return ⟨out,exit⟩

def nextFrame (ret : LayerReturn α) : Frame α :=
  ⟨ret.exit.first,ret.exit.last,ret.exit.depth,ret.exit.ends,
    rotateState ret.raw.cursor.body.state,ret.raw.sizes⟩

def runSuffix (succ : α → List α) (r : α) (newNode : Bool) : Nat → Frame α → Option (LayerReturn α)
  | 0, _ => none
  | fuel+1, f => do
    let ret ← runLayer succ r newNode f
    if ret.exit.action = .keepGoing then runSuffix succ r newNode fuel (nextFrame ret)
    else some ret

structure Invariant (G : α → α → Bool) (r y : α) (old : State α) (baseWrite : Nat)
    (done layer scanned : List α) (f : Frame α) : Prop where
  sweep : Sweep G r y old baseWrite f.ownerDepth done layer scanned f.state f.sizes
  labels : Labels G r (done ++ layer) f.state.tree
  parentOrder : (done ++ layer).Pairwise (ParentOrder r f.state.tree (done ++ layer))
  first : f.first = done.length+1
  last : f.last = (done ++ layer).length
  endValue : f.ends[f.ownerDepth]? = some f.last
  endpoints : WrittenEnds f.ends f.ownerDepth ((done ++ layer).map (storedLevel f.state.tree))
  hasNext : ∃ v, AtDistance G r v (f.ownerDepth+1)
  oldCapacity : ∀ v ∈ old.order, old.level v < f.ends.size

theorem run_layer_exact (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (succ : α → List α) (x y : α) (target baseWrite : Nat) (newNode : Bool) (done layer scanned : List α)
    (f : Frame α) (inv : Invariant (Dynamic.update true E x y) r y old baseWrite done layer scanned f)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target) (positive : 0 < f.ownerDepth)
    (past : target ≤ f.ownerDepth+1) (newFlag : newNode = true ↔ y ∉ old.order)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true) :
    ∃ ret written seen, runLayer succ r newNode f = some ret ∧ ret.exit.depth = f.ownerDepth+1 ∧
      ret.exit.last = ((done ++ layer) ++ written).length ∧
      ret.exit.first ≤ ret.exit.last ∧
      EndsAtExit ret.exit (((done ++ layer) ++ written).map (storedLevel ret.raw.cursor.body.state.tree)) ∧
      Sweep (Dynamic.update true E x y) r y old baseWrite ret.exit.depth (done ++ layer) written seen
        (rotateState ret.raw.cursor.body.state) ret.raw.sizes ∧
      OrdinaryBFSParentBody.Ready r (fromState old baseWrite) ((done ++ layer) ++ written) ret.raw.cursor.body.state ∧
      Labels (Dynamic.update true E x y) r ((done ++ layer) ++ written) ret.raw.cursor.body.state.tree ∧
      ((done ++ layer) ++ written).Pairwise
        (ParentOrder r ret.raw.cursor.body.state.tree ((done ++ layer) ++ written)) ∧
      (ret.exit.action = .keepGoing →
        written ≠ [] ∧ Invariant (Dynamic.update true E x y) r y old baseWrite (done ++ layer) written seen (nextFrame ret)) ∧
      (ret.exit.action ≠ .keepGoing → ∀ v, Reachable (Dynamic.update true E x y) r v ↔ v ∈ (done ++ layer) ++ written) ∧
      (∀ p, p ∈ layer ∨ PrefixRow r f.state.tree (done ++ layer) p →
        PrefixRow r ret.raw.cursor.body.state.tree ((done ++ layer) ++ written) p) := by
  let G := Dynamic.update true E x y
  let before := done ++ layer
  let depth := f.ownerDepth+1
  obtain ⟨out,written,seen,ran,next,newLabels,trace,_,ready,pendingOwners,localOrder,pendingNext,linkedRows⟩ :=
    advance_sweep E succ r old valid x y target baseWrite f.ownerDepth done layer scanned f.state f.sizes
      begins positive past successors inv.sweep
  let t := out.cursor.body.state
  let last := (before ++ written).length
  let action := decideExit newNode t.queues.laterPending last t.numbering.indexSize t.numbering.readSize before.length
  let updated := writeEnd f.ends newNode depth last
  let ret : LayerReturn α := ⟨out,⟨before.length+1,last,depth,action,trim updated depth action⟩⟩
  have exactFinish := finish_on_prefix (fromState old baseWrite) f.state.numbering t.numbering before written
    inv.sweep.ready.written next.ready.written f.ends newNode t.queues.laterPending f.ownerDepth
    (inv.last ▸ inv.endValue)
  have chosen := stop_on_layer E r old valid x y baseWrite depth newNode before written seen t
      newFlag next.ready.written next.entry ready.marked pendingOwners
  have nonempty : written ≠ [] := by
    obtain ⟨v,metric⟩ := inv.hasNext
    intro empty
    have member := (next.entry.owners v).mpr metric
    rw [empty] at member
    cases member
  have preserve (v : α) (known : v ∈ before) :
      VirtualTree.parent r t.tree v = VirtualTree.parent r f.state.tree v ∧ t.tree.level v = f.state.tree.level v := by
    have disjoint := (List.nodup_append.mp ready.written.unique).2.2
    have outside : v ∉ written := fun mem => disjoint v known v mem rfl
    exact unvisited_fields succ r depth (fromState old baseWrite) before written seen f.state t trace v outside
  have distance (v : α) (mem : v ∈ written) : AtDistance G r v depth := (next.entry.owners v).mp mem
  have owners (v : α) (mem : v ∈ written) : ∃ p, Earliest G before p v ∧ VirtualTree.parent r t.tree v = some p := by
    obtain ⟨p,earliest,owner,_⟩ := newLabels v mem
    exact ⟨p,earliest_of_layer G r done layer f.ownerDepth v p inv.sweep.entry.through inv.sweep.entry.owners
      inv.sweep.ready.written.unique (distance v mem) earliest,owner⟩
  have layerOrder : written.Pairwise (ParentOrder r t.tree before) := by
    apply lift_layer_order r t.tree done layer written inv.sweep.ready.written.unique _ localOrder
    intro v mem
    obtain ⟨p,earliest,owner,_⟩ := newLabels v mem
    exact ⟨p,earliest.1,owner⟩
  have allOrder : (before ++ written).Pairwise (ParentOrder r t.tree (before ++ written)) :=
    append_parent_order G r before written f.state.tree t.tree f.ownerDepth inv.labels
      (VirtualTree.root_normalized r f.state.tree inv.sweep.ready.tree)
      inv.sweep.entry.through (fun v mem => (preserve v mem).1) inv.parentOrder layerOrder owners distance
  have allLabels : Labels G r (before ++ written) t.tree := by
    refine append_labels G r before written f.state.tree t.tree depth inv.labels preserve ?_ ?_ owners
    · intro v member
      obtain ⟨d,smaller,metric⟩ := (inv.sweep.entry.through v).mp member
      exact ⟨d,by omega,metric⟩
    · intro v mem
      obtain ⟨p,_,_,stored⟩ := newLabels v mem
      exact ⟨stored,distance v mem⟩
  have allocated := (Array.getElem?_eq_some_iff.mp inv.endValue).1
  have current := write_reachable_end E r old valid x y newNode newFlag f.ends f.ownerDepth last
    allocated inv.oldCapacity inv.hasNext
  have endpoints : EndsAtExit ret.exit ((before ++ written).map (storedLevel t.tree)) :=
    finish_written_layer f.ends newNode t.queues.laterPending f.ownerDepth t.numbering.indexSize
      t.numbering.readSize before written (storedLevel f.state.tree) (storedLevel t.tree)
      inv.endpoints allocated (fun v mem => congrArg (fun d : Option Nat => d.getD 0) (preserve v mem).2)
      (stored_levels_bounded G r before f.state.tree inv.labels f.ownerDepth (fun v mem => (inv.sweep.entry.through v).mp mem))
      (fun v mem => by
        obtain ⟨_,_,_,stored⟩ := newLabels v mem
        change t.tree.level v = some (f.ownerDepth+1) at stored
        simp only [storedLevel,stored,Option.getD_some])
      nonempty current
  have ranExactly : runLayer succ r newNode f = some ret := by
    have fuel : f.last+1-f.first = layer.length := by rw [inv.first,inv.last,next_count]
    have offset : f.first-1 = done.length := by rw [inv.first,Nat.add_sub_cancel]
    simp only [runLayer,fuel,offset,ran]
    change (finishLevel f.ends newNode t.queues.laterPending f.ownerDepth f.state.numbering t.numbering).bind
      (fun exit => some ⟨out,exit⟩) = some ret
    rw [exactFinish]
    rfl
  refine ⟨ret,written,seen,ranExactly,rfl,rfl,?_,endpoints,next,ready,allLabels,allOrder,?_,chosen.1,linkedRows⟩
  · have count := List.length_pos_iff.mpr nonempty
    change before.length+1 ≤ (before ++ written).length
    simp only [before,List.length_append]
    omega
  · intro keepsGoing
    have continues : action = .keepGoing := keepsGoing
    refine ⟨nonempty,next,allLabels,allOrder,rfl,rfl,endpoints.last,endpoints.written,?_,?_⟩
    · exact continuing_has_next E r old valid x y baseWrite depth newNode before written t
        ready.written next.entry.through ready.marked pendingNext continues
    · intro v mem
      change old.level v < (trim updated depth action).size
      rw [continues]
      exact Nat.lt_of_lt_of_le (inv.oldCapacity v mem) (write_size_mono f.ends newNode depth last)

theorem suffix_stops (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (succ : α → List α) (x y : α) (target baseWrite : Nat) (newNode : Bool) (V : List α)
    (begins : ArxivBFSInsertionGuard.start (guardState old) x y = .sweep target)
    (newFlag : newNode = true ↔ y ∉ old.order)
    (successors : ∀ p v, v ∈ succ p ↔ Dynamic.update true E x y p v = true)
    (inUniverse : ∀ v, Reachable (Dynamic.update true E x y) r v → v ∈ V) (fuel : Nat)
    (done layer scanned : List α) (f : Frame α)
    (inv : Invariant (Dynamic.update true E x y) r y old baseWrite done layer scanned f)
    (positive : 0 < f.ownerDepth) (past : target ≤ f.ownerDepth+1)
    (room : V.length-(done ++ layer).length+1 ≤ fuel) :
    ∃ ret written, runSuffix succ r newNode fuel f = some ret ∧ ret.exit.action ≠ .keepGoing ∧
      ret.exit.last = written.length ∧
      ret.exit.first ≤ ret.exit.last ∧
      EndsAtExit ret.exit (written.map (storedLevel ret.raw.cursor.body.state.tree)) ∧
      (∀ v, Reachable (Dynamic.update true E x y) r v ↔ v ∈ written) ∧
      OrdinaryBFSParentBody.Ready r (fromState old baseWrite) written ret.raw.cursor.body.state ∧
      Labels (Dynamic.update true E x y) r written ret.raw.cursor.body.state.tree ∧
      written.Pairwise (ParentOrder r ret.raw.cursor.body.state.tree written) ∧
      Correct r ret.raw.cursor.body.state.tree ret.raw.sizes ∧
      ((∀ p ∈ done, PrefixRow r f.state.tree (done ++ layer) p) →
        ∀ p ∈ written, storedLevel ret.raw.cursor.body.state.tree p < ret.exit.depth →
          PrefixRow r ret.raw.cursor.body.state.tree written p) := by
  induction fuel generalizing done layer scanned f with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨ret,written,seen,ran,depth,last,nonempty,endpoints,next,ready,labels,order,continues,stops,rows⟩ :=
      run_layer_exact E r old valid succ x y target baseWrite
      newNode done layer scanned f inv begins positive past newFlag successors
    by_cases again : ret.exit.action = .keepGoing
    · obtain ⟨nonempty,newInv⟩ := continues again
      have larger : 0 < written.length := List.length_pos_iff.mpr nonempty
      have grows : ((done ++ layer) ++ written).length = (done ++ layer).length+written.length := List.length_append
      have included : (done ++ layer) ++ written ⊆ V := by
        intro v wrote
        obtain ⟨_,_,metric⟩ := (next.entry.through v).mp wrote
        exact inUniverse v (Metric.walk_reachable _ r metric.1)
      have upper := next.ready.written.unique.length_le_of_subset included
      have nextDepth : (nextFrame ret).ownerDepth = f.ownerDepth+1 := depth
      obtain ⟨out,all,result,terminal,finalEnd,finalNonempty,finalEndpoints,coverage,numbered,finalLabels,finalOrder,counts,
        allRows⟩ :=
        ih (done ++ layer) written seen (nextFrame ret) newInv
        (by omega) (by omega) (by omega)
      exact ⟨out,all,by simp [runSuffix,ran,again,result],terminal,finalEnd,finalNonempty,finalEndpoints,
        coverage,numbered,finalLabels,finalOrder,counts,fun initial =>
          allRows (fun p mem => rows p ((List.mem_append.mp mem).elim
            (fun earlier => Or.inr (initial p earlier)) Or.inl))⟩
    · refine ⟨ret,(done ++ layer) ++ written,by simp [runSuffix,ran,again],again,last,nonempty,endpoints,stops again,
        ready,labels,order,next.counts,?_⟩
      intro initial p member below
      rcases List.mem_append.mp member with scanned | new
      · rcases List.mem_append.mp scanned with earlier | here
        · exact rows p (Or.inr (initial p earlier))
        · exact rows p (Or.inl here)
      · have level : ret.raw.cursor.body.state.tree.level p = some ret.exit.depth := next.levels p new
        simp only [storedLevel,level,Option.getD_some,Nat.lt_irrefl] at below

end DynamicLexBFS.OrdinaryBFSInsertionSuffix
