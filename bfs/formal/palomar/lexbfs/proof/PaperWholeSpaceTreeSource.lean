module
public import PaperWholeSpaceCleanupAgreement
public import PaperActiveSuffixEntry
public import CleanupFilterSafety

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 3500000

/-! D4.2 / LEX:lem:aux, LEX:lem:levels and LEX:thm:correct.
Instantiate the tree pass on the emitted active suffix and installed
position map. The old tree and the new rooted order derive the leaf
invariant for exactly the deletion list emitted by position maintenance. -/
namespace DynamicLexBFS.PaperWholeSpaceTreeTail
open Completion ActualDistances IndexedCost
open PaperActiveSuffixEntry (Context Established)

def context (ins : Bool) (r pivot y : Nat) (kept before after : List Nat)
    (old : CircularCore.State Nat) (graph : PaperGraphIndex.State Nat) : Context :=
  let pos := old.base.core.globalOrder.position
  ⟨graph,(PaperHeadStored.run ins r pos old.tree pivot y graph.incoming).value,
    (PositionStore.replace pos kept.length before after).1,kept.length,after⟩

theorem establish (ins : Bool) (E : Nat → Nat → Bool) (r pivot y : Nat)
    (V pre before after dead : List Nat) (old : CircularCore.State Nat) (graph : PaperGraphIndex.State Nat)
    (current : LeafMachine.State Nat) (history : History.Tree Nat)
    (oldModel : CircularCore.Model E r V (pre++pivot::before) old)
    (edited : PaperGraphIndex.Model (Dynamic.update ins E pivot y) graph)
    (hr : r∈V) (hn : V.Nodup) (target : y∉pre++[pivot]) (edge : E pivot y = !ins)
    (closed : Closed (Dynamic.update ins E pivot y) V)
    (rooted : RootedOrder (Dynamic.update ins E pivot y) r V ((pre++[pivot])++after))
    (model : LeafMachine.Model current ((pre++[pivot])++after) history)
    (ordered : dead=before.reverse.filter (fun v => decide (v∉after))) :
    let kept := pre++[pivot]
    let selected := kept++after
    let E' := Dynamic.update ins E pivot y
    let ctx := context ins r pivot y kept before after old graph
    let rank := fun v => (pre++pivot::before).idxOf v
    let tree := (PaperFirstHitFinish.run r ctx.position ctx.cutoff graph.outgoing after ctx.tree).value.fields.tree
    ∃ d start reference,
      Established E' r V kept ctx d start ∧
      ShortestOn E' r selected d ∧
      CircularTree.Related r tree reference ∧
      VirtualCleanupInvariant.Invariant r rank selected dead reference ∧
      IndexedReach.Seen current.visited selected ∧ r∈selected ∧
      dead.Pairwise (fun a b => rank b<rank a) ∧
      (∀ v∈selected,VirtualTree.parent r reference v=ParentState.first E' r selected v ∧
        reference.level v=some (d v)) := by
  let kept := pre++[pivot]
  let selected := kept++after
  let E' := Dynamic.update ins E pivot y
  let ctx := context ins r pivot y kept before after old graph
  let rank := fun v => (pre++pivot::before).idxOf v
  let succ := PaperFirstHitPass.neighbors graph.outgoing
  let pred := PaperFirstHitPass.neighbors graph.incoming
  let oldPos := old.base.core.globalOrder.position
  have inputs := PaperGraphRead.row_inputs graph E' edited
  have oldRoot : RootedOrder E r V (kept++before) := by
    simpa only [kept,List.append_assoc,List.singleton_append] using oldModel.core.core.core.rooted
  have positions : PrefixVisited.Positions oldPos (kept++before) := by
    simpa only [oldPos,CircularCore.project,kept,List.append_assoc,List.singleton_append] using
      oldModel.core.core.core.globalOrder.2.1
  have finalPos : PrefixVisited.Positions ctx.position selected :=
    (PositionStore.replace_correct_cost oldPos kept.length kept before after rfl positions oldRoot.2.1 rooted.2.1).1
  have flags : PrefixVisited.prefixFlag ctx.position kept.length = PrefixVisited.prefixFlag oldPos kept.length :=
    PositionStore.replace_prefix_flag oldPos kept.length kept before after rfl positions oldRoot.2.1 rooted.2.1
  have cut : (oldPos pivot).getD 0=kept.length := by
    have pos := GlobalOrder.pivot_position old.base.core.globalOrder pre before pivot oldModel.core.core.core.globalOrder
    simp only [oldPos,pos,Option.getD_some,kept,List.length_append,List.length_singleton]
  obtain ⟨d,_,shortest,_,_⟩ := rooted_distances E' r V selected hr hn rooted
  obtain ⟨start,ready⟩ := PaperActiveSuffixEntry.head_ready ins E r pivot y V pre before after old graph.incoming
    ctx.position d oldModel hr hn target edge (inputs.2.2 y) rooted shortest flags
  have root : r∈kept := HeadFields.root_in_cut E r pivot V pre before oldModel.core.core.core.rooted
  have allVertices : selected⊆V := by
    intro v hv
    exact reachable_in E' r V closed hr v ((rooted.2.2.1 v).mpr hv)
  have length : selected.length≤V.length := rooted.2.1.length_le_of_subset allVertices
  have inside : after⊆remaining V kept := by
    intro v appear
    exact (mem_remaining V kept v).mpr
      ⟨allVertices (List.mem_append_right _ appear),fun h => (List.nodup_append.mp rooted.2.1).2.2 v h v appear rfl⟩
  have orderSize : (kept++after).length≤V.length := length
  have massBound := AuxMass.mass_subset (fun v => (succ v).length) after (remaining V kept)
    (List.nodup_append.mp rooted.2.1).2.1 inside
  have afterLen := (List.nodup_append.mp rooted.2.1).2.1.length_le_of_subset inside
  have established : Established E' r V kept ctx d start := by
    refine ⟨edited,ready,rfl,?_,?_,inside,?_,?_⟩
    · change kept.length≤V.length
      simp only [List.length_append] at orderSize
      omega
    · change PrefixVisited.prefixFlag ctx.position kept.length r=true
      simpa only [PaperPrefixView.view,Bool.false_eq_true,ite_false] using (ready.seen r).mpr root
    · intro v hv
      exact Nat.le_trans (PaperActiveSuffixEntry.shortest_bound E' r V selected d hr hn rooted shortest v
        (List.mem_append_right _ hv)) length
    · have same : PaperFirstHitSuffixSource.degree graph.outgoing=(fun v => (succ v).length) := rfl
      change PaperFirstHitSuffixSource.volume graph.outgoing after≤(remaining V kept).length+
        mass (fun v => (PaperFirstHitPass.neighbors graph.outgoing v).length) (remaining V kept)
      simpa only [PaperFirstHitSuffixSource.volume,same,succ,Nat.add_comm] using Nat.add_le_add massBound afterLen
  obtain ⟨beforeTree,beforeValid,beforeRelated⟩ := oldModel.tree
  let aux := CircularCore.project r old
  have oldFields : VirtualTree.fields r beforeTree=aux.values :=
    (CircularTree.fields_eq r old.tree beforeTree beforeRelated).symm
  let reference := (VirtualBeforeCleanup.run ins r oldPos beforeTree pivot y succ pred ctx.position after).1
  have virtual := VirtualBeforeCleanup.correct_cost ins E r pivot y V pre before after aux beforeTree succ pred
    ctx.position d oldModel.core beforeValid oldFields hr hn target edge rooted shortest finalPos inputs.1 (inputs.2.2 y)
  have circular := CircularBeforeCleanup.refines ins E r pivot y V pre before after aux old.tree beforeTree succ pred
    ctx.position d oldModel.core beforeValid oldFields hr hn target edge rooted shortest finalPos inputs.1 (inputs.2.2 y) beforeRelated
  let tree := (PaperFirstHitFinish.run r ctx.position ctx.cutoff graph.outgoing after ctx.tree).value.fields.tree
  have related : CircularTree.Related r tree reference.fields.tree := by
    have same := PaperFirstHitFinish.same_tree r ctx.position kept.length graph.outgoing after ctx.tree
    have resumed := (PaperFirstHit.run_refines r ctx.position kept.length succ after
      ⟨⟨ctx.tree,fun _ => false⟩,PrefixVisited.prefixFlag ctx.position kept.length⟩).1
    change CircularTree.Related r (PaperFirstHitFinish.run r ctx.position kept.length graph.outgoing after ctx.tree).value.fields.tree _
    rw [same,resumed]
    have head : ctx.tree=(CircularHeadProgram.run ins r oldPos old.tree pivot y pred).1 :=
      PaperHeadStored.same_tree ins r oldPos old.tree pivot y graph.incoming
    rw [head]
    have saved := circular.1.fields.tree
    change CircularTree.Related r (CircularBeforeCleanup.run ins r oldPos old.tree pivot y succ pred ctx.position after).1.fields.tree
      reference.fields.tree at saved
    simpa only [CircularBeforeCleanup.run,cut,CircularBeforeCleanup.complete,CircularBeforeCleanup.initial] using saved
  have selectedFields := FirstHitFrame.selected_fields E' r V selected d ctx.position ((oldPos pivot).getD 0)
    (VirtualFirstHit.project r reference.fields) hr hn rooted shortest virtual.1.view virtual.1.ready
    (VirtualTree.root_normalized r reference.fields.tree virtual.1.tree)
  have values : VirtualTree.fields r reference.fields.tree=
      (VirtualBeforeCleanup.reference ins aux pivot y succ pred ctx.position after).1.fields.fields :=
    congrArg (fun q : FirstHitResume.State Nat => q.fields.fields) virtual.2.1
  have invariant := VirtualCleanupInput.invariant ins E r pivot y V pre before after aux reference.fields.tree
    succ pred ctx.position ((oldPos pivot).getD 0) d oldModel.core virtual.1.tree rooted inputs.1 (inputs.2.2 y)
    values selectedFields
  have seen : IndexedReach.Seen current.visited selected :=
    IndexedCompletion.model_seen (StoredMachine.project (LeafMachine.project current)) selected history model.1
  have sequence : dead=before.reverse.filter (fun v => !current.visited v) := by
    rw [ordered]
    apply List.filter_congr
    intro v appearing
    have was : v∈before := List.mem_reverse.mp appearing
    have away : v∉kept := fun yes => (List.nodup_append.mp oldRoot.2.1).2.2 v yes v was rfl
    by_cases now : v∈after
    · have on : current.visited v=true := (seen v).mpr (List.mem_append_right _ now)
      simp [now,on]
    · have off : current.visited v=false := by
        cases flag : current.visited v with
        | false => rfl
        | true => exact False.elim ((List.mem_append.mp ((seen v).mp flag)).elim away now)
      simp [now,off]
  have reverseSorted : before.reverse.Pairwise (fun a b => rank b<rank a) := by
    simpa only [rank,kept,List.append_assoc,List.singleton_append] using
      VirtualOldRanks.reverse_suffix kept before oldRoot.2.1
  refine ⟨d,start,reference.fields.tree,established,shortest,related,?_,seen,List.mem_append_left _ root,?_,selectedFields⟩
  · rw [sequence]
    exact CleanupFilterSafety.filter_invariant r rank selected before.reverse current.visited reference.fields.tree invariant seen
  · rw [sequence]
    exact reverseSorted.filter _

end DynamicLexBFS.PaperWholeSpaceTreeTail
