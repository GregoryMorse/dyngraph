module
public import OrdinaryBFSDeletionLoopEntry
public import OrdinaryBFSInsertionFinishLabels

@[expose] public section

set_option autoImplicit false

/-! BFS:28–29. The actual repaired prefix satisfies the three-point
characterization of ordinary BFS orders. The cursor-based last append
seals the level array with its exact value at every index. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionStoppedView
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSDeletionScan
open OrdinaryBFSDeletionControl OrdinaryBFSDeletionLoop OrdinaryBFSDeletionParentRanks
open OrdinaryBFSDeletionBoundary OrdinaryBFSNumberingSweep OrdinaryBFSInsertionLabels
open OrdinaryBFSInsertionFinishLabels ArxivBFSBridge
variable {α : Type} [DecidableEq α]

theorem stopped_view (G : α → α → Bool) (r y : α) (old : State α) (tree : VirtualTree.State α)
    (scan : Scan α) (base : Numbering α) (final : Final α) (done : List α) (depth : Nat)
    (stopped : StoppedInvariant G r y old tree scan base final done depth) :
    Labels G r done final.body.tree ∧ BFSOrder G r done ∧
    (∀ k, (sealEnds final)[k]? = LevelEnds.endpoint (done.map (storedLevel final.body.tree)) k) := by
  have labels := prefix_labels G r old final.body done stopped.root stopped.levels stopped.parents
    stopped.ordered (fun v mem => by
      obtain ⟨d,_,metric⟩ := (stopped.through v).1 mem
      exact ⟨d,metric⟩)
  have order : BFSOrder G r done :=
    ⟨stopped.root,stopped.numbered.unique,fun v => (stopped.reached v).symm,
      three_point_of_parent_order G r done final.body.tree labels stopped.numbered.unique stopped.parentOrder⟩
  refine ⟨labels,order,seal_ends final done depth stopped.numbered.next stopped.endSize stopped.boundaries stopped.ownerDepth ?_⟩
  intro k entry
  obtain ⟨v,mem,label⟩ := List.mem_map.mp entry
  obtain ⟨d,le,metric⟩ := (stopped.through v).1 mem
  simpa only [←label,storedLevel,stopped.levels.seen v mem d metric,Option.getD_some] using le

end DynamicLexBFS.OrdinaryBFSDeletionStoppedView
