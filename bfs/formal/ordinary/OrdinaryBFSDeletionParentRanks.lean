module
public import OrdinaryBFSDeletionAdvance
public import OrdinaryBFSDeletionStoredLevels
public import OrdinaryBFSInsertionLayerOrder

@[expose] public section

set_option autoImplicit false

/-! BFS:28. The stored prefix satisfies the label specification used by
the ordinary BFS order characterization. Extending it preserves global
parent ranks if the newly emitted blocks follow indexed owner order. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionParentRanks
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSFirstLayerParents
open OrdinaryBFSDeletionAdvance OrdinaryBFSDeletionStoredLevels OrdinaryBFSDeletionDispatch
open OrdinaryBFSInsertionLabels OrdinaryBFSInsertionLayerOrder Completion
variable {α : Type} [DecidableEq α]

theorem prefix_labels (G : α → α → Bool) (r : α) (old : State α) (s : Body α) (done : List α)
    (root : done.head? = some r) (levels : StoredLevels G r old s done)
    (parents : PrefixParents G r s done) (order : done.Pairwise (DepthOrder G r))
    (coverage : ∀ v ∈ done, ∃ d, AtDistance G r v d) : Labels G r done s.tree := by
  refine ⟨root,?_,?_,?_⟩
  · intro v mem
    obtain ⟨d,metric⟩ := coverage v mem
    exact ⟨d,levels.seen v mem d metric,metric⟩
  · intro v mem away
    have parent := parents v mem
    rw [ite_eq_right away] at parent
    obtain ⟨p,actual,first⟩ := parent
    exact ⟨p,first,actual⟩
  · apply List.Pairwise.imp_of_mem _ order
    intro a b ha hb prior
    obtain ⟨d,da⟩ := coverage a ha
    obtain ⟨k,db⟩ := coverage b hb
    simpa only [storedLevel,levels.seen a ha _ da,levels.seen b hb _ db,Option.getD_some] using prior d k da db

theorem earliest_restrict (G : α → α → Bool) (done written : List α) (p v : α)
    (prior : p ∈ done) (first : Earliest G (done ++ written) p v) : Earliest G done p v := by
  refine ⟨prior,first.2.1,?_⟩
  intro q mem arc
  simpa only [List.idxOf_append,ite_eq_left prior,ite_eq_left mem]
    using first.2.2 q (List.mem_append_left _ mem) arc

end DynamicLexBFS.OrdinaryBFSDeletionParentRanks
