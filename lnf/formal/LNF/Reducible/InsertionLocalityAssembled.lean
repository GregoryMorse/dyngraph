module

import LNF.Reducible.InsertionNonTreeFrame
import LNF.Reducible.InsertionTreeFrame
public import LNF.Reducible.InsertionReportedDriver

public section

/-! **prop:local, insertion, fully assembled.** Joining the non-tree-edge
frame (`executeSourceInsertionMaintainedNonTree_frame`) with the tree-edge
frame (`executeSourceInsertionAdoptingTree_frame`) across the top-level
dispatch (`executeSourceInsertionReported`): every accepted insertion,
tree or non-tree, touches at most an explicit finite set, outside of which
both the header and the type are exactly as before. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF ReducibleFlow.Formal

universe u
variable {V : Type u} [DecidableEq V]

theorem executeSourceInsertionReported_frame (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (source target : V)
    (moved : Option (List V)) (contract : InsertionReportContract old current source target moved)
    {final : MaintainedState V}
    (executed : executeSourceInsertionReported old current oldRegistered oldUnique state forest source target moved
        contract = some final) :
    ∃ touched : V → Prop, ∀ v, ¬ touched v →
      final.headers v = state.headers v ∧ final.types v = state.types v := by
  have registered : ∀ v, v ∈ current.vertices := by intro v; rw [contract.1]; exact oldRegistered v
  unfold executeSourceInsertionReported at executed
  dsimp only at executed
  split at executed
  · rename_i report
    have notTree : ¬ old.jungle.realTreeEdge source target := by
      intro tree
      apply (contract.2.2.1 report).1
      rw [(contract.2.2.1 report).2]
      exact tree
    exact executeSourceInsertionMaintainedNonTree_frame old oldRegistered oldUnique state forest source target notTree
      executed
  · rename_i notNone
    let nodes := moved.getD []
    have reportedSome : moved = some nodes := by
      cases moved with
      | none => exact False.elim (notNone rfl)
      | some _ => rfl
    have info := contract.2.2.2 nodes reportedSome
    have region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ nodes) := Or.inr ⟨target, info.2.1⟩
    exact executeSourceInsertionAdoptingTree_frame old current oldRegistered oldUnique registered state forest nodes
      region info.2.2 source target executed

end LNF.Reducible
