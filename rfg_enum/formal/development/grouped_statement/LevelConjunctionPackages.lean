module
public import LevelConjunctionModels

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u

theorem level_conjunction_package : LevelConjunctionSpecification.{u} := by
  refine ⟨marked_level_joint_conjunction, marked_level_tree_conjunction_iff,
    marked_level_child_original_descent, marked_level_return_child_rank_lt,
    marked_level_return_fresh_fiber, marked_level_return_sole_exit,
    marked_level_return_survivors_strong, ?_, ?_⟩
  · intro state block
    exact return_base_reducible state.vertices.elements state.vertices.complete block.commonEntry
      state.strong block.strong block.outsideHeader state.headerValid
  · intro state block a q
    exact return_deleted_header_old_scc block.entry a q

#print axioms level_conjunction_package
end ReducibleFlow.Statement
