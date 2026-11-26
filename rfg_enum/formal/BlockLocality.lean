module
public import BlockGate

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem block_local_domination_lift {E : V → V → Prop} {B : V → Prop}
    {r d v : V} (block : SupportBlock E B) (rootMember : B r) (targetMember : B v)
    (dom : Dominates (inside E B) r d v) : Dominates E r d v := by
  apply dominates_iff_paths.mpr
  intro xs path
  have localWalk := walk_inside_of_vertices (path_to_walk path)
    (directed_block_path_confined block rootMember targetMember path)
  have localPath := walk_nodup_is_path localWalk (path_vertices_nodup path)
  exact dominates_iff_paths.mp dom xs localPath

theorem block_outside_domination_lift {E : V → V → Prop} {B : V → Prop}
    {r a d v : V} (block : SupportBlock E B) (entryMember : B a) (targetMember : B v)
    (gate : ∀ b xs, B b → Path E r xs b →
      ∃ ps qs, Path E a qs b ∧ xs = ps ++ qs ∧
        ∀ w, w ∈ qs ++ [b] → w ∈ xs ++ [b])
    (dom : Dominates (inside E B) a d v) : Dominates E r d v := by
  apply dominates_iff_paths.mpr
  intro xs path
  obtain ⟨_, qs, suffix, _, included⟩ := gate v xs targetMember path
  have localWalk := walk_inside_of_vertices (path_to_walk suffix)
    (directed_block_path_confined block entryMember targetMember suffix)
  have localPath := walk_nodup_is_path localWalk (path_vertices_nodup suffix)
  exact included d (dominates_iff_paths.mp dom qs localPath)

theorem everywhere_support_blocks_iff {E : V → V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) :
    (∀ r, T1T2Collapse E r) ↔
      ∀ B, SupportBlock E B → ∀ r, T1T2Collapse (inducedRelation E B) r := by
  constructor
  · intro everywhere B block
    exact everywhere_induced_strong vertices complete everywhere
      (support_block_directed_strong strong block)
  · intro allBlocks r
    apply (finite_collapse_iff_hu vertices complete (strong r)).mpr
    apply cycle_headers_hu
    intro a xs cycle
    obtain ⟨B, block, covered⟩ := support_block_containing_cycle vertices complete cycle
    have allVertices : ∀ v, v ∈ xs ++ [a] → B v := by
      intro v hit
      rcases (show v ∈ xs ∨ v = a by simpa using hit) with hit | same
      · exact covered v hit
      · subst v
        exact covered a (walk_start_mem_of_nonempty cycle.walk cycle.nonempty)
    have localCycle : SimpleCycle (inside E B) a xs :=
      ⟨walk_inside_of_vertices cycle.walk allVertices, cycle.nonempty, cycle.nodup⟩
    by_cases rootMember : B r
    · have localValid := (hu_induced_iff (⟨r, rootMember⟩ : {v // B v})).mp
        (collapse_hu (allBlocks B block ⟨r, rootMember⟩))
      obtain ⟨d, visited, dom⟩ := hu_has_cycle_headers localValid a xs localCycle
      exact ⟨d, visited, fun v hit => block_local_domination_lift block rootMember
        (covered v hit) (dom v hit)⟩
    · obtain ⟨entry, entryMember, gate⟩ := support_block_gate strong block rootMember
      have localValid := (hu_induced_iff (⟨entry, entryMember⟩ : {v // B v})).mp
        (collapse_hu (allBlocks B block ⟨entry, entryMember⟩))
      obtain ⟨d, visited, dom⟩ := hu_has_cycle_headers localValid a xs localCycle
      exact ⟨d, visited, fun v hit => block_outside_domination_lift block entryMember
        (covered v hit) gate (dom v hit)⟩

end ReducibleFlow.Formal

