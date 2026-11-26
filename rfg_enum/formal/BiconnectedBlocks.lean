module
public import BlockLocality

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Connected support on the actual set of vertices, still connected
after removing any one vertex. Empty survivor sets and singleton
survivor sets are treated literally. Hence bridges are two-vertex blocks. -/
def RobustSupport (E : V → V → Prop) (B : V → Prop) : Prop :=
  (∃ v, B v) ∧ Strong (inducedRelation (UndirectedSupport E) B) ∧
    ∀ x, B x → Strong (inducedRelation (UndirectedSupport E) (fun v => B v ∧ v ≠ x))

def MaximalBiconnectedBlock (E : V → V → Prop) (B : V → Prop) : Prop :=
  RobustSupport E B ∧ ∀ S, RobustSupport E S →
    (∀ v, B v → S v) → ∀ v, S v → B v

theorem robust_support_clique {E : V → V → Prop} {B : V → Prop}
    (robust : RobustSupport E B) : SupportClique E B := by
  intro a b left right x notA notB
  by_cases member : B x
  · have connected := robust.2.2 x member
    have path := connected ⟨a, left, Ne.symm notA⟩ ⟨b, right, Ne.symm notB⟩
    exact reach_map Subtype.val (fun p q edge => ⟨p.property.2, q.property.2, edge⟩) path
  · have path := robust.2.1 ⟨a, left⟩ ⟨b, right⟩
    exact reach_map Subtype.val (fun p q edge =>
      ⟨fun same => member (same ▸ p.property),
        fun same => member (same ▸ q.property), edge⟩) path

theorem support_block_robust {E : V → V → Prop} {B : V → Prop}
    (strong : Strong E) (block : SupportBlock E B) : RobustSupport E B := by
  refine ⟨block.1, ?_, ?_⟩
  · intro a b
    obtain ⟨xs, path⟩ := reach_has_path (directed_reach_support (strong a.val b.val))
    have confined := walk_inside_of_vertices (path_to_walk path)
      (support_block_path_confined block a.property b.property path)
    exact (reach_induced_iff a b).mpr (walk_to_reach confined)
  · intro x _ a b
    have outsidePath := block.2.1 a.val b.val a.property.1 b.property.1 x
      (Ne.symm a.property.2) (Ne.symm b.property.2)
    obtain ⟨xs, path⟩ := reach_has_path outsidePath
    have fullPath := path_mono (fun _ _ edge => edge.2.2) path
    have allInBlock := support_block_path_confined block a.property.1 b.property.1 fullPath
    have avoids := path_deleted_avoids path a.property.2
    have allSurvive : ∀ v, v ∈ xs ++ [b.val] → B v ∧ v ≠ x := by
      intro v hit
      exact ⟨allInBlock v hit, fun same => avoids (same ▸ hit)⟩
    have confined := walk_inside_of_vertices (path_to_walk fullPath) allSurvive
    exact (reach_induced_iff a b).mpr (walk_to_reach confined)

/-- The path-based block used in the proof is exactly a maximal
vertex-biconnected block, not an assumed decomposition certificate. -/
theorem support_block_iff_maximal_biconnected {E : V → V → Prop} {B : V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) :
    SupportBlock E B ↔ MaximalBiconnectedBlock E B := by
  constructor
  · intro block
    refine ⟨support_block_robust strong block, ?_⟩
    intro S robust contains v member
    exact block.2.2 v (fun b inB => robust_support_clique robust v b member (contains b inB))
  · intro maximal
    have clique := robust_support_clique maximal.1
    refine ⟨maximal.1.1, clique, ?_⟩
    intro w compatible
    have augmented : SupportClique E (fun v => v = w ∨ B v) := by
      intro a b left right
      rcases left with same | left <;> rcases right with sameB | right
      · subst a; subst b; exact support_inseparable_refl E w
      · subst a; exact compatible b right
      · subst b; exact support_inseparable_symm (compatible a left)
      · exact clique a b left right
    obtain ⟨C, blockC, covers⟩ := support_block_containing_clique vertices complete
      ⟨w, Or.inl rfl⟩ augmented
    exact maximal.2 C (support_block_robust strong blockC)
      (fun v member => covers v (Or.inr member)) w (covers w (Or.inl rfl))

/-- Block locality with the manuscript's maximal biconnected support
blocks, and with literal standalone T1/T2 reducibility on each subtype. -/
theorem everywhere_biconnected_blocks_iff {E : V → V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (strong : Strong E) :
    (∀ r, T1T2Collapse E r) ↔
      ∀ B, MaximalBiconnectedBlock E B → ∀ r, T1T2Collapse (inducedRelation E B) r := by
  rw [everywhere_support_blocks_iff vertices complete strong]
  constructor
  · intro checked B block
    exact checked B ((support_block_iff_maximal_biconnected vertices complete strong).mpr block)
  · intro checked B block
    exact checked B ((support_block_iff_maximal_biconnected vertices complete strong).mp block)

end ReducibleFlow.Formal

