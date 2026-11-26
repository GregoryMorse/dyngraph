module
public import EquivariantRootRegionBijection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem inverse_permutation_relation_invariant (permutation : LabelIso V V) {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) : PermutationInvariant permutation.symm E := by
  intro a b
  have preserved := invariant (permutation.backward a) (permutation.backward b)
  rw [permutation.right_inverse, permutation.right_inverse] at preserved
  exact preserved.symm

theorem invariant_graph_reach_permutation_iff (permutation : LabelIso V V) {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) (a b : V) :
    Reach E a b ↔ Reach E (permutation.forward a) (permutation.forward b) := by
  constructor
  · exact reach_map permutation.forward (fun a b edge => (invariant a b).mp edge)
  · intro path
    have original := reach_map permutation.backward
      (fun a b edge => (inverse_permutation_relation_invariant permutation invariant a b).mp edge) path
    rw [permutation.left_inverse, permutation.left_inverse] at original
    exact original

theorem invariant_graph_scc_permutation_iff (permutation : LabelIso V V) {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) (a b : V) :
    SameSCC E a b ↔ SameSCC E (permutation.forward a) (permutation.forward b) :=
  ⟨fun same => ⟨(invariant_graph_reach_permutation_iff permutation invariant a b).mp same.1,
    (invariant_graph_reach_permutation_iff permutation invariant b a).mp same.2⟩,
    fun same => ⟨(invariant_graph_reach_permutation_iff permutation invariant a b).mpr same.1,
      (invariant_graph_reach_permutation_iff permutation invariant b a).mpr same.2⟩⟩

theorem invariant_graph_sink_scc_permutation_forward (permutation : LabelIso V V) {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) (vertex : V) (sink : SinkSCC E vertex) :
    SinkSCC E (permutation.forward vertex) := by
  intro a b member outside edge
  have oldMember : SameSCC E vertex (permutation.backward a) := by
    apply (invariant_graph_scc_permutation_iff permutation invariant vertex (permutation.backward a)).mpr
    rw [permutation.right_inverse]
    exact member
  have oldOutside : ¬ SameSCC E vertex (permutation.backward b) := by
    intro same
    have mapped := (invariant_graph_scc_permutation_iff permutation invariant vertex (permutation.backward b)).mp same
    rw [permutation.right_inverse] at mapped
    exact outside mapped
  exact sink _ _ oldMember oldOutside ((inverse_permutation_relation_invariant permutation invariant a b).mp edge)

theorem invariant_graph_sink_scc_permutation_iff (permutation : LabelIso V V) {E : V → V → Prop}
    (invariant : PermutationInvariant permutation E) (vertex : V) :
    SinkSCC E vertex ↔ SinkSCC E (permutation.forward vertex) := by
  constructor
  · exact invariant_graph_sink_scc_permutation_forward permutation invariant vertex
  · intro sink
    have original := invariant_graph_sink_scc_permutation_forward permutation.symm
      (inverse_permutation_relation_invariant permutation invariant) (permutation.forward vertex) sink
    change SinkSCC E (permutation.backward (permutation.forward vertex)) at original
    rw [permutation.left_inverse] at original
    exact original

end ReducibleFlow.Formal

