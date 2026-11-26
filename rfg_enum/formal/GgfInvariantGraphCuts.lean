module
public import GgfGraphCuts
public import InvariantBipartiteEdges

@[expose] public section

/-! Literal permutation invariance of the whole GGF cut is equivalent
to invariance of each internal graph and of its one cross-edge matrix. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem ggf_cut_join_invariant_iff (permutation : LabelIso V V)
    (selected : InvariantPredicate permutation) {leftFamily rightFamily}
    (data : GgfCutData selected.val leftFamily rightFamily) :
    PermutationInvariant permutation (ggfCutJoinEdges data) ↔
      PermutationInvariant (invariantSubsetPermutation permutation selected) data.fst.val ∧
      PermutationInvariant (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
        data.snd.fst.val ∧
      (∀ a b, data.snd.snd a b ↔ data.snd.snd
        ((invariantSubsetPermutation permutation selected).forward a)
        ((invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)).forward b)) := by
  classical
  constructor
  · intro invariant
    refine ⟨?_, ?_, ?_⟩
    · rw [← ggf_cut_join_left data]
      exact fun a b => invariant a.val b.val
    · rw [← ggf_cut_join_right data]
      exact fun a b => invariant a.val b.val
    · intro a b
      have preserved := invariant a.val b.val
      unfold ggfCutJoinEdges at preserved
      rw [dite_eq_left a.property, dite_eq_right b.property,
        dite_eq_left ((selected.property a.val).mp a.property),
        dite_eq_right (fun inside => b.property ((selected.property b.val).mpr inside))] at preserved
      exact preserved
  · intro ⟨left, right, cross⟩ a b
    unfold ggfCutJoinEdges
    by_cases first : selected.val a
    · have nextFirst := (selected.property a).mp first
      rw [dite_eq_left first, dite_eq_left nextFirst]
      by_cases last : selected.val b
      · rw [dite_eq_left last, dite_eq_left ((selected.property b).mp last)]
        exact left ⟨a, first⟩ ⟨b, last⟩
      · rw [dite_eq_right last, dite_eq_right (fun inside => last ((selected.property b).mpr inside))]
        exact cross ⟨a, first⟩ ⟨b, last⟩
    · have nextFirst : ¬ selected.val (permutation.forward a) :=
        fun inside => first ((selected.property a).mpr inside)
      rw [dite_eq_right first, dite_eq_right nextFirst]
      by_cases last : selected.val b
      · rw [dite_eq_left last, dite_eq_left ((selected.property b).mp last)]
      · rw [dite_eq_right last, dite_eq_right (fun inside => last ((selected.property b).mpr inside))]
        exact right ⟨a, first⟩ ⟨b, last⟩

abbrev GgfInvariantCutData (permutation : LabelIso V V) (selected : InvariantPredicate permutation)
    (leftFamily : ({v // selected.val v} → {v // selected.val v} → Prop) → Prop)
    (rightFamily : ({v // ¬ selected.val v} → {v // ¬ selected.val v} → Prop) → Prop) :=
  {graph : {E // leftFamily E} // PermutationInvariant (invariantSubsetPermutation permutation selected) graph.val} ×
    ({graph : {E // rightFamily E} //
      PermutationInvariant (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) graph.val} ×
        InvariantBipartiteEdges (invariantSubsetPermutation permutation selected)
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))

def ggfInvariantCutForget {permutation : LabelIso V V} {selected : InvariantPredicate permutation}
    {leftFamily rightFamily} (data : GgfInvariantCutData permutation selected leftFamily rightFamily) :
    GgfCutData selected.val leftFamily rightFamily := (data.fst.val, data.snd.fst.val, data.snd.snd.val)

noncomputable def ggfInvariantCutJoin {permutation : LabelIso V V} {selected : InvariantPredicate permutation}
    {leftFamily rightFamily} (data : GgfInvariantCutData permutation selected leftFamily rightFamily) :
    {graph : GgfCutGraph selected.val leftFamily rightFamily // PermutationInvariant permutation graph.val} :=
  ⟨ggfCutJoin (ggfInvariantCutForget data),
    (ggf_cut_join_invariant_iff permutation selected _).mpr
      ⟨data.fst.property, data.snd.fst.property, data.snd.snd.property⟩⟩

def ggfInvariantCutSplit {permutation : LabelIso V V} {selected : InvariantPredicate permutation}
    {leftFamily rightFamily}
    (graph : {graph : GgfCutGraph selected.val leftFamily rightFamily // PermutationInvariant permutation graph.val}) :
    GgfInvariantCutData permutation selected leftFamily rightFamily := by
  let data := ggfCutSplit graph.val
  have relation : ggfCutJoinEdges data = graph.val.val := congrArg Subtype.val (ggf_cut_join_split graph.val)
  have invariant := (ggf_cut_join_invariant_iff permutation selected data).mp (relation.symm ▸ graph.property)
  exact (⟨data.fst, invariant.1⟩, ⟨data.snd.fst, invariant.2.1⟩, ⟨data.snd.snd, invariant.2.2⟩)

theorem ggf_invariant_cut_join_split {permutation : LabelIso V V} {selected : InvariantPredicate permutation}
    {leftFamily rightFamily}
    (graph : {graph : GgfCutGraph selected.val leftFamily rightFamily // PermutationInvariant permutation graph.val}) :
    ggfInvariantCutJoin (ggfInvariantCutSplit graph) = graph :=
  Subtype.ext (ggf_cut_join_split graph.val)

theorem ggf_invariant_cut_split_join {permutation : LabelIso V V} {selected : InvariantPredicate permutation}
    {leftFamily rightFamily} (data : GgfInvariantCutData permutation selected leftFamily rightFamily) :
    ggfInvariantCutSplit (ggfInvariantCutJoin data) = data := by
  have recovered := ggf_cut_split_join (ggfInvariantCutForget data)
  apply Prod.ext
  · exact Subtype.ext (congrArg Prod.fst recovered)
  · apply Prod.ext
    · exact Subtype.ext (congrArg (fun value => value.snd.fst) recovered)
    · exact Subtype.ext (congrArg (fun value => value.snd.snd) recovered)

end ReducibleFlow.Formal

