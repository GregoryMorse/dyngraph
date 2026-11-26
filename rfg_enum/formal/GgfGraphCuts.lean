module
public import RootedGraphBurnsideModel
public import InvariantSubsetPermutations

@[expose] public section

/-! Literal graph cuts for the unrestricted GGF special product. There
is one freely chosen selected-to-complement matrix and no reverse arcs. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def GgfCutFamily (selected : V → Prop)
    (leftFamily : ({v // selected v} → {v // selected v} → Prop) → Prop)
    (rightFamily : ({v // ¬ selected v} → {v // ¬ selected v} → Prop) → Prop)
    (E : V → V → Prop) : Prop :=
  leftFamily (inducedRelation E selected) ∧
    rightFamily (inducedRelation E (fun v => ¬ selected v)) ∧
      ∀ a b, ¬ selected a → selected b → ¬ E a b

abbrev GgfCutGraph (selected : V → Prop) leftFamily rightFamily :=
  {E : V → V → Prop // GgfCutFamily selected leftFamily rightFamily E}

abbrev GgfCutData (selected : V → Prop)
    (leftFamily : ({v // selected v} → {v // selected v} → Prop) → Prop)
    (rightFamily : ({v // ¬ selected v} → {v // ¬ selected v} → Prop) → Prop) :=
  {E // leftFamily E} × ({E // rightFamily E} × ({v // selected v} → {v // ¬ selected v} → Prop))

noncomputable def ggfCutJoinEdges {selected : V → Prop} {leftFamily rightFamily}
    (data : GgfCutData selected leftFamily rightFamily) (a b : V) : Prop := by
  classical
  exact if first : selected a then
    if last : selected b then data.fst.val ⟨a, first⟩ ⟨b, last⟩
    else data.snd.snd ⟨a, first⟩ ⟨b, last⟩
  else if last : selected b then False else data.snd.fst.val ⟨a, first⟩ ⟨b, last⟩

theorem ggf_cut_join_left {selected : V → Prop} {leftFamily rightFamily}
    (data : GgfCutData selected leftFamily rightFamily) :
    inducedRelation (ggfCutJoinEdges data) selected = data.fst.val := by
  classical
  funext a b
  change (if first : selected a.val then
    if last : selected b.val then data.fst.val ⟨a.val, first⟩ ⟨b.val, last⟩
    else data.snd.snd ⟨a.val, first⟩ ⟨b.val, last⟩
    else if last : selected b.val then False else data.snd.fst.val ⟨a.val, first⟩ ⟨b.val, last⟩) = _
  rw [dite_eq_left a.property, dite_eq_left b.property]

theorem ggf_cut_join_right {selected : V → Prop} {leftFamily rightFamily}
    (data : GgfCutData selected leftFamily rightFamily) :
    inducedRelation (ggfCutJoinEdges data) (fun v => ¬ selected v) = data.snd.fst.val := by
  classical
  funext a b
  unfold inducedRelation ggfCutJoinEdges
  rw [dite_eq_right a.property, dite_eq_right b.property]

noncomputable def ggfCutJoin {selected : V → Prop} {leftFamily rightFamily}
    (data : GgfCutData selected leftFamily rightFamily) : GgfCutGraph selected leftFamily rightFamily :=
  ⟨ggfCutJoinEdges data,
    (ggf_cut_join_left data).symm ▸ data.fst.property,
    (ggf_cut_join_right data).symm ▸ data.snd.fst.property, by
      classical
      intro a b outside inside
      unfold ggfCutJoinEdges
      rw [dite_eq_right outside, dite_eq_left inside]
      exact False.elim⟩

def ggfCutSplit {selected : V → Prop} {leftFamily rightFamily}
    (graph : GgfCutGraph selected leftFamily rightFamily) : GgfCutData selected leftFamily rightFamily :=
  (⟨inducedRelation graph.val selected, graph.property.1⟩,
    ⟨inducedRelation graph.val (fun v => ¬ selected v), graph.property.2.1⟩,
    fun a b => graph.val a.val b.val)

theorem ggf_cut_join_split {selected : V → Prop} {leftFamily rightFamily}
    (graph : GgfCutGraph selected leftFamily rightFamily) : ggfCutJoin (ggfCutSplit graph) = graph := by
  classical
  apply Subtype.ext
  funext a b
  change (if first : selected a then if last : selected b then graph.val a b else graph.val a b
    else if last : selected b then False else graph.val a b) = _
  by_cases first : selected a
  · rw [dite_eq_left first]
    split <;> rfl
  · rw [dite_eq_right first]
    by_cases last : selected b
    · rw [dite_eq_left last]
      exact propext ⟨False.elim, fun edge => graph.property.2.2 a b first last edge⟩
    · rw [dite_eq_right last]

theorem ggf_cut_split_join {selected : V → Prop} {leftFamily rightFamily}
    (data : GgfCutData selected leftFamily rightFamily) : ggfCutSplit (ggfCutJoin data) = data := by
  classical
  apply Prod.ext
  · exact Subtype.ext (ggf_cut_join_left data)
  · apply Prod.ext
    · exact Subtype.ext (ggf_cut_join_right data)
    · funext a b
      change ggfCutJoinEdges data a.val b.val = data.snd.snd a b
      unfold ggfCutJoinEdges
      rw [dite_eq_left a.property, dite_eq_right b.property]

end ReducibleFlow.Formal

