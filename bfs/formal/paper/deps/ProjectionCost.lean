module
public import ProjectionCorrect

@[expose] public section

namespace DynamicLexBFS.ProjectionCost
open History Completion CertificateIntervals SpanAnnotation GenericForest
variable {α : Type}

theorem charge_bound (r : α) (h : Tree α) (hf : RootForm.Form r h)
    (hv : PopValidity.Valid h) :
    ProjectionProgram.charge (ProjectionProgram.run r h) ≤ 6 * Size.nodes h + 2 := by
  have hs := RootProgram.correct r (annotate_correct h 0) hf hv
  have ha := annotate_visits h 0
  have he := mapProgram_counts SliceMarks.Mark.vertex
    (RootProgram.run r (annotate h 0).tree).forest
  have hb := hs.2.2.2.1
  have hm := hs.2.2.2.2.1
  have hn := hs.2.2.2.2.2
  dsimp only [ProjectionProgram.run, ProjectionProgram.charge]
  rw [ha, he.1, he.2, hn]
  omega

theorem stored_charge [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α)
    (ho : RootedOrder E r V order)
    (he : Equiv h (run E 1 order (Size.initial r V))) :
    ProjectionProgram.charge (ProjectionProgram.run r h) ≤ 6 * Size.nodes h + 2 :=
  charge_bound r h (RootForm.stored E r V order h ho he)
    (PopValidity.stored_valid E r V order h he)

/-- Correctness and cost concern the same computed projection. -/
theorem recorded_correct_cost [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order)
    (he : Equiv h (run E 1 order (Size.initial r V))) :
    entries (ProjectionProgram.project r h) = order ∧
    ForestRange.Range 0 order.length (ProjectionProgram.project r h) ∧
    ProjectionProgram.charge (ProjectionProgram.run r h) ≤ 6 * Size.nodes h + 2 :=
  ⟨ProjectionCorrect.stored_order E r V order h hr hn ho he,
    ProjectionCorrect.stored_range E r V order h hr hn ho he,
    stored_charge E r V order h ho he⟩

theorem stored_graph_charge [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hc : Closed E V) (ho : RootedOrder E r V order)
    (he : Equiv h (run E 1 order (Size.initial r V))) :
    ProjectionProgram.charge (ProjectionProgram.run r h) ≤
      12 * (V.length + Size.arcs E V) + 20 := by
  have hsub : ∀ v ∈ order, v ∈ V := by
    intro v hv
    exact reachable_in E r V hc hr v ((ho.2.2.1 v).mpr hv)
  have hncount := Size.certificate_size_bound E r V order hr hn ho.2.1 hsub
  rw [← SliceMarkBound.nodes_equiv h _ he] at hncount
  have hb := stored_charge E r V order h ho he
  omega

def Represents (E : α → α → Bool) (r : α) (order : List α) (f : Forest α) : Prop :=
  (ForestFamily.family f).map ForestFamily.Node.mark = order ∧
  ForestRange.Range 0 order.length f ∧
  (∃ children, f = .node r 0 order.length children .empty) ∧
  (∀ q ∈ ForestFamily.family f, ∀ pre post, order = pre ++ q.mark :: post →
    ∀ w, w ∈ ForestFamily.contents id q ↔ SelectionSlices.Slice E r pre q.mark w) ∧
  (∀ q ∈ ForestFamily.family f,
    (ForestFamily.roots q.children).Pairwise (fun p q => p.lower < q.lower)) ∧
  (∀ p ∈ ForestFamily.family f, ∀ q ∈ ForestFamily.family f,
    q ∈ ForestFamily.roots p.children ↔ ForestStructure.Proper id q p ∧
      ¬ ∃ z ∈ ForestFamily.family f,
        ForestStructure.Proper id z p ∧ ForestStructure.Proper id q z)

theorem recorded_projection [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hc : Closed E V) (ho : RootedOrder E r V order)
    (he : Equiv h (run E 1 order (Size.initial r V))) :
    Represents E r order (ProjectionProgram.project r h) ∧
      ProjectionProgram.charge (ProjectionProgram.run r h) ≤
        12 * (V.length + Size.arcs E V) + 20 := by
  refine ⟨?_, stored_graph_charge E r V order h hr hn hc ho he⟩
  refine ⟨ProjectionCorrect.family_order E r V order h hr hn ho he,
    ProjectionCorrect.stored_range E r V order h hr hn ho he,
    ProjectionCorrect.stored_root E r V order h hr hn ho he, ?_, ?_, ?_⟩
  · intro q hq pre post hp
    exact ProjectionCorrect.node_slice E r V order h hr hn hc ho he q hq pre post hp
  · intro q hq
    exact ProjectionCorrect.stored_children_ordered E r V order h hr hn ho he q hq
  · intro p hp q hq
    exact ProjectionCorrect.stored_nearest_inclusion E r V order h hr hn ho he p q hp hq

theorem charge_linear (r : α) (h : Tree α) (hf : RootForm.Form r h)
    (hv : PopValidity.Valid h) :
    ProjectionProgram.charge (ProjectionProgram.run r h) ≤ 8 * Size.nodes h := by
  have hn : 0 < Size.nodes h := by
    cases h <;> simp only [Size.nodes] <;> omega
  have hb := charge_bound r h hf hv
  omega

end DynamicLexBFS.ProjectionCost
