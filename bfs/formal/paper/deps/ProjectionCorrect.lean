module
public import ProjectionProgram
public import ForestMeaning
public import ForestMapping
public import ForestIntervals

@[expose] public section

namespace DynamicLexBFS.ProjectionCorrect
open History Completion CertificateIntervals SliceMarks SpanAnnotation GenericForest ForestFamily
variable {α : Type}

theorem stored_order [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order)
    (he : Equiv h (run E 1 order (Size.initial r V))) :
    entries (ProjectionProgram.project r h) = order := by
  have hs := RootProgram.stored_correct E r V order h ho he
  rw [ProjectionProgram.entries_exact, hs.1]
  exact SliceMarkRoot.stored_order E r V order h hr hn ho he

theorem labels_order [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order)
    (he : Equiv h (run E 1 order (Size.initial r V))) :
    labels id (ProjectionProgram.project r h) = order := by
  simpa [labels] using stored_order E r V order h hr hn ho he

theorem stored_range [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order)
    (he : Equiv h (run E 1 order (Size.initial r V))) :
    ForestRange.Range 0 order.length (ProjectionProgram.project r h) := by
  have hs := RootProgram.stored_correct E r V order h ho he
  have hi := ForestRange.mapped Mark.vertex
    (RootProgram.run r (annotate h 0).tree).forest 0 _ hs.2.2.1
  rw [← ProjectionProgram.forest_exact] at hi
  have hw := ForestRange.width (ProjectionProgram.project r h) 0 _ hi
  simp only [Nat.zero_add, ← entries_length,
    stored_order E r V order h hr hn ho he] at hw
  rw [hw] at hi
  exact hi

theorem stored_nodes [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order)
    (he : Equiv h (run E 1 order (Size.initial r V))) :
    nodes (ProjectionProgram.project r h) = order.length := by
  rw [← entries_length, stored_order E r V order h hr hn ho he]

theorem stored_interval [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order)
    (he : Equiv h (run E 1 order (Size.initial r V)))
    (q : Node α) (hq : q ∈ family (ProjectionProgram.project r h)) :
    (order.drop q.lower).take (q.upper - q.lower) = contents id q := by
  have hi := ForestIntervals.interval id (ProjectionProgram.project r h) order.length
    (stored_range E r V order h hr hn ho he) q hq
  rw [labels_order E r V order h hr hn ho he] at hi
  exact hi

theorem node_slice [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hc : Closed E V) (ho : RootedOrder E r V order)
    (he : Equiv h (run E 1 order (Size.initial r V)))
    (q : Node α) (hq : q ∈ family (ProjectionProgram.project r h))
    (pre post : List α) (hp : order = pre ++ q.mark :: post) :
    ∀ w, w ∈ contents id q ↔ SelectionSlices.Slice E r pre q.mark w := by
  have hs := RootProgram.stored_correct E r V order h ho he
  rw [ProjectionProgram.forest_exact] at hq
  obtain ⟨p, hmem, hqp⟩ := ForestMapping.member_lift Mark.vertex _ q hq
  subst q
  have hm := ForestMeaning.mark_member _ p hmem
  rw [hs.1] at hm
  have ho' : RootedOrder E r V (pre ++ p.mark.vertex :: post) := hp ▸ ho
  have he' : Equiv h (run E 1 (pre ++ p.mark.vertex :: post) (Size.initial r V)) := hp ▸ he
  have hcq := SliceMarkRoot.member_correct E r p.mark.vertex V pre post h
    hr hn hc ho' he' p.mark hm rfl
  intro w
  have hmng := ForestMeaning.member_sound _ hs.2.1 p hmem
  rw [ForestMapping.contents_map]
  change w ∈ contents Mark.vertex p ↔ SelectionSlices.Slice E r pre p.mark.vertex w
  rw [hmng]
  exact hcq.2.2 w

theorem stored_inclusion [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order)
    (he : Equiv h (run E 1 order (Size.initial r V)))
    (p q : Node α) (hp : p ∈ family (ProjectionProgram.project r h))
    (hq : q ∈ family (ProjectionProgram.project r h)) :
    (∀ w ∈ contents id q, w ∈ contents id p) ↔ p = q ∨ q ∈ family p.children := by
  apply ForestStructure.inclusion id (ProjectionProgram.project r h) _ p q hp hq
  rw [labels_order E r V order h hr hn ho he]
  exact ho.2.1

theorem stored_direct_child [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order)
    (he : Equiv h (run E 1 order (Size.initial r V)))
    (p q : Node α) (hp : p ∈ family (ProjectionProgram.project r h))
    (hq : q ∈ family (ProjectionProgram.project r h)) :
    q ∈ roots p.children ↔ q ∈ family p.children ∧
      ¬ ∃ z ∈ family (ProjectionProgram.project r h),
        z ∈ family p.children ∧ q ∈ family z.children := by
  apply ForestStructure.direct_child id (ProjectionProgram.project r h) _ p q hp hq
  rw [labels_order E r V order h hr hn ho he]
  exact ho.2.1

theorem stored_children_ordered [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order)
    (he : Equiv h (run E 1 order (Size.initial r V)))
    (q : Node α) (hq : q ∈ family (ProjectionProgram.project r h)) :
    (roots q.children).Pairwise (fun p q => p.lower < q.lower) :=
  ForestIntervals.children_ordered (ProjectionProgram.project r h) 0 order.length
    (stored_range E r V order h hr hn ho he) q hq

theorem family_order [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order)
    (he : Equiv h (run E 1 order (Size.initial r V))) :
    (family (ProjectionProgram.project r h)).map Node.mark = order := by
  rw [family_marks, stored_order E r V order h hr hn ho he]

theorem stored_root [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order)
    (he : Equiv h (run E 1 order (Size.initial r V))) :
    ∃ children, ProjectionProgram.project r h = .node r 0 order.length children .empty := by
  obtain ⟨children, hs⟩ := RootProgram.root_shape r (annotate_correct h 0)
    (RootForm.stored E r V order h ho he)
  have hp : ProjectionProgram.project r h = .node r 0
      (upper (annotate h 0).tree) (GenericForest.map Mark.vertex children) .empty := by
    rw [ProjectionProgram.forest_exact, hs]
    rfl
  have hi := stored_range E r V order h hr hn ho he
  rw [hp] at hi
  have hu : order.length = upper (annotate h 0).tree := hi.2.2
  refine ⟨GenericForest.map Mark.vertex children, ?_⟩
  rw [hp, hu]

theorem stored_nearest_inclusion [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (h : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order)
    (he : Equiv h (run E 1 order (Size.initial r V)))
    (p q : Node α) (hp : p ∈ family (ProjectionProgram.project r h))
    (hq : q ∈ family (ProjectionProgram.project r h)) :
    q ∈ roots p.children ↔ ForestStructure.Proper id q p ∧
      ¬ ∃ z ∈ family (ProjectionProgram.project r h),
        ForestStructure.Proper id z p ∧ ForestStructure.Proper id q z := by
  apply ForestStructure.direct_inclusion id (ProjectionProgram.project r h) _ p q hp hq
  rw [labels_order E r V order h hr hn ho he]
  exact ho.2.1

end DynamicLexBFS.ProjectionCorrect
