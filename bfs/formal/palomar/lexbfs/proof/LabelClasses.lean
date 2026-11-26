module
public import EqualLabels

@[expose] public section

/-! Every radix cell is exactly an equality class of chronological labels,
and the whole cell sequence is strictly decreasing under label comparison.
These facts are transported to the actual stored fringe through Equiv. -/
namespace DynamicLexBFS.LabelClasses
open History Completion EqualLabels
variable {α : Type}

def Before (E : α → α → Bool) (seen A B : List α) : Prop :=
  ∀ u ∈ A, ∀ v ∈ B, Partition.better E seen u v = true

theorem class_subset (E : α → α → Bool) (seen V C : List α)
    (hc : C ∈ Partition.classes E seen V) : C ⊆ V := by
  intro v hv
  exact (Partition.classes_vertices E seen V).mem_iff.mp
    (List.mem_flatten.mpr ⟨C, hc, hv⟩)

theorem class_members (E : α → α → Bool) (seen V C : List α)
    (hc : C ∈ Partition.classes E seen V) (u : α) (hu : u ∈ C) (v : α) :
    v ∈ C ↔ v ∈ V ∧ SameLabel E seen u v := by
  induction seen generalizing V C with
  | nil =>
    by_cases he : V = []
    · simp [Partition.classes, Partition.nonempty, he] at hc
    · have hCV : C = V := by simpa [Partition.classes, Partition.nonempty, he] using hc
      subst C
      simp [SameLabel]
  | cons p ps ih =>
    rcases List.mem_append.mp hc with hit | miss
    · have hup := (List.mem_filter.mp (class_subset E ps _ C hit hu)).2
      constructor
      · intro hv
        have hx := (ih _ C hit hu).mp hv
        have hm := List.mem_filter.mp hx.1
        exact ⟨hm.1, (same_cons E p ps u v).mpr ⟨hup.trans hm.2.symm, hx.2⟩⟩
      · rintro ⟨hv, hs⟩
        have hh := (same_cons E p ps u v).mp hs
        exact (ih _ C hit hu).mpr ⟨List.mem_filter.mpr ⟨hv, hh.1.symm.trans hup⟩, hh.2⟩
    · have hup : E p u = false := by
        simpa using (List.mem_filter.mp (class_subset E ps _ C miss hu)).2
      constructor
      · intro hv
        have hx := (ih _ C miss hu).mp hv
        have hm := List.mem_filter.mp hx.1
        have hvp : E p v = false := by simpa using hm.2
        exact ⟨hm.1, (same_cons E p ps u v).mpr ⟨hup.trans hvp.symm, hx.2⟩⟩
      · rintro ⟨hv, hs⟩
        have hh := (same_cons E p ps u v).mp hs
        have hvp : E p v = false := hh.1.symm.trans hup
        exact (ih _ C miss hu).mpr ⟨List.mem_filter.mpr ⟨hv, by simp [hvp]⟩, hh.2⟩

theorem classes_ordered (E : α → α → Bool) (seen V : List α) :
    (Partition.classes E seen V).Pairwise (Before E seen) := by
  induction seen generalizing V with
  | nil => by_cases he : V = [] <;> simp [Partition.classes, Partition.nonempty, he]
  | cons p ps ih =>
    apply List.pairwise_append.mpr
    refine ⟨?_, ?_, ?_⟩
    · apply (ih (V.filter (E p))).imp_of_mem
      intro A B hA hB hAB u hu v hv
      have hup := (List.mem_filter.mp (class_subset E ps _ A hA hu)).2
      have hvp := (List.mem_filter.mp (class_subset E ps _ B hB hv)).2
      simpa [Partition.better, hup, hvp] using hAB u hu v hv
    · apply (ih (V.filter (fun v => !E p v))).imp_of_mem
      intro A B hA hB hAB u hu v hv
      have hup : E p u = false := by
        simpa using (List.mem_filter.mp (class_subset E ps _ A hA hu)).2
      have hvp : E p v = false := by
        simpa using (List.mem_filter.mp (class_subset E ps _ B hB hv)).2
      simpa [Partition.better, hup, hvp] using hAB u hu v hv
    · intro A hA B hB u hu v hv
      have hup := (List.mem_filter.mp (class_subset E ps _ A hA hu)).2
      have hvp : E p v = false := by
        simpa using (List.mem_filter.mp (class_subset E ps _ B hB hv)).2
      simp [Partition.better, hup, hvp]

theorem fringe_match (h h' : Tree α) (he : Equiv h h') (C : List α)
    (hc : C ∈ fringe h) : ∃ D ∈ fringe h', C.Perm D := by
  induction he with
  | @cell A B hp =>
    have ha : A ≠ [] := by intro ha; simp [fringe, ha] at hc
    have hCA : C = A := by simpa [fringe, ha] using hc
    have hb : B ≠ [] := fun hb => ha ((perm_nil_iff hp).mpr hb)
    exact ⟨B, by simp [fringe, hb], hCA ▸ hp⟩
  | done v t => simp [fringe] at hc
  | branch hl hr ihl ihr =>
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨D, hD, hp⟩ := ihl hc
      exact ⟨D, List.mem_append_left _ hD, hp⟩
    · obtain ⟨D, hD, hp⟩ := ihr hc
      exact ⟨D, List.mem_append_right _ hD, hp⟩

theorem before_permutations (E : α → α → Bool) (seen A B A' B' : List α)
    (ha : A.Perm A') (hb : B.Perm B') (h : Before E seen A' B') : Before E seen A B :=
  fun u hu v hv => h u (ha.mem_iff.mp hu) v (hb.mem_iff.mp hv)

theorem equiv_ordered (E : α → α → Bool) (seen : List α) (h h' : Tree α)
    (he : Equiv h h') (ho : (fringe h').Pairwise (Before E seen)) :
    (fringe h).Pairwise (Before E seen) := by
  induction he with
  | cell hp =>
    unfold fringe
    split <;> simp
  | done v t => simp [fringe]
  | branch hl hr ihl ihr =>
    obtain ⟨hol, hor, hoc⟩ := List.pairwise_append.mp ho
    apply List.pairwise_append.mpr
    refine ⟨ihl hol, ihr hor, ?_⟩
    intro A hA B hB
    obtain ⟨A', hA', hpA⟩ := fringe_match _ _ hl A hA
    obtain ⟨B', hB', hpB⟩ := fringe_match _ _ hr B hB
    exact before_permutations E seen A B A' B' hpA hpB (hoc A' hA' B' hB')

theorem ready_classes [DecidableEq α] (E : α → α → Bool) (r : α)
    (V seen : List α) (h : Tree α) (hr : Ready E r V seen h) :
    (fringe h).Pairwise (Before E seen) ∧
      ∀ C ∈ fringe h, ∀ u ∈ C, ∀ v,
        v ∈ C ↔ v ∈ remaining V seen ∧ SameLabel E seen u v := by
  obtain ⟨reference, he, hf⟩ := hr.partition
  refine ⟨equiv_ordered E seen h reference he (by rw [hf]; exact classes_ordered E seen _), ?_⟩
  intro C hC u hu v
  obtain ⟨D, hD, hp⟩ := fringe_match h reference he C hC
  rw [hp.mem_iff]
  exact class_members E seen (remaining V seen) D (hf ▸ hD) u (hp.mem_iff.mp hu) v

theorem recorded_classes [DecidableEq α] (E : α → α → Bool) (r : α)
    (V pre : List α) (hr : r ∈ V) (hn : V.Nodup) (hne : pre ≠ [])
    (hv : Execution.Valid E r [] 1 pre (Size.initial r V)) :
    (fringe (run E 1 pre (Size.initial r V))).Pairwise (Before E pre) ∧
      ∀ C ∈ fringe (run E 1 pre (Size.initial r V)), ∀ u ∈ C, ∀ v,
        v ∈ C ↔ v ∈ remaining V pre ∧ SameLabel E pre u v :=
  ready_classes E r V pre _ (ready_prefix E r V pre hr hn hne hv)

end DynamicLexBFS.LabelClasses
