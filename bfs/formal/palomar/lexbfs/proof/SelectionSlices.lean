module
public import EqualLabels

@[expose] public section

/-! A selection-time slice is specified by reachability, being unselected,
and equality of chronological labels. The non-root case is identified with
the actual front cell of recorded replay. The root slice includes every
reachable vertex despite the implementation's artificial root split. -/
namespace DynamicLexBFS.SelectionSlices
open Completion History EqualLabels
variable {α : Type}

def Slice (E : α → α → Bool) (r : α) (seen : List α) (v w : α) : Prop :=
  Reachable E r w ∧ w ∉ seen ∧ SameLabel E seen w v

theorem root_slice (E : α → α → Bool) (r w : α) :
    Slice E r [] r w ↔ Reachable E r w := by
  simp [Slice, SameLabel]

theorem root_maximum (E : α → α → Bool) (r v w : α) (seen : List α)
    (hw : Slice E r seen v w) : Slice E r [] r w :=
  (root_slice E r w).mpr hw.1

theorem overlap_subset (E : α → α → Bool) (r v w z : α)
    (before later : List α) (hp : before ⊆ later)
    (hz : Slice E r before v z) (hz' : Slice E r later w z) :
    ∀ u, Slice E r later w u → Slice E r before v u := by
  intro u hu
  refine ⟨hu.1, (fun hm => hu.2.1 (hp hm)), ?_⟩
  intro p hm
  exact ((hu.2.2 p (hp hm)).trans (hz'.2.2 p (hp hm)).symm).trans (hz.2.2 p hm)

theorem slices_laminar (E : α → α → Bool) (r v w : α)
    (before later : List α) (hp : before ⊆ later) :
    (∀ u, Slice E r before v u → ¬Slice E r later w u) ∨
      (∀ u, Slice E r later w u → Slice E r before v u) := by
  classical
  by_cases hh : ∃ z, Slice E r before v z ∧ Slice E r later w z
  · obtain ⟨z, hz, hz'⟩ := hh
    exact Or.inr (overlap_subset E r v w z before later hp hz hz')
  · exact Or.inl (fun u hu hu' => hh ⟨u, hu, hu'⟩)

theorem contains_selected (E : α → α → Bool) (r v : α) (seen : List α)
    (hr : Reachable E r v) (hn : v ∉ seen) : Slice E r seen v v :=
  ⟨hr, hn, same_refl E seen v⟩

theorem earlier_slice_differs (E : α → α → Bool) (r v w : α)
    (before later : List α) (hr : Reachable E r v) (hn : v ∉ before)
    (hl : v ∈ later) : Slice E r before v ≠ Slice E r later w := by
  intro he
  have hs := contains_selected E r v before hr hn
  rw [he] at hs
  exact hs.2.1 hl

theorem ordered_slices_distinct [DecidableEq α] (E : α → α → Bool) (r v w : α)
    (V pre middle post : List α)
    (ho : RootedOrder E r V (pre ++ (v :: middle) ++ (w :: post))) :
    Slice E r pre v ≠ Slice E r (pre ++ (v :: middle)) w := by
  have hn : (pre ++ ((v :: middle) ++ (w :: post))).Nodup := by
    simpa only [List.append_assoc] using ho.2.1
  have hnot : v ∉ pre := by
    intro hv
    exact (List.nodup_append.mp hn).2.2 v hv v (by simp) rfl
  have hr : Reachable E r v := (ho.2.2.1 v).mpr (by simp)
  exact earlier_slice_differs E r v w pre (pre ++ (v :: middle)) hr hnot (by simp)

theorem front_cell (h : Tree α) (C : List α) (rest : List (List α))
    (hf : fringe h = C :: rest) (v : α) :
    Partition.Front v (fringe h) ↔ v ∈ C := by
  simp [Partition.Front, hf]

theorem ready_cell [DecidableEq α] (E : α → α → Bool) (r : α)
    (V seen : List α) (h : Tree α) (hr : Ready E r V seen h)
    (C : List α) (rest : List (List α)) (hf : fringe h = C :: rest)
    (v : α) (hv : v ∈ C) (w : α) :
    w ∈ C ↔ w ∈ remaining V seen ∧ SameLabel E seen w v := by
  have hvf := (front_cell h C rest hf v).mpr hv
  have hvm := (ready_front E r V seen h hr v).mp hvf
  constructor
  · intro hw
    have hwm := (ready_front E r V seen h hr w).mp
      ((front_cell h C rest hf w).mpr hw)
    exact ⟨hwm.1, (same_iff_comparisons E seen w v).mpr
      ⟨hvm.2 w hwm.1, hwm.2 v hvm.1⟩⟩
  · rintro ⟨hwm, hs⟩
    apply (front_cell h C rest hf w).mp
    apply (ready_front E r V seen h hr w).mpr
    refine ⟨hwm, ?_⟩
    intro u hu
    rw [replace_right E seen w v u hs]
    exact hvm.2 u hu

theorem cell_reachable [DecidableEq α] (E : α → α → Bool) (r : α)
    (V seen : List α) (h : Tree α) (hr : Ready E r V seen h)
    (C : List α) (rest : List (List α)) (hf : fringe h = C :: rest)
    (v : α) (hv : v ∈ C) (hreached : Execution.Reached E r seen v)
    (w : α) (hw : w ∈ C) : Reachable E r w := by
  have hvn := (mem_remaining V seen v).mp
    ((ready_cell E r V seen h hr C rest hf v hv v).mp hv).1
  have hs := ((ready_cell E r V seen h hr C rest hf v hv w).mp hw).2
  rcases hreached with he | ⟨p, hp, hpv⟩
  · subst v
    exact False.elim (hvn.2 hr.root_seen)
  · exact .step (hr.reached p hp) ((hs p hp).trans hpv)

theorem ready_slice [DecidableEq α] (E : α → α → Bool) (r : α)
    (V seen : List α) (h : Tree α) (hc : Closed E V) (hr : Ready E r V seen h)
    (C : List α) (rest : List (List α)) (hf : fringe h = C :: rest)
    (v : α) (hv : v ∈ C) (hreached : Execution.Reached E r seen v) (w : α) :
    w ∈ C ↔ Slice E r seen v w := by
  constructor
  · intro hw
    have hm := (ready_cell E r V seen h hr C rest hf v hv w).mp hw
    exact ⟨cell_reachable E r V seen h hr C rest hf v hv hreached w hw,
      ((mem_remaining V seen w).mp hm.1).2, hm.2⟩
  · rintro ⟨hw, hn, hs⟩
    apply (ready_cell E r V seen h hr C rest hf v hv w).mpr
    exact ⟨(mem_remaining V seen w).mpr
      ⟨reachable_in E r V hc (hr.subset hr.root_seen) w hw, hn⟩, hs⟩

theorem recorded_selection [DecidableEq α] (E : α → α → Bool) (r : α)
    (V pre post : List α) (v : α) (hr : r ∈ V) (hn : V.Nodup)
    (hc : Closed E V) (hne : pre ≠ [])
    (hv : Execution.Valid E r [] 1 (pre ++ v :: post) (Size.initial r V)) :
    ∃ C rest, fringe (run E 1 pre (Size.initial r V)) = C :: rest ∧
      v ∈ C ∧ ∀ w, w ∈ C ↔ Slice E r pre v w := by
  have hs := (valid_append E r [] pre (v :: post) 1 (Size.initial r V)).mp hv
  have hready := ready_prefix E r V pre hr hn hne hs.1
  have htail : Execution.Valid E r pre (1 + pre.length) (v :: post)
      (run E 1 pre (Size.initial r V)) := by simpa using hs.2
  obtain ⟨C, rest, hf, hvc⟩ := htail.1
  exact ⟨C, rest, hf, hvc, ready_slice E r V pre _ hc hready C rest hf v hvc htail.2.1⟩

end DynamicLexBFS.SelectionSlices
