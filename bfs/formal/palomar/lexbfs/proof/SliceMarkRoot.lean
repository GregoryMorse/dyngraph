module
public import SliceMarkCorrect

@[expose] public section

/-! The first mark is the distinguished root. Replace its singleton
carrier by the whole certificate, whose selected projection is the full
reachable set. Every later mark retains its computed carrier. -/
namespace DynamicLexBFS.SliceMarkRoot
open History Completion SliceMarks SelectionSlices CertificateIntervals
variable {α : Type}

def normalize (r : α) (whole : Tree α) : List (Mark α) → List (Mark α)
  | [] => []
  | _ :: tail => ⟨r,1,whole⟩ :: tail

def normalized (r : α) (whole : Tree α) := normalize r whole (marks whole)

theorem first_mark (ms : List (Mark α)) (order : List α) (r : α)
    (hm : ms.map Mark.vertex = order) (hh : order.head? = some r) :
    ∃ first tail, ms = first :: tail ∧ first.vertex = r := by
  cases ms with
  | nil => simp [← hm] at hh
  | cons first tail =>
    exact ⟨first, tail, rfl, by simpa [← hm] using hh⟩

theorem normalize_vertices (ms : List (Mark α)) (order : List α) (r : α)
    (whole : Tree α) (hm : ms.map Mark.vertex = order) (hh : order.head? = some r) :
    (normalize r whole ms).map Mark.vertex = order := by
  obtain ⟨first, tail, he, hv⟩ := first_mark ms order r hm hh
  rw [he, List.map_cons, hv] at hm
  simpa only [he, normalize, List.map_cons] using hm

theorem stored_order [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order)
    (he : Equiv stored (run E 1 order (Size.initial r V))) :
    (normalized r stored).map Mark.vertex = order :=
  normalize_vertices (marks stored) order r stored
    (stored_mark_order E r V order stored hr hn ho.2.2.2 he) ho.1

theorem stored_unique [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order)
    (he : Equiv stored (run E 1 order (Size.initial r V))) :
    ((normalized r stored).map Mark.vertex).Nodup ∧
      (normalized r stored).length = order.length := by
  have hm := stored_order E r V order stored hr hn ho he
  exact ⟨hm.symm ▸ ho.2.1, by simpa only [List.length_map] using congrArg List.length hm⟩

theorem retains_nonroot (ms : List (Mark α)) (order : List α) (r : α)
    (whole : Tree α) (hm : ms.map Mark.vertex = order) (hh : order.head? = some r)
    (m : Mark α) (hmem : m ∈ ms) (hv : m.vertex ≠ r) : m ∈ normalize r whole ms := by
  obtain ⟨first, tail, he, hfirst⟩ := first_mark ms order r hm hh
  rw [he] at hmem ⊢
  rcases List.mem_cons.mp hmem with hmem | hmem
  · subst m; exact False.elim (hv hfirst)
  · exact List.mem_cons_of_mem _ hmem

theorem selected_mark [DecidableEq α] (E : α → α → Bool) (r v : α)
    (V pre post : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hc : Closed E V) (ho : RootedOrder E r V (pre ++ v :: post))
    (he : Equiv stored (run E 1 (pre ++ v :: post) (Size.initial r V))) :
    ∃ m ∈ normalized r stored, m.vertex = v ∧ m.time = 1 + pre.length ∧
      Segment (project false m.subtree) (pre ++ v :: post) ∧
      ∀ w, w ∈ project false m.subtree ↔ Slice E r pre v w := by
  have hm := stored_mark_order E r V (pre ++ v :: post) stored hr hn ho.2.2.2 he
  cases pre with
  | nil =>
    have hvr : v = r := by simpa using ho.1
    subst v
    obtain ⟨first, tail, hmarks, hfirst⟩ := first_mark (marks stored) (r :: post) r hm ho.1
    have hnorm : normalized r stored = (⟨r,1,stored⟩ : Mark α) :: tail := by
      simp only [normalized, hmarks, normalize]
    refine ⟨⟨r,1,stored⟩, ?_, rfl, rfl, ?_, ?_⟩
    · rw [hnorm]; exact List.mem_cons_self
    · refine ⟨[], [], ?_⟩
      simp only [List.nil_append, List.append_nil,
        (stored_orders E r V (r :: post) stored hr hn ho.2.2.2 he).1]
    · exact SliceProjection.root_projection E r V (r :: post) stored hr hn ho he
  | cons a as =>
    have har : a = r := by simpa using ho.1
    have hrpre : r ∈ a :: as := by simp [har]
    have hvnot : v ∉ a :: as := by
      intro hv
      exact (List.nodup_append.mp ho.2.1).2.2 v hv v (by simp) rfl
    have hvr : v ≠ r := by intro hh; subst v; exact hvnot hrpre
    obtain ⟨m, hmem, hmv, hmt, hseg, hslice⟩ :=
      SliceMarkCorrect.recorded_mark E r v V (a :: as) post stored hr hn hc (by simp) ho he
    exact ⟨m, retains_nonroot (marks stored) ((a :: as) ++ v :: post) r stored hm ho.1
      m hmem (fun hh => hvr (hmv.symm.trans hh)), hmv, hmt, hseg, hslice⟩

theorem member_correct [DecidableEq α] (E : α → α → Bool) (r v : α)
    (V pre post : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hc : Closed E V) (ho : RootedOrder E r V (pre ++ v :: post))
    (he : Equiv stored (run E 1 (pre ++ v :: post) (Size.initial r V)))
    (m : Mark α) (hm : m ∈ normalized r stored) (hv : m.vertex = v) :
    m.time = 1 + pre.length ∧ Segment (project false m.subtree) (pre ++ v :: post) ∧
      ∀ w, w ∈ project false m.subtree ↔ Slice E r pre v w := by
  obtain ⟨n, hmem, hnv, hnt, hseg, hs⟩ := selected_mark E r v V pre post stored hr hn hc ho he
  have heq := SliceMarkCorrect.vertex_injective (normalized r stored)
    (stored_unique E r V (pre ++ v :: post) stored hr hn ho he).1
    m n hm hmem (hv.trans hnv.symm)
  subst m
  exact ⟨hnt, hseg, hs⟩

end DynamicLexBFS.SliceMarkRoot
