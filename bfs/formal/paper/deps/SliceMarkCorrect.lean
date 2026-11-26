module
public import NoPopEvent
public import SliceProjection

@[expose] public section

/-! The computed mark traversal finds the actual selected-cell carriers.
Singleton carriers are justified by the absence of their pop event, and
unique selected vertices make the result independent of witness choices. -/
namespace DynamicLexBFS.SliceMarkCorrect
open History RecordedSubtree SliceMarks CertificateIndex CertificateIntervals
open Completion SelectionSlices
variable {α : Type}

theorem leaf_subtree (sub : Tree α) (v : α) (t : Nat)
    (hs : IsSubtree sub (.done v t)) : sub = .done v t := by
  cases hs
  rfl

theorem indexed_subtree (h : Tree α) (i p born : Nat) (nd : Node α)
    (hm : nd ∈ enumerate h i p born) : IsSubtree nd.subtree h := by
  induction h generalizing i p born with
  | cell C => have he := List.mem_singleton.mp hm; subst nd; exact .here _
  | done v t => have he := List.mem_singleton.mp hm; subst nd; exact .here _
  | branch k t cache l r ihl ihr =>
    rcases List.mem_cons.mp hm with he | hm
    · subst nd; exact .here _
    · rcases List.mem_append.mp hm with hl | hr
      · exact .left k t cache (ihl (i+1) i t hl)
      · exact .right k t cache (ihr (i+1+Size.nodes l) i t hr)

theorem pop_mark (v : α) (t : Nat) (cache : List α) (l r h : Tree α)
    (hs : IsSubtree (.branch (.pop v) t cache l r) h) (hv : PopValidity.Valid h) :
    (⟨v,t,.branch (.pop v) t cache l r⟩ : Mark α) ∈ marks h := by
  induction hs with
  | here => exact List.mem_cons_self
  | @left a b k s cached hs ih =>
    cases k with
    | root => exact List.mem_append_left _ (ih hv.1)
    | hit w => exact List.mem_append_left _ (ih hv.1)
    | pop w =>
      have he := leaf_subtree _ w s (hv.1 ▸ hs)
      cases he
  | right k s cached hs ih =>
    cases k with
    | root => exact List.mem_append_right _ (ih hv.2)
    | hit w => exact List.mem_append_right _ (ih hv.2)
    | pop w => exact List.mem_cons_of_mem _ (ih hv.2)

theorem singleton_mark (v : α) (t : Nat) (h : Tree α)
    (hs : IsSubtree (.done v t) h) (hv : PopValidity.Valid h)
    (ha : NoPopEvent.Absent v t h) :
    (⟨v,t,.done v t⟩ : Mark α) ∈ marks h := by
  induction hs with
  | here => exact List.mem_singleton_self _
  | @left a b k s cached hs ih =>
    cases k with
    | root => exact List.mem_append_left _ (ih hv.1 ha.2.1)
    | hit w => exact List.mem_append_left _ (ih hv.1 ha.2.1)
    | pop w =>
      have he := leaf_subtree _ w s (hv.1 ▸ hs)
      have hh : v = w ∧ t = s := Tree.done.inj he
      rcases hh with ⟨rfl, rfl⟩
      exact False.elim (ha.1 ⟨rfl, rfl⟩)
  | right k s cached hs ih =>
    cases k with
    | root => exact List.mem_append_right _ (ih hv.2 ha.2.2)
    | hit w => exact List.mem_append_right _ (ih hv.2 ha.2.2)
    | pop w => exact List.mem_cons_of_mem _ (ih hv.2 ha.2.2)

theorem vertex_injective (ms : List (Mark α)) (hu : (ms.map Mark.vertex).Nodup)
    (m n : Mark α) (hm : m ∈ ms) (hn : n ∈ ms) (he : m.vertex = n.vertex) : m = n := by
  induction ms with
  | nil => simp at hm
  | cons a as ih =>
    have hnd := List.nodup_cons.mp hu
    rcases List.mem_cons.mp hm with hm | hm
    · subst m
      rcases List.mem_cons.mp hn with hn | hn
      · exact hn.symm
      · exact False.elim (hnd.1 (he.symm ▸ List.mem_map.mpr ⟨n, hn, rfl⟩))
    · rcases List.mem_cons.mp hn with hn | hn
      · subst n
        exact False.elim (hnd.1 (he ▸ List.mem_map.mpr ⟨m, hm, rfl⟩))
      · exact ih hnd.2 hm hn

theorem recorded_mark [DecidableEq α] (E : α → α → Bool) (r v : α)
    (V pre post : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hc : Closed E V) (hne : pre ≠ [])
    (ho : RootedOrder E r V (pre ++ v :: post))
    (he : Equiv stored (run E 1 (pre ++ v :: post) (Size.initial r V))) :
    ∃ m ∈ marks stored, m.vertex = v ∧ m.time = 1 + pre.length ∧
      Segment (project false m.subtree) (pre ++ v :: post) ∧
      ∀ w, w ∈ project false m.subtree ↔ Slice E r pre v w := by
  obtain ⟨C, rest, nd, hf, hv, hnd, hshape, hp, hm⟩ :=
    SliceProjection.recorded_node E r v V pre post stored hr hn hc hne ho he
  have hs := indexed_subtree stored 1 0 0 nd hnd
  have hvalid := PopValidity.stored_valid E r V (pre ++ v :: post) stored he
  have hmark : (⟨v,1+pre.length,nd.subtree⟩ : Mark α) ∈ marks stored := by
    by_cases hsingle : C.erase v = []
    · have hnode : nd.subtree = .done v (1+pre.length) := by
        simpa only [PopSlice.PopShape, ite_eq_left hsingle] using hshape
      rw [hnode] at hs ⊢
      exact singleton_mark v (1+pre.length) stored hs hvalid
        (NoPopEvent.singleton_recorded E r v V pre post C rest stored hr hn hf hv hsingle he)
    · obtain ⟨tail, hnode⟩ : ∃ tail, nd.subtree =
          .branch (.pop v) (1+pre.length) [] (.done v (1+pre.length)) tail := by
        simpa only [PopSlice.PopShape, ite_eq_right hsingle] using hshape
      rw [hnode] at hs ⊢
      exact pop_mark v (1+pre.length) [] _ tail stored hs hvalid
  refine ⟨⟨v,1+pre.length,nd.subtree⟩, hmark, rfl, rfl,
    (stored_node_intervals E r V (pre ++ v :: post) stored hr hn ho.2.2.2 he nd hnd).1, ?_⟩
  intro w
  constructor
  · intro hw
    exact (hm w).mp (SliceProjection.project_members nd.subtree w hw)
  · intro hw
    exact (stored_reachable_projection E r V (pre ++ v :: post) stored hr hn ho he nd hnd
      w ((hm w).mpr hw)).mpr hw.1

theorem member_correct [DecidableEq α] (E : α → α → Bool) (r v : α)
    (V pre post : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hc : Closed E V) (hne : pre ≠ [])
    (ho : RootedOrder E r V (pre ++ v :: post))
    (he : Equiv stored (run E 1 (pre ++ v :: post) (Size.initial r V)))
    (m : Mark α) (hm : m ∈ marks stored) (hv : m.vertex = v) :
    m.time = 1 + pre.length ∧ Segment (project false m.subtree) (pre ++ v :: post) ∧
      ∀ w, w ∈ project false m.subtree ↔ Slice E r pre v w := by
  obtain ⟨n, hn', hnv, hnt, hseg, hs⟩ := recorded_mark E r v V pre post stored hr hn hc hne ho he
  have heq := vertex_injective (marks stored)
    (stored_marks_unique E r V (pre ++ v :: post) stored hr hn ho he).1
    m n hm hn' (hv.trans hnv.symm)
  subst m
  exact ⟨hnt, hseg, hs⟩

end DynamicLexBFS.SliceMarkCorrect
