module
public import SelectionSlices
public import PopSlice
public import CertificateIntervals

@[expose] public section

/-! The slice formula is derived for actual nodes of a completed stored
certificate, including its root convention and interval interpretation.
Construction of the inclusion tree and its operation charge are separate. -/
namespace DynamicLexBFS.SliceProjection
open History Completion SelectionSlices PopSlice RecordedSubtree
open CertificateIndex CertificateIntervals
variable {α : Type}

theorem project_members (h : Tree α) (v : α) (hv : v ∈ project false h) :
    v ∈ vertices h := by
  induction h with
  | cell C => simp [project] at hv
  | done w t => exact hv
  | branch k t cache l r ihl ihr =>
    rcases List.mem_append.mp hv with hl | hr
    · exact List.mem_append_left _ (ihl hl)
    · exact List.mem_append_right _ (ihr hr)

theorem root_projection [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order)
    (he : Equiv stored (run E 1 order (Size.initial r V))) (w : α) :
    w ∈ project false stored ↔ Slice E r [] r w := by
  rw [(stored_orders E r V order stored hr hn ho.2.2.2 he).1, root_slice]
  exact (ho.2.2.1 w).symm

theorem recorded_node [DecidableEq α] (E : α → α → Bool) (r v : α)
    (V pre post : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hc : Closed E V) (hne : pre ≠ [])
    (ho : RootedOrder E r V (pre ++ v :: post))
    (he : Equiv stored (run E 1 (pre ++ v :: post) (Size.initial r V))) :
    ∃ C rest nd, fringe (run E 1 pre (Size.initial r V)) = C :: rest ∧
      v ∈ C ∧ nd ∈ enumerate stored 1 0 0 ∧
      PopShape v (1 + pre.length) C nd.subtree ∧
      (vertices nd.subtree).Perm C ∧
      ∀ w, w ∈ vertices nd.subtree ↔ Slice E r pre v w := by
  obtain ⟨C, rest, hf, hv, hs⟩ :=
    recorded_selection E r V pre post v hr hn hc hne ho.2.2.2
  have he' : Equiv stored (run E (1 + pre.length) (v :: post)
      (run E 1 pre (Size.initial r V))) := by
    simpa only [run_append] using he
  obtain ⟨sub, hsub, hp, hshape⟩ := stored_fragment E v (1 + pre.length) C post
    (run E 1 pre (Size.initial r V)) stored (by simp [hf]) hv he'
  obtain ⟨nd, hnd, hndeq⟩ := indexed sub stored hsub 1 0 0
  refine ⟨C, rest, nd, hf, hv, hnd, ?_, ?_, ?_⟩
  · simpa only [hndeq] using hshape
  · simpa only [hndeq] using hp
  · intro w
    rw [hndeq, hp.mem_iff]
    exact hs w

theorem node_formula [DecidableEq α] (E : α → α → Bool) (r v : α)
    (pre C : List α) (t : Nat) (h : Tree α) (hp : PopShape v t C h)
    (hm : ∀ w, w ∈ vertices h ↔ Slice E r pre v w) :
    (h = .done v t ∧ ∀ w, Slice E r pre v w ↔ w = v) ∨
      ∃ rest, h = .branch (.pop v) t [] (.done v t) rest ∧
        ∀ w, Slice E r pre v w ↔ w = v ∨ w ∈ vertices rest := by
  by_cases hc : C.erase v = []
  · have he : h = .done v t := by simpa only [PopShape, ite_eq_left hc] using hp
    refine Or.inl ⟨he, ?_⟩
    intro w
    simpa only [he, vertices, List.mem_singleton] using (hm w).symm
  · obtain ⟨rest, he⟩ : ∃ rest, h = .branch (.pop v) t [] (.done v t) rest := by
      simpa only [PopShape, ite_eq_right hc] using hp
    refine Or.inr ⟨rest, he, ?_⟩
    intro w
    simpa only [he, vertices, List.singleton_append, List.mem_cons] using (hm w).symm

theorem recorded_interval [DecidableEq α] (E : α → α → Bool) (r v : α)
    (V pre post : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hc : Closed E V) (hne : pre ≠ [])
    (ho : RootedOrder E r V (pre ++ v :: post))
    (he : Equiv stored (run E 1 (pre ++ v :: post) (Size.initial r V))) :
    ∃ C nd, nd ∈ enumerate stored 1 0 0 ∧
      PopShape v (1 + pre.length) C nd.subtree ∧
      Segment (project false nd.subtree) (pre ++ v :: post) ∧
      (∀ w, w ∈ project false nd.subtree ↔ Slice E r pre v w) ∧
      (∀ w, w ∈ vertices nd.subtree ↔ Slice E r pre v w) := by
  obtain ⟨C, rest, nd, hf, hv, hnd, hshape, hp, hm⟩ :=
    recorded_node E r v V pre post stored hr hn hc hne ho he
  refine ⟨C, nd, hnd, hshape,
    (stored_node_intervals E r V (pre ++ v :: post) stored hr hn ho.2.2.2 he nd hnd).1,
    ?_, hm⟩
  intro w
  constructor
  · intro hw
    exact (hm w).mp (project_members nd.subtree w hw)
  · intro hw
    exact (stored_reachable_projection E r V (pre ++ v :: post) stored hr hn ho he nd hnd
      w ((hm w).mpr hw)).mpr hw.1

end DynamicLexBFS.SliceProjection
