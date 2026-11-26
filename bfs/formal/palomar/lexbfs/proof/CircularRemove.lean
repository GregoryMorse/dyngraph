module
public import CircularEdits

@[expose] public section

/-! Removal from a represented circular row, including the singleton and
head cases. Link clearing belongs to the same executed pointer program. -/
namespace DynamicLexBFS.CircularRemove
open CircularStore CircularProgram CircularEdits
variable {κ : Type} [DecidableEq κ]

omit [DecidableEq κ] in
theorem singleton_test (state : State κ) (h : κ) (tail : List κ) (hm : Model state (h :: tail)) :
    state.heap.next h = some h ↔ tail = [] := by
  rw [(head_links state h tail hm).2]
  cases tail with
  | nil => simp
  | cons a tail =>
    have hn := (List.nodup_cons.mp (model_nodup state (h :: a :: tail) hm)).1
    have hah : a ≠ h := fun he => hn (List.mem_cons.mpr (Or.inl he.symm))
    simp [hah]

theorem other_correct_cost (state : State κ) (h v : κ) (pre post : List κ)
    (hm : Model state (h :: (pre ++ v :: post))) (hv : h ≠ v) :
    Model (run (erase v) state).2.1 (h :: (pre ++ post)) ∧
      ((run (erase v) state).2.1.heap.next v = none ∧
        (run (erase v) state).2.1.heap.prev v = none) ∧
      (run (erase v) state).2.2 = 8 := by
  have hs : state.heap.next h ≠ some h := by
    intro he
    have hh := (singleton_test state h (pre ++ v :: post) hm).mp he
    have hl := congrArg List.length hh
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hl := member_links state h v pre post hm
  have hu := IndexedLinks.unlink_rep (lift state.heap) (some h) (some v) (pre.map some) (post.map some)
    (by simpa only [List.map_append,List.map_cons] using hm.2)
  have hcut : Model ⟨spliceHeap state.heap v,some h⟩ (h :: (pre ++ post)) := by
    refine ⟨rfl,?_⟩
    rw [lift_splice state.heap v (IndexedLinks.last h pre) (post.headD h) hl.1 hl.2]
    simpa only [List.map_append] using hu
  have hn := List.nodup_append.mp (List.nodup_cons.mp (model_nodup _ _ hm)).2
  have hvpre : v ∉ pre := fun hvp => hn.2.2 v hvp v (by simp) rfl
  have hvpost : v ∉ post := (List.nodup_cons.mp hn.2.1).1
  have hfresh : v ∉ h :: (pre ++ post) := by
    simp only [List.mem_cons,List.mem_append,not_or]
    exact ⟨Ne.symm hv,hvpre,hvpost⟩
  have hc := clear_frame _ _ v hcut hfresh
  rw [erase_other_run state h v hm.1 hs hv]
  exact ⟨hc,cleared _ v,rfl⟩

theorem head_correct_cost (state : State κ) (v : κ) (post : List κ) (hm : Model state (v :: post)) :
    Model (run (erase v) state).2.1 post ∧
      ((run (erase v) state).2.1.heap.next v = none ∧
        (run (erase v) state).2.1.heap.prev v = none) ∧
      (run (erase v) state).2.2 = if post = [] then 5 else 9 := by
  cases post with
  | nil =>
    have hs := (singleton_test state v [] hm).mpr rfl
    rw [erase_singleton_run state v v hm.1 hs]
    exact ⟨rfl,cleared _ v,by simp⟩
  | cons a tail =>
    have hs : state.heap.next v ≠ some v := by
      intro he
      exact List.cons_ne_nil a tail ((singleton_test state v (a :: tail) hm).mp he)
    have hl := head_links state v (a :: tail) hm
    have hr := rotate_rep (lift state.heap) (some v) (some a) (tail.map some) hm.2
    have hu := IndexedLinks.unlink_rep (lift state.heap) (some a) (some v) (tail.map some) []
      (by simpa only [List.append_nil] using hr)
    have hcut : Model ⟨spliceHeap state.heap v,some a⟩ (a :: tail) := by
      refine ⟨rfl,?_⟩
      rw [lift_splice state.heap v (IndexedLinks.last v (a :: tail)) a hl.1 hl.2]
      simpa only [List.append_nil] using hu
    have hv : v ∉ a :: tail := (List.nodup_cons.mp (model_nodup state (v :: a :: tail) hm)).1
    have hc := clear_frame _ _ v hcut hv
    rw [erase_head_run state v hm.1 hs,hl.2]
    exact ⟨hc,cleared _ v,by simp⟩

theorem correct_cost (state : State κ) (v : κ) (pre post : List κ)
    (hm : Model state (pre ++ v :: post)) :
    Model (run (erase v) state).2.1 (pre ++ post) ∧
      ((run (erase v) state).2.1.heap.next v = none ∧
        (run (erase v) state).2.1.heap.prev v = none) ∧
      (run (erase v) state).2.2 ≤ 9 := by
  cases pre with
  | nil =>
    have hh := head_correct_cost state v post hm
    refine ⟨hh.1,hh.2.1,?_⟩
    rw [hh.2.2]
    split <;> omega
  | cons h pre =>
    have hv : h ≠ v := by
      intro he
      have hn := (List.nodup_cons.mp (model_nodup _ _ hm)).1
      exact hn (by simp [he])
    have hh := other_correct_cost state h v pre post hm hv
    refine ⟨hh.1,hh.2.1,?_⟩
    rw [hh.2.2]
    omega

end DynamicLexBFS.CircularRemove
