module
public import CircularFamily

@[expose] public section

/-! All inactive node links are null. This stronger invariant is preserved
by the actual pointer edits; it is not inferred from active row contents. -/
namespace DynamicLexBFS.CircularNull
open CircularStore CircularProgram
variable {ρ κ : Type} [DecidableEq ρ] [DecidableEq κ]

def Null (heap : Heap κ) (rows : ρ → List κ) : Prop :=
  ∀ h, (∀ p, h ∉ rows p) → heap.next h = none ∧ heap.prev h = none

omit [DecidableEq ρ] [DecidableEq κ] in
theorem empty_null : Null (CircularFamily.empty : CircularFamily.State ρ κ).heap (fun _ : ρ => []) :=
  fun _ _ => ⟨rfl,rfl⟩

omit [DecidableEq ρ] in
theorem clear_identity (heap : Heap κ) (v : κ) (hn : heap.next v = none) (hp : heap.prev v = none) :
    clearHeap heap v = heap := by
  have hn' : (clearHeap heap v).next = heap.next := by
    funext a
    by_cases ha : a = v <;> simp [clearHeap,setField,write,ha,hn]
  have hp' : (clearHeap heap v).prev = heap.prev := by
    funext a
    by_cases ha : a = v <;> simp [clearHeap,setField,write,ha,hp]
  exact (congrArg (fun f => (⟨f,(clearHeap heap v).prev⟩ : Heap κ)) hn').trans
    (congrArg (fun f => (⟨heap.next,f⟩ : Heap κ)) hp')

omit [DecidableEq ρ] in
theorem erase_untouched (state : State κ) (v a : κ) (pre post : List κ)
    (hm : Model state (pre ++ v :: post)) (ha : a ∉ pre ++ v :: post) :
    (run (erase v) state).2.1.heap.next a = state.heap.next a ∧
      (run (erase v) state).2.1.heap.prev a = state.heap.prev a := by
  have hv : v ∈ pre ++ v :: post := by simp
  obtain ⟨p,q,hp,hq,hprev,hnext⟩ := CircularFrame.links_members state (pre ++ v :: post) v hm hv
  obtain ⟨h,hh⟩ : ∃ h, state.head = some h := by
    cases pre with
    | nil => exact ⟨v,hm.1⟩
    | cons h pre => exact ⟨h,hm.1⟩
  have hav : a ≠ v := fun he => ha (he.symm ▸ hv)
  have hap : a ≠ p := fun he => ha (he.symm ▸ hp)
  have haq : a ≠ q := fun he => ha (he.symm ▸ hq)
  rcases CircularFrame.erase_heap_cases state h v hh with he | he
  · rw [he]
    simp [clearHeap,setField,write,hav]
  · rw [he]
    exact CircularEdits.erase_frame_fields state.heap v p q a hprev hnext hav hap haq

theorem append_null (state : CircularFamily.State ρ κ) (rows : ρ → List κ) (p : ρ) (v : κ)
    (hm : CircularFamily.Model state rows) (hn : Null state.heap rows) :
    Null (CircularFamily.append state p v).1.heap
      (CircularFamily.replace rows p (rows p ++ [v])) := by
  intro a ha
  have hold : ∀ q, a ∉ rows q := by
    intro q hmem
    apply ha q
    by_cases hq : q = p
    · subst q
      simp only [CircularFamily.replace,ite_true]
      exact List.mem_append_left _ hmem
    · simpa only [CircularFamily.replace,ite_eq_right hq] using hmem
  have hav : a ≠ v := by
    intro he
    apply ha p
    simp [CircularFamily.replace,he]
  have hf := CircularFrame.append_untouched (CircularFamily.view state p) (rows p) v a (hm.lists p) (hold p) hav
  exact ⟨hf.1.trans (hn a hold).1,hf.2.trans (hn a hold).2⟩

theorem erase_null (state : CircularFamily.State ρ κ) (rows : ρ → List κ) (p : ρ) (v : κ)
    (pre post : List κ) (hm : CircularFamily.Model state rows) (hn : Null state.heap rows)
    (hr : rows p = pre ++ v :: post) :
    Null (CircularFamily.erase state p v).1.heap (CircularFamily.replace rows p (pre ++ post)) := by
  intro a ha
  by_cases hav : a = v
  · subst a
    exact (CircularFamily.erase_correct_cost state rows p v pre post hm hr).2.1
  · have hold : ∀ q, a ∉ rows q := by
      intro q hmem
      apply ha q
      by_cases hq : q = p
      · subst q
        rw [hr] at hmem
        simp only [CircularFamily.replace,ite_true]
        rcases List.mem_append.mp hmem with hp | hp
        · exact List.mem_append_left _ hp
        · rcases List.mem_cons.mp hp with he | hp
          · exact False.elim (hav he)
          · exact List.mem_append_right _ hp
      · simpa only [CircularFamily.replace,ite_eq_right hq] using hmem
    have hp : Model (CircularFamily.view state p) (pre ++ v :: post) := by rw [← hr]; exact hm.lists p
    have hnot : a ∉ pre ++ v :: post := by simpa only [← hr] using hold p
    have hf := erase_untouched (CircularFamily.view state p) v a pre post hp hnot
    exact ⟨hf.1.trans (hn a hold).1,hf.2.trans (hn a hold).2⟩

end DynamicLexBFS.CircularNull
