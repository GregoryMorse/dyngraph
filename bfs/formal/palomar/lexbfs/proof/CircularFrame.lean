module
public import CircularAppend
public import CircularRemove

@[expose] public section

/-! Preserve other circular rows that share the same node heap. The frame
proof checks the addresses actually written by append and removal. -/
namespace DynamicLexBFS.CircularFrame
open CircularStore CircularProgram CircularEdits
variable {κ : Type} [DecidableEq κ]

omit [DecidableEq κ] in
theorem path_congr (f g : κ → κ) (start stop : κ) (xs : List κ)
    (hp : IndexedLinks.Path f start xs stop)
    (he : ∀ v ∈ start :: xs, g v = f v) : IndexedLinks.Path g start xs stop := by
  induction xs generalizing start with
  | nil => exact (he start (by simp)).trans hp
  | cons v tail ih =>
    exact ⟨(he start (by simp)).trans hp.1,
      ih v hp.2 (fun a ha => he a (List.mem_cons_of_mem start ha))⟩

omit [DecidableEq κ] in
theorem model_congr (left right : State κ) (xs : List κ) (hm : Model left xs)
    (hh : right.head = left.head)
    (hn : ∀ v ∈ xs, right.heap.next v = left.heap.next v)
    (hp : ∀ v ∈ xs, right.heap.prev v = left.heap.prev v) : Model right xs := by
  cases xs with
  | nil => exact hh.trans hm
  | cons h tail =>
    have hf (p : Option κ) (hm : p ∈ some h :: tail.map some) :
        (lift right.heap).next p = (lift left.heap).next p ∧
          (lift right.heap).prev p = (lift left.heap).prev p := by
      change p ∈ (h :: tail).map some at hm
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      exact ⟨hn v hv,hp v hv⟩
    refine ⟨hh.trans hm.1,hm.2.1,?_,?_⟩
    · exact path_congr _ _ _ _ _ hm.2.2.1 (fun p hp => (hf p hp).1)
    · exact path_congr _ _ _ _ _ hm.2.2.2 (fun p hp =>
        (hf p (by simpa only [List.mem_cons,List.mem_reverse] using hp)).2)

omit [DecidableEq κ] in
theorem split_member (xs : List κ) (v : κ) (hv : v ∈ xs) :
    ∃ pre post, xs = pre ++ v :: post := by
  induction xs with
  | nil => simp at hv
  | cons h tail ih =>
    rcases List.mem_cons.mp hv with he | ht
    · subst h
      exact ⟨[],tail,rfl⟩
    · obtain ⟨pre,post,hh⟩ := ih ht
      exact ⟨h :: pre,post,by simp only [hh,List.cons_append]⟩

theorem links_members (state : State κ) (xs : List κ) (v : κ)
    (hm : Model state xs) (hv : v ∈ xs) :
    ∃ p q, p ∈ xs ∧ q ∈ xs ∧ state.heap.prev v = some p ∧ state.heap.next v = some q := by
  cases xs with
  | nil => simp at hv
  | cons h tail =>
    by_cases he : v = h
    · subst v
      have hl := head_links state h tail hm
      exact ⟨IndexedLinks.last h tail,tail.headD h,IndexedLinks.last_member h tail,
        IndexedLinks.head_member h tail,hl⟩
    · have ht : v ∈ tail := (List.mem_cons.mp hv).resolve_left he
      obtain ⟨pre,post,hr⟩ := split_member tail v ht
      subst tail
      have hl := member_links state h v pre post hm
      refine ⟨IndexedLinks.last h pre,post.headD h,?_,?_,hl⟩
      · rcases List.mem_cons.mp (IndexedLinks.last_member h pre) with he | hp
        · exact List.mem_cons.mpr (Or.inl he)
        · exact List.mem_cons_of_mem h (List.mem_append_left _ hp)
      · rcases List.mem_cons.mp (IndexedLinks.head_member h post) with he | hp
        · exact List.mem_cons.mpr (Or.inl he)
        · exact List.mem_cons_of_mem h (List.mem_append_right _ (List.mem_cons_of_mem v hp))

theorem append_frame (state : State κ) (xs other : List κ) (otherHead : Option κ) (v : κ)
    (hm : Model state xs) (ho : Model ⟨state.heap,otherHead⟩ other)
    (hd : ∀ a ∈ xs, a ∉ other) (hv : v ∉ other) :
    Model ⟨(run (append v) state).2.1.heap,otherHead⟩ other := by
  cases xs with
  | nil =>
    rw [append_empty_run state v hm]
    apply model_congr ⟨state.heap,otherHead⟩ ⟨singletonHeap state.heap v,otherHead⟩ other ho rfl
    · intro a ha
      have hav : a ≠ v := fun he => hv (he ▸ ha)
      simp [singletonHeap,setField,write,hav]
    · intro a ha
      have hav : a ≠ v := fun he => hv (he ▸ ha)
      simp [singletonHeap,setField,write,hav]
  | cons h tail =>
    have hp := (head_links state h tail hm).1
    have hf (a : κ) (ha : a ∈ other) :
        (appendHeap state.heap h v).next a = state.heap.next a ∧
          (appendHeap state.heap h v).prev a = state.heap.prev a :=
      append_frame_fields state.heap h v (IndexedLinks.last h tail) a hp
        (fun he => hv (he ▸ ha))
        (fun he => hd _ (IndexedLinks.last_member h tail) (he ▸ ha))
        (fun he => hd h (by simp) (he ▸ ha))
    rw [append_nonempty_run state h v hm.1]
    exact model_congr ⟨state.heap,otherHead⟩ _ other ho rfl
      (fun a ha => (hf a ha).1) (fun a ha => (hf a ha).2)

theorem erase_heap_cases (state : State κ) (h v : κ) (hh : state.head = some h) :
    (run (erase v) state).2.1.heap = clearHeap state.heap v ∨
      (run (erase v) state).2.1.heap = clearHeap (spliceHeap state.heap v) v := by
  by_cases hs : state.heap.next h = some h
  · exact Or.inl (by rw [erase_singleton_run state h v hh hs])
  · by_cases he : h = v
    · subst h
      exact Or.inr (by rw [erase_head_run state v hh hs])
    · exact Or.inr (by rw [erase_other_run state h v hh hs he])

theorem erase_frame (state : State κ) (pre post other : List κ) (otherHead : Option κ) (v : κ)
    (hm : Model state (pre ++ v :: post)) (ho : Model ⟨state.heap,otherHead⟩ other)
    (hd : ∀ a ∈ pre ++ v :: post, a ∉ other) :
    Model ⟨(run (erase v) state).2.1.heap,otherHead⟩ other := by
  have hv : v ∈ pre ++ v :: post := by simp
  obtain ⟨p,q,hp,hq,hprev,hnext⟩ := links_members state (pre ++ v :: post) v hm hv
  obtain ⟨h,hh⟩ : ∃ h, state.head = some h := by
    cases pre with
    | nil => exact ⟨v,hm.1⟩
    | cons h pre => exact ⟨h,hm.1⟩
  have hf (a : κ) (ha : a ∈ other) :
      (run (erase v) state).2.1.heap.next a = state.heap.next a ∧
        (run (erase v) state).2.1.heap.prev a = state.heap.prev a := by
    have hav : a ≠ v := fun he => hd v hv (he ▸ ha)
    have hap : a ≠ p := fun he => hd p hp (he ▸ ha)
    have haq : a ≠ q := fun he => hd q hq (he ▸ ha)
    rcases erase_heap_cases state h v hh with he | he
    · rw [he]
      simp [clearHeap,setField,write,hav]
    · rw [he]
      exact erase_frame_fields state.heap v p q a hprev hnext hav hap haq
  exact model_congr ⟨state.heap,otherHead⟩ _ other ho rfl
    (fun a ha => (hf a ha).1) (fun a ha => (hf a ha).2)

theorem append_untouched (state : State κ) (xs : List κ) (v a : κ)
    (hm : Model state xs) (ha : a ∉ xs) (hav : a ≠ v) :
    (run (append v) state).2.1.heap.next a = state.heap.next a ∧
      (run (append v) state).2.1.heap.prev a = state.heap.prev a := by
  cases xs with
  | nil =>
    rw [append_empty_run state v hm]
    simp [singletonHeap,setField,write,hav]
  | cons h tail =>
    have hp := (head_links state h tail hm).1
    rw [append_nonempty_run state h v hm.1]
    exact append_frame_fields state.heap h v (IndexedLinks.last h tail) a hp hav
      (fun he => ha (he.symm ▸ IndexedLinks.last_member h tail))
      (fun he => ha (List.mem_cons.mpr (Or.inl he)))

end DynamicLexBFS.CircularFrame
