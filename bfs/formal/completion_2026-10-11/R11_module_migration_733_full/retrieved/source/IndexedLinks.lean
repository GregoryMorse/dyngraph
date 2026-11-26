module
public import Std

@[expose] public section


/-! Indexed doubly linked lists with a distinguished sentinel. The heap
uses functional stores as the semantics of indexed field access. List
traversals in Path/Rep are specifications, not executable mutations.
The concrete edits below read and write a fixed number of heap fields. -/
namespace DynamicLexBFS.IndexedLinks
variable {κ : Type} [DecidableEq κ]

def write (f : κ → κ) (key value : κ) : κ → κ :=
  fun k => if k = key then value else f k

def Path (f : κ → κ) (start : κ) : List κ → κ → Prop
  | [], stop => f start = stop
  | v :: vs, stop => f start = v ∧ Path f v vs stop

def last (start : κ) : List κ → κ
  | [] => start
  | v :: vs => last v vs

omit [DecidableEq κ] in
theorem last_member (start : κ) (xs : List κ) : last start xs ∈ start :: xs := by
  induction xs generalizing start with
  | nil => simp [last]
  | cons v vs ih => exact List.mem_cons_of_mem start (ih v)

omit [DecidableEq κ] in
theorem last_cons (start v : κ) (xs : List κ) : last start (v :: xs) = last v xs := rfl

omit [DecidableEq κ] in
theorem path_append (f : κ → κ) (start stop : κ) (xs ys : List κ) :
    Path f start (xs ++ ys) stop ↔
      Path f start xs (ys.headD stop) ∧ Path f (last start xs) ys stop := by
  induction xs generalizing start with
  | nil => cases ys <;> simp [Path, last]
  | cons v vs ih => simp [Path, last, ih, and_assoc]

omit [DecidableEq κ] in
theorem path_first (f : κ → κ) (start stop : κ) (xs : List κ)
    (h : Path f start xs stop) : f start = xs.headD stop := by
  cases xs with
  | nil => exact h
  | cons _ _ => exact h.1

omit [DecidableEq κ] in
theorem path_last (f : κ → κ) (start stop : κ) (xs : List κ)
    (h : Path f start xs stop) : f (last start xs) = stop := by
  induction xs generalizing start with
  | nil => exact h
  | cons v vs ih => exact ih v h.2

theorem path_frame (f : κ → κ) (start stop key value : κ) (xs : List κ)
    (h : Path f start xs stop) (hk : key ∉ start :: xs) :
    Path (write f key value) start xs stop := by
  induction xs generalizing start with
  | nil =>
    have hn : start ≠ key := fun he => hk (by simp [he])
    simpa [Path, write, hn] using h
  | cons v vs ih =>
    have hn : key ≠ start ∧ key ∉ v :: vs := by simpa using hk
    refine ⟨?_, ih v h.2 hn.2⟩
    simpa [write, Ne.symm hn.1] using h.1

/-- Replace a path's initial address by a fresh address, writing only that
address's outgoing link. All subsequent nodes are untouched. -/
theorem path_rebase (f : κ → κ) (start fresh stop : κ) (xs : List κ)
    (h : Path f start xs stop) (hf : fresh ∉ xs) :
    Path (write f fresh (f start)) fresh xs stop := by
  cases xs with
  | nil => simpa [Path, write] using h
  | cons v vs =>
    refine ⟨by simpa [write] using h.1, path_frame f v stop fresh (f start) vs h.2 hf⟩

/-- Removing an internal node changes only its predecessor's outgoing
link. Nodup is about the actual path addresses; no output equality is
assumed. The stopping sentinel may equal the initial address. -/
theorem path_remove (f : κ → κ) (start stop v : κ) (pre post : List κ)
    (h : Path f start (pre ++ v :: post) stop)
    (hn : (start :: (pre ++ v :: post)).Nodup) :
    Path (write f (last start pre) (f v)) start (pre ++ post) stop := by
  induction pre generalizing start with
  | nil =>
    exact path_rebase f v start stop post h.2
      (fun hm => (List.nodup_cons.mp hn).1 (by simp [hm]))
  | cons a pre ih =>
    have hh := List.nodup_cons.mp hn
    have hs : start ≠ last a pre := by
      intro he
      have hm := last_member a pre
      have hmem : last a pre ∈ a :: (pre ++ v :: post) := by
        rcases List.mem_cons.mp hm with ha | hp
        · simp [ha]
        · exact List.mem_cons_of_mem a (List.mem_append_left _ hp)
      exact hh.1 (he.symm ▸ hmem)
    refine ⟨?_, ih a h.2 hh.2⟩
    change (if start = last a pre then f v else f start) = a
    rw [ite_eq_right hs]
    exact h.1

structure Heap (κ : Type) where
  next : κ → κ
  prev : κ → κ

def Rep (heap : Heap κ) (sentinel : κ) (xs : List κ) : Prop :=
  (sentinel :: xs).Nodup ∧ Path heap.next sentinel xs sentinel ∧
    Path heap.prev sentinel xs.reverse sentinel

def empty (sentinel : κ) : Heap κ := ⟨fun _ => sentinel, fun _ => sentinel⟩

omit [DecidableEq κ] in
theorem empty_rep (sentinel : κ) : Rep (empty sentinel) sentinel [] := by
  simp [Rep, empty, Path]

omit [DecidableEq κ] in
theorem last_append (start : κ) (xs ys : List κ) :
    last start (xs ++ ys) = last (last start xs) ys := by
  induction xs generalizing start with
  | nil => rfl
  | cons v vs ih => exact ih v

omit [DecidableEq κ] in
theorem last_reverse (start : κ) (xs : List κ) :
    last start xs.reverse = xs.headD start := by
  cases xs with
  | nil => rfl
  | cons v vs => simp [List.reverse_cons, last_append, last]

omit [DecidableEq κ] in
theorem reverse_head (start : κ) (xs : List κ) :
    xs.reverse.headD start = last start xs := by
  simpa using (last_reverse start xs.reverse).symm

omit [DecidableEq κ] in
theorem path_at (f : κ → κ) (start stop v : κ) (pre post : List κ)
    (h : Path f start (pre ++ v :: post) stop) :
    f (last start pre) = v ∧ Path f v post stop :=
  ((path_append f start stop pre (v :: post)).mp h).2

omit [DecidableEq κ] in
theorem links_at (heap : Heap κ) (sentinel v : κ) (pre post : List κ)
    (h : Rep heap sentinel (pre ++ v :: post)) :
    heap.prev v = last sentinel pre ∧ heap.next v = post.headD sentinel := by
  have hr : Path heap.prev sentinel (post.reverse ++ v :: pre.reverse) sentinel := by
    simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using h.2.2
  have hp := path_first heap.prev v sentinel pre.reverse
    (path_at heap.prev sentinel sentinel v post.reverse pre.reverse hr).2
  exact ⟨hp.trans (reverse_head sentinel pre),
    path_first heap.next v sentinel post
      (path_at heap.next sentinel sentinel v pre post h.2.1).2⟩

def unlinkState (heap : Heap κ) (v : κ) : Heap κ :=
  ⟨write heap.next (heap.prev v) (heap.next v),
   write heap.prev (heap.next v) (heap.prev v)⟩

theorem unlink_rep (heap : Heap κ) (sentinel v : κ) (pre post : List κ)
    (h : Rep heap sentinel (pre ++ v :: post)) :
    Rep (unlinkState heap v) sentinel (pre ++ post) := by
  have hl := links_at heap sentinel v pre post h
  have hn : (sentinel :: (post.reverse ++ v :: pre.reverse)).Nodup := by
    have hn : (sentinel :: (pre ++ v :: post).reverse).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ?_⟩
      · simpa only [List.mem_reverse] using (List.nodup_cons.mp h.1).1
      · exact List.pairwise_reverse.mpr
          ((List.nodup_cons.mp h.1).2.imp (fun hn => Ne.symm hn))
    simpa only [List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append] using hn
  have hr : Path heap.prev sentinel (post.reverse ++ v :: pre.reverse) sentinel := by
    simpa [List.reverse_append, List.reverse_cons, List.append_assoc] using h.2.2
  refine ⟨h.1.sublist ((List.sublist_cons_self v post).append_left pre |>.cons_cons sentinel), ?_, ?_⟩
  · simpa only [unlinkState, hl.1] using
      path_remove heap.next sentinel sentinel v pre post h.2.1 h.1
  · have hh := path_remove heap.prev sentinel sentinel v post.reverse pre.reverse hr hn
    simpa only [unlinkState, List.reverse_append, last_reverse, hl.2] using hh

theorem write_comm (f : κ → κ) (a b x y : κ) (hn : a ≠ b) :
    write (write f a x) b y = write (write f b y) a x := by
  funext k
  by_cases ha : k = a
  · subst k
    simp [write, hn]
  · by_cases hb : k = b <;> simp [write, ha, hb, Ne.symm hn]

theorem path_insert (f : κ → κ) (start stop fresh : κ) (pre post : List κ)
    (h : Path f start (pre ++ post) stop)
    (hn : (start :: (pre ++ post)).Nodup)
    (hf : fresh ∉ start :: (pre ++ post)) :
    Path (write (write f (last start pre) fresh) fresh (f (last start pre)))
      start (pre ++ fresh :: post) stop := by
  induction pre generalizing start with
  | nil =>
    have hs : start ≠ fresh := fun he => hf (by simp [he])
    have hfpost : fresh ∉ post := fun hm => hf (List.mem_cons_of_mem _ hm)
    have hspost : start ∉ fresh :: post := by
      simp only [List.mem_cons, not_or]
      exact ⟨hs, (List.nodup_cons.mp hn).1⟩
    change Path (write (write f start fresh) fresh (f start)) start (fresh :: post) stop
    rw [write_comm f start fresh fresh (f start) hs]
    exact ⟨by simp [write], path_frame _ fresh stop start fresh post
      (path_rebase f start fresh stop post h hfpost) hspost⟩
  | cons a pre ih =>
    have hs : start ≠ last a pre := by
      intro he
      have hm := last_member a pre
      have hm' : last a pre ∈ a :: (pre ++ post) := by
        rcases List.mem_cons.mp hm with ha | hm
        · simp [ha]
        · exact List.mem_cons_of_mem a (List.mem_append_left _ hm)
      exact (List.nodup_cons.mp hn).1 (he.symm ▸ hm')
    have hsf : start ≠ fresh := fun he => hf (by simp [he])
    refine ⟨?_, ih a h.2 (List.nodup_cons.mp hn).2
      (fun hm => hf (List.mem_cons_of_mem _ hm))⟩
    change (if start = fresh then f (last a pre) else
      if start = last a pre then fresh else f start) = a
    rw [ite_eq_right hsf, ite_eq_right hs]
    exact h.1

omit [DecidableEq κ] in
theorem links_gap (heap : Heap κ) (sentinel : κ) (pre post : List κ)
    (h : Rep heap sentinel (pre ++ post)) :
    heap.prev (post.headD sentinel) = last sentinel pre ∧
      heap.next (last sentinel pre) = post.headD sentinel := by
  refine ⟨?_, path_last heap.next sentinel (post.headD sentinel) pre
    ((path_append heap.next sentinel sentinel pre post).mp h.2.1).1⟩
  cases post with
  | nil =>
    have hp := path_first heap.prev sentinel sentinel pre.reverse (by simpa using h.2.2)
    exact hp.trans (reverse_head sentinel pre)
  | cons v vs => exact (links_at heap sentinel v pre vs h).1

def insertBeforeState (heap : Heap κ) (pivot fresh : κ) : Heap κ :=
  let p := heap.prev pivot
  ⟨write (write heap.next p fresh) fresh pivot,
   write (write heap.prev pivot fresh) fresh p⟩

theorem insert_rep (heap : Heap κ) (sentinel fresh : κ) (pre post : List κ)
    (h : Rep heap sentinel (pre ++ post))
    (hf : fresh ∉ sentinel :: (pre ++ post)) :
    Rep (insertBeforeState heap (post.headD sentinel) fresh) sentinel
      (pre ++ fresh :: post) := by
  have hl := links_gap heap sentinel pre post h
  have hn : (sentinel :: (post.reverse ++ pre.reverse)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simpa only [← List.reverse_append, List.mem_reverse] using (List.nodup_cons.mp h.1).1
    · rw [← List.reverse_append]
      exact List.pairwise_reverse.mpr ((List.nodup_cons.mp h.1).2.imp (fun hn => Ne.symm hn))
  have hfr : fresh ∉ sentinel :: (post.reverse ++ pre.reverse) := by
    simpa only [← List.reverse_append, List.mem_cons, List.mem_reverse] using hf
  have hr : Path heap.prev sentinel (post.reverse ++ pre.reverse) sentinel := by
    simpa only [List.reverse_append] using h.2.2
  refine ⟨?_, ?_, ?_⟩
  · have hh := h.1
    simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons,
      not_or] at hh hf ⊢
    refine ⟨⟨hh.1.1, Ne.symm hf.1, hh.1.2⟩, hh.2.1,
      ⟨hf.2.2, hh.2.2.1⟩, ?_⟩
    intro a ha b hb he
    rcases hb with hb | hb
    · exact hf.2.1 ((he.trans hb) ▸ ha)
    · exact hh.2.2.2 a ha b hb he
  · simpa only [insertBeforeState, hl.1, hl.2] using
      path_insert heap.next sentinel sentinel fresh pre post h.2.1 h.1 hf
  · have hp := path_insert heap.prev sentinel sentinel fresh post.reverse pre.reverse hr hn hfr
    simpa only [insertBeforeState, List.reverse_append, List.reverse_cons,
      List.append_assoc, List.singleton_append, last_reverse, hl.1] using hp

theorem unlink_frame (heap : Heap κ) (v sentinel : κ) (xs : List κ)
    (h : Rep heap sentinel xs)
    (hp : heap.prev v ∉ sentinel :: xs) (hn : heap.next v ∉ sentinel :: xs) :
    Rep (unlinkState heap v) sentinel xs := by
  refine ⟨h.1, path_frame _ sentinel sentinel _ _ xs h.2.1 hp, ?_⟩
  exact path_frame _ sentinel sentinel _ _ xs.reverse h.2.2
    (by simpa only [List.mem_cons, List.mem_reverse] using hn)

theorem insert_frame (heap : Heap κ) (pivot fresh sentinel : κ) (xs : List κ)
    (h : Rep heap sentinel xs)
    (hp : heap.prev pivot ∉ sentinel :: xs)
    (hq : pivot ∉ sentinel :: xs) (hf : fresh ∉ sentinel :: xs) :
    Rep (insertBeforeState heap pivot fresh) sentinel xs := by
  refine ⟨h.1, ?_, ?_⟩
  · exact path_frame _ sentinel sentinel fresh pivot xs
      (path_frame _ sentinel sentinel _ fresh xs h.2.1 hp) hf
  · exact path_frame _ sentinel sentinel fresh _ xs.reverse
      (path_frame _ sentinel sentinel pivot fresh xs.reverse h.2.2
        (by simpa only [List.mem_cons, List.mem_reverse] using hq))
      (by simpa only [List.mem_cons, List.mem_reverse] using hf)

inductive Field where
  | next | prev

/-- A field instruction is the abstract indexed read/write primitive.
The represented list never appears in executable code. Allocation and
index implementation costs are separate from these field instructions. -/
inductive Program (κ β : Type) where
  | ret : β → Program κ β
  | read : Field → κ → (κ → Program κ β) → Program κ β
  | set : Field → κ → κ → Program κ β → Program κ β

def readField (heap : Heap κ) : Field → κ → κ
  | .next => heap.next
  | .prev => heap.prev

def setField (heap : Heap κ) : Field → κ → κ → Heap κ
  | .next, key, value => ⟨write heap.next key value, heap.prev⟩
  | .prev, key, value => ⟨heap.next, write heap.prev key value⟩

def run {β : Type} : Program κ β → Heap κ → β × Heap κ × Nat
  | .ret value, heap => (value, heap, 0)
  | .read field key cont, heap =>
    let result := run (cont (readField heap field key)) heap
    (result.1, result.2.1, result.2.2 + 1)
  | .set field key value cont, heap =>
    let result := run cont (setField heap field key value)
    (result.1, result.2.1, result.2.2 + 1)

def unlink (v : κ) : Program κ Unit :=
  .read .prev v fun p => .read .next v fun q =>
    .set .next p q (.set .prev q p (.ret ()))

def insertBefore (pivot fresh : κ) : Program κ Unit :=
  .read .prev pivot fun p =>
    .set .next p fresh (.set .next fresh pivot
      (.set .prev pivot fresh (.set .prev fresh p (.ret ()))))

theorem unlink_run (heap : Heap κ) (v : κ) :
    run (unlink v) heap = ((), unlinkState heap v, 4) := rfl

theorem insert_run (heap : Heap κ) (pivot fresh : κ) :
    run (insertBefore pivot fresh) heap = ((), insertBeforeState heap pivot fresh, 5) := rfl

theorem unlink_correct_cost (heap : Heap κ) (sentinel v : κ) (pre post : List κ)
    (h : Rep heap sentinel (pre ++ v :: post)) :
    Rep (run (unlink v) heap).2.1 sentinel (pre ++ post) ∧
      (run (unlink v) heap).2.2 = 4 := by
  rw [unlink_run]
  exact ⟨unlink_rep heap sentinel v pre post h, rfl⟩

theorem insert_correct_cost (heap : Heap κ) (sentinel fresh : κ) (pre post : List κ)
    (h : Rep heap sentinel (pre ++ post))
    (hf : fresh ∉ sentinel :: (pre ++ post)) :
    Rep (run (insertBefore (post.headD sentinel) fresh) heap).2.1 sentinel
      (pre ++ fresh :: post) ∧
      (run (insertBefore (post.headD sentinel) fresh) heap).2.2 = 5 := by
  rw [insert_run]
  exact ⟨insert_rep heap sentinel fresh pre post h hf, rfl⟩

def bind {β γ : Type} (program : Program κ β) (cont : β → Program κ γ) : Program κ γ :=
  match program with
  | .ret value => cont value
  | .read field key next => .read field key (fun value => bind (next value) cont)
  | .set field key value next => .set field key value (bind next cont)

theorem run_bind {β γ : Type} (program : Program κ β) (cont : β → Program κ γ)
    (heap : Heap κ) :
    run (bind program cont) heap =
      let first := run program heap
      let second := run (cont first.1) first.2.1
      (second.1, second.2.1, first.2.2 + second.2.2) := by
  induction program generalizing heap with
  | ret value => simp [bind, run]
  | read field key next ih => simp [bind, run, ih, Nat.add_assoc, Nat.add_comm]
  | set field key value next ih => simp [bind, run, ih, Nat.add_assoc, Nat.add_comm]

def moveBefore (v pivot : κ) : Program κ Unit :=
  bind (unlink v) (fun _ => insertBefore pivot v)

theorem move_run (heap : Heap κ) (v pivot : κ) :
    run (moveBefore v pivot) heap =
      ((), insertBeforeState (unlinkState heap v) pivot v, 9) := by
  simp only [moveBefore, run_bind, unlink_run, insert_run]

omit [DecidableEq κ] in
theorem head_member (start : κ) (xs : List κ) : xs.headD start ∈ start :: xs := by
  cases xs <;> simp

omit [DecidableEq κ] in
theorem link_members (heap : Heap κ) (sentinel v : κ) (pre post : List κ)
    (h : Rep heap sentinel (pre ++ v :: post)) :
    heap.prev v ∈ sentinel :: (pre ++ v :: post) ∧
      heap.next v ∈ sentinel :: (pre ++ v :: post) := by
  rw [(links_at heap sentinel v pre post h).1, (links_at heap sentinel v pre post h).2]
  constructor
  · have hm := last_member sentinel pre
    simpa only [List.mem_cons, List.mem_append] using
      (show last sentinel pre = sentinel ∨ last sentinel pre ∈ pre ∨
        last sentinel pre ∈ v :: post from
        (List.mem_cons.mp hm).elim Or.inl (fun h => Or.inr (Or.inl h)))
  · rcases List.mem_cons.mp (head_member sentinel post) with he | hm
    · exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm))

/-- Move one actual member between two disjoint represented lists. Both
lists share the same heap. The source may become empty; the target may
have been empty. The instruction count includes both sets of link edits. -/
theorem move_correct_cost (heap : Heap κ) (source target v : κ)
    (pre post dest : List κ)
    (hs : Rep heap source (pre ++ v :: post)) (ht : Rep heap target dest)
    (hd : ∀ a ∈ source :: (pre ++ v :: post), a ∉ target :: dest) :
    Rep (run (moveBefore v target) heap).2.1 source (pre ++ post) ∧
      Rep (run (moveBefore v target) heap).2.1 target (dest ++ [v]) ∧
      (run (moveBefore v target) heap).2.2 = 9 := by
  let cut := unlinkState heap v
  have hm := link_members heap source v pre post hs
  have hc : Rep cut target dest := unlink_frame heap v target dest ht
    (hd _ hm.1) (hd _ hm.2)
  have hvold : v ∈ source :: (pre ++ v :: post) := by simp
  have hvdest : v ∉ target :: dest := hd v hvold
  have hcsrc : Rep cut source (pre ++ post) := unlink_rep heap source v pre post hs
  have hsub : ∀ a ∈ source :: (pre ++ post), a ∈ source :: (pre ++ v :: post) := by
    intro a ha
    simpa only [List.mem_cons, List.mem_append] using
      (show a = source ∨ a ∈ pre ∨ a = v ∨ a ∈ post from by
        rcases List.mem_cons.mp ha with he | hm
        · exact Or.inl he
        · rcases List.mem_append.mp hm with hm | hm
          · exact Or.inr (Or.inl hm)
          · exact Or.inr (Or.inr (Or.inr hm)))
  have hdis : ∀ a ∈ target :: dest, a ∉ source :: (pre ++ post) := by
    intro a ha hb
    exact hd a (hsub a hb) ha
  have hpred : cut.prev target = last target dest := by
    simpa using (links_gap cut target dest [] (by simpa using hc)).1
  have hvs : v ∉ source :: (pre ++ post) := by
    have hn := hs.1
    simp only [List.nodup_cons, List.nodup_append] at hn
    simp only [List.mem_cons, List.mem_append, not_or]
    refine ⟨?_, ?_, hn.2.2.1.1⟩
    · intro he
      exact hn.1 (by simp [← he])
    · intro hv
      exact hn.2.2.2 v hv v (by simp) rfl
  rw [move_run]
  refine ⟨insert_frame cut target v source (pre ++ post) hcsrc ?_ ?_ hvs, ?_, rfl⟩
  · rw [hpred]
    exact hdis _ (last_member target dest)
  · exact hdis target (by simp)
  · simpa using insert_rep cut target v dest [] (by simpa using hc) (by simpa using hvdest)

def initList (sentinel : κ) : Program κ Unit :=
  .set .next sentinel sentinel (.set .prev sentinel sentinel (.ret ()))

theorem initialize_correct_cost (heap : Heap κ) (sentinel : κ) :
    Rep (run (initList sentinel) heap).2.1 sentinel [] ∧
      (run (initList sentinel) heap).2.2 = 2 := by
  simp [initList, run, setField, Rep, Path, write]

theorem initialize_frame (heap : Heap κ) (fresh sentinel : κ) (xs : List κ)
    (h : Rep heap sentinel xs) (hf : fresh ∉ sentinel :: xs) :
    Rep (run (initList fresh) heap).2.1 sentinel xs := by
  refine ⟨h.1, path_frame _ sentinel sentinel fresh fresh xs h.2.1 hf, ?_⟩
  exact path_frame _ sentinel sentinel fresh fresh xs.reverse h.2.2
    (by simpa only [List.mem_cons, List.mem_reverse] using hf)

end DynamicLexBFS.IndexedLinks
