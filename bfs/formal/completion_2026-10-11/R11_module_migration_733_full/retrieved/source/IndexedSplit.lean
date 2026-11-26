module
public import IndexedLinks
public import Partition

@[expose] public section


/-! A batch of actual indexed member moves. The source and destination
share one heap. The list erase/filter functions below are ghost
specifications: the program only traverses its supplied hit sequence and
executes indexed link instructions. Grouping neighbors by their owning
cells and maintaining the outer cell list are separate obligations. -/
namespace DynamicLexBFS.IndexedSplit
open IndexedLinks
variable {κ : Type} [DecidableEq κ]

def transfer (target : κ) : List κ → Program κ Unit
  | [] => .ret ()
  | v :: vs => bind (moveBefore v target) (fun _ => transfer target vs)

def removeHits : List κ → List κ → List κ
  | xs, [] => xs
  | xs, v :: vs => removeHits (xs.erase v) vs

theorem remove_hits_filter (xs hits : List κ) (hn : xs.Nodup) :
    removeHits xs hits = xs.filter (fun v => !hits.contains v) := by
  induction hits generalizing xs with
  | nil =>
    simp only [removeHits, List.contains_nil, Bool.not_false]
    exact (List.filter_eq_self.mpr (by intro _ _; rfl)).symm
  | cons v vs ih =>
    rw [removeHits, ih _ (List.Nodup.erase v hn), hn.erase_eq_filter v,
      List.filter_filter]
    apply List.filter_congr
    intro a _
    by_cases ha : a = v <;> by_cases hv : a ∈ vs <;> simp [ha, hv]

theorem transfer_charge (target : κ) (hits : List κ) (heap : Heap κ) :
    (run (transfer target hits) heap).2.2 = 9 * hits.length := by
  induction hits generalizing heap with
  | nil => rfl
  | cons v vs ih =>
    simp only [transfer, run_bind, move_run, ih, List.length_cons]
    omega

omit [DecidableEq κ] in
theorem member_split (v : κ) (xs : List κ) (hv : v ∈ xs) :
    ∃ pre post, xs = pre ++ v :: post := by
  induction xs with
  | nil => simp at hv
  | cons a xs ih =>
    rcases List.mem_cons.mp hv with he | hv
    · exact ⟨[], xs, by simp [he]⟩
    · obtain ⟨pre, post, he⟩ := ih hv
      exact ⟨a :: pre, post, by simp [he]⟩

theorem transfer_rep (heap : Heap κ) (source target : κ) (xs dest hits : List κ)
    (hs : Rep heap source xs) (ht : Rep heap target dest)
    (hd : ∀ a ∈ source :: xs, a ∉ target :: dest)
    (hh : hits.Nodup) (hm : ∀ v ∈ hits, v ∈ xs) :
    Rep (run (transfer target hits) heap).2.1 source (removeHits xs hits) ∧
      Rep (run (transfer target hits) heap).2.1 target (dest ++ hits) := by
  induction hits generalizing heap xs dest with
  | nil => simpa only [transfer, run, removeHits, List.append_nil] using And.intro hs ht
  | cons v vs ih =>
    have hv := hm v (by simp)
    obtain ⟨pre, post, he⟩ := member_split v xs hv
    have hn := (List.nodup_cons.mp hs.1).2
    have hvpre : v ∉ pre := by
      have hnv : (pre ++ v :: post).Nodup := he ▸ hn
      intro hvp
      exact (List.nodup_append.mp hnv).2.2 v hvp v (by simp) rfl
    have herase : xs.erase v = pre ++ post := by
      rw [he, List.erase_append_right _ hvpre, List.erase_cons_head]
    have hc := move_correct_cost heap source target v pre post dest (he ▸ hs) ht (he ▸ hd)
    have hsrc : Rep (run (moveBefore v target) heap).2.1 source (xs.erase v) := by
      rw [herase]; exact hc.1
    have hsub : ∀ a ∈ source :: xs.erase v, a ∈ source :: xs := by
      intro a ha
      rcases List.mem_cons.mp ha with he | ha
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons_of_mem _ (List.mem_of_mem_erase ha)
    have hnv : v ∉ source :: xs.erase v := by
      simp only [List.mem_cons, not_or]
      exact ⟨fun he => (List.nodup_cons.mp hs.1).1 (he ▸ hv), hn.not_mem_erase⟩
    have hd' : ∀ a ∈ source :: xs.erase v, a ∉ target :: (dest ++ [v]) := by
      intro a ha hb
      rcases List.mem_cons.mp hb with he | hb
      · exact hd a (hsub a ha) (List.mem_cons.mpr (Or.inl he))
      · rcases List.mem_append.mp hb with hb | hb
        · exact hd a (hsub a ha) (List.mem_cons_of_mem _ hb)
        · have he : a = v := by simpa using hb
          exact hnv (he ▸ ha)
    have htail : ∀ a ∈ vs, a ∈ xs.erase v := by
      intro a ha
      apply hn.mem_erase_iff.mpr
      exact ⟨fun he => (List.nodup_cons.mp hh).1 (he ▸ ha), hm a (by simp [ha])⟩
    have hi := ih _ _ (dest ++ [v]) hsrc hc.2.1 hd' (List.nodup_cons.mp hh).2 htail
    simpa only [transfer, run_bind, removeHits, List.append_assoc,
      List.singleton_append] using hi

theorem split_correct_cost (heap : Heap κ) (source target : κ) (xs hits : List κ)
    (A : κ → Bool) (hs : Rep heap source xs) (ht : Rep heap target [])
    (hd : ∀ a ∈ source :: xs, a ∉ [target]) (hh : hits.Nodup)
    (hm : ∀ v, v ∈ hits ↔ v ∈ xs ∧ A v = true) :
    Rep (run (transfer target hits) heap).2.1 source (xs.filter (fun v => !A v)) ∧
      Rep (run (transfer target hits) heap).2.1 target hits ∧
      hits.Perm (xs.filter A) ∧
      (run (transfer target hits) heap).2.2 = 9 * hits.length := by
  have hn := (List.nodup_cons.mp hs.1).2
  have hr := transfer_rep heap source target xs [] hits hs ht hd hh
    (fun v hv => (hm v).mp hv |>.1)
  have hf : removeHits xs hits = xs.filter (fun v => !A v) := by
    rw [remove_hits_filter xs hits hn]
    apply List.filter_congr
    intro v hv
    have he : hits.contains v = A v := by
      cases hA : A v with
      | false =>
        apply Bool.eq_false_iff.mpr
        intro hh
        exact Bool.noConfusion (hA.symm.trans ((hm v).mp (List.contains_iff_mem.mp hh)).2)
      | true => exact List.contains_iff_mem.mpr ((hm v).mpr ⟨hv, hA⟩)
    rw [he]
  rw [hf] at hr
  refine ⟨hr.1, by simpa using hr.2, ?_, transfer_charge target hits heap⟩
  apply (List.perm_ext_iff_of_nodup hh (hn.filter A)).mpr
  intro v
  simpa only [List.mem_filter] using hm v

inductive Cellwise : List (List κ) → List (List κ) → Prop
  | nil : Cellwise [] []
  | cons {C D Q S} : C.Perm D → Cellwise Q S → Cellwise (C :: Q) (D :: S)

omit [DecidableEq κ] in
theorem cellwise_append {Q S Q' S' : List (List κ)}
    (h : Cellwise Q S) (h' : Cellwise Q' S') : Cellwise (Q ++ Q') (S ++ S') := by
  induction h with
  | nil => exact h'
  | cons hp _ ih => exact .cons hp ih

omit [DecidableEq κ] in
theorem nonempty_perm (xs ys : List κ) (hp : xs.Perm ys) :
    Cellwise (Partition.nonempty xs) (Partition.nonempty ys) := by
  by_cases hx : xs = []
  · subst xs
    have hy : ys = [] := hp.symm.eq_nil
    simp only [hy, Partition.nonempty]
    exact .nil
  · have hy : ys ≠ [] := fun he => hx ((he ▸ hp).eq_nil)
    simp only [Partition.nonempty, ite_eq_right hx, ite_eq_right hy]
    exact .cons hp .nil

omit [DecidableEq κ] in
theorem partition_output (xs hits : List κ) (A : κ → Bool)
    (hp : hits.Perm (xs.filter A)) :
    Cellwise
      (Partition.nonempty hits ++ Partition.nonempty (xs.filter (fun v => !A v)))
      (Partition.splitCell A xs) :=
  cellwise_append (nonempty_perm _ _ hp) (nonempty_perm _ _ (.refl _))

omit [DecidableEq κ] in
theorem cellwise_front (xs ys : List (List κ)) (v : κ)
    (he : Cellwise xs ys) :
    Partition.Front v xs ↔ Partition.Front v ys := by
  cases he with
  | nil => rfl
  | cons hp _ => simpa [Partition.Front] using hp.mem_iff (a := v)

end DynamicLexBFS.IndexedSplit
