module
public import LinkedRead

@[expose] public section

/-! Detach the suffix after a known retained vertex with two link writes.
No prefix or suffix traversal is performed. Inactive vertex fields may
remain in the store; later insertion overwrites them before reuse. -/
namespace DynamicLexBFS.LinkedCut
open IndexedLinks
variable {κ : Type} [DecidableEq κ]

theorem truncate_path (next : κ → κ) (start stop v : κ) (pre post : List κ)
    (hp : Path next start (pre ++ v :: post) stop) (hn : (start :: (pre ++ v :: post)).Nodup) :
    Path (write next v stop) start (pre ++ [v]) stop := by
  induction pre generalizing start with
  | nil =>
    have hne : start ≠ v := fun he => (List.nodup_cons.mp hn).1 (by simp [he])
    simp [Path,write,hne,hp.1]
  | cons a pre ih =>
    have hne : start ≠ v := fun he => (List.nodup_cons.mp hn).1 (by simp [he])
    refine ⟨?_,ih a hp.2 (List.nodup_cons.mp hn).2⟩
    simpa [write,hne] using hp.1

def cut (stop v : κ) : Program κ Unit :=
  .set .next v stop (.set .prev stop v (.ret ()))

theorem cut_run (heap : Heap κ) (stop v : κ) :
    run (cut stop v) heap = ((),⟨write heap.next v stop,write heap.prev stop v⟩,2) := rfl

theorem cut_correct_cost (heap : Heap κ) (sentinel v : κ) (pre post : List κ)
    (hr : Rep heap sentinel (pre ++ v :: post)) :
    Rep (run (cut sentinel v) heap).2.1 sentinel (pre ++ [v]) ∧
      (run (cut sentinel v) heap).2.2 = 2 := by
  have hn : (sentinel :: (pre ++ [v])).Nodup := by
    have hh : ((sentinel :: (pre ++ [v])) ++ post).Nodup := by
      simpa only [List.cons_append,List.append_assoc,List.singleton_append,List.nil_append] using hr.1
    exact (List.nodup_append.mp hh).1
  have hf := truncate_path heap.next sentinel sentinel v pre post hr.2.1 hr.1
  have hrev : Path heap.prev sentinel (post.reverse ++ v :: pre.reverse) sentinel := by
    simpa only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] using hr.2.2
  have ht := (path_at heap.prev sentinel sentinel v post.reverse pre.reverse hrev).2
  have hnot : sentinel ∉ v :: pre.reverse := by
    intro hm
    have hall : sentinel ∈ pre ++ v :: post := by
      rcases List.mem_cons.mp hm with he | he
      · simp [he]
      · exact List.mem_append_left _ (List.mem_reverse.mp he)
    exact (List.nodup_cons.mp hr.1).1 hall
  have hframe := path_frame heap.prev v sentinel sentinel v pre.reverse ht hnot
  rw [cut_run]
  refine ⟨⟨hn,hf,?_⟩,rfl⟩
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
  exact ⟨by simp [write],hframe⟩

end DynamicLexBFS.LinkedCut
