module
public import PositionStore

@[expose] public section

/-! Bounded traversal follows actual next fields and stops at the sentinel.
The representation proves the exact returned list and its selected charge;
the fuel is a scalar bound, not a precomputed traversal of the output. -/
namespace DynamicLexBFS.LinkedRead
variable {κ : Type} [DecidableEq κ]

def read (next : κ → κ) (stop : κ) : Nat → κ → List κ × Nat
  | 0, _ => ([],0)
  | fuel+1, start =>
    let found := next start
    if found = stop then ([],1) else
      let rest := read next stop fuel found
      (found :: rest.1,rest.2+2)

theorem read_path (next : κ → κ) (stop start : κ) (xs : List κ) (fuel : Nat)
    (hp : IndexedLinks.Path next start xs stop) (hn : stop ∉ xs) (hf : xs.length < fuel) :
    (read next stop fuel start).1 = xs ∧ (read next stop fuel start).2 = 2*xs.length+1 := by
  induction xs generalizing start fuel with
  | nil =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have he : next start = stop := hp
      simp [read,he]
  | cons v vs ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hv : v ≠ stop := fun he => hn (by simp [he])
      have ht : stop ∉ vs := fun hm => hn (List.mem_cons_of_mem _ hm)
      have hsmall : vs.length < fuel := by simp only [List.length_cons] at hf; omega
      have hc := ih v fuel hp.2 ht hsmall
      have he : next start = v := hp.1
      simp only [read,he,ite_eq_right hv]
      refine ⟨congrArg (List.cons v) hc.1,?_⟩
      simp only [List.length_cons]
      omega

theorem read_rep (heap : IndexedLinks.Heap κ) (sentinel : κ) (xs : List κ) (fuel : Nat)
    (hr : IndexedLinks.Rep heap sentinel xs) (hf : xs.length < fuel) :
    (read heap.next sentinel fuel sentinel).1 = xs ∧
      (read heap.next sentinel fuel sentinel).2 = 2*xs.length+1 :=
  read_path heap.next sentinel sentinel xs fuel hr.2.1 (List.nodup_cons.mp hr.1).1 hf

theorem read_after (heap : IndexedLinks.Heap κ) (sentinel v : κ) (pre post : List κ) (fuel : Nat)
    (hr : IndexedLinks.Rep heap sentinel (pre ++ v :: post)) (hf : post.length < fuel) :
    (read heap.next sentinel fuel v).1 = post ∧
      (read heap.next sentinel fuel v).2 = 2*post.length+1 := by
  have hp := (IndexedLinks.path_at heap.next sentinel sentinel v pre post hr.2.1).2
  have hn : sentinel ∉ post := fun hm => (List.nodup_cons.mp hr.1).1 (by simp [hm])
  exact read_path heap.next sentinel v post fuel hp hn hf

end DynamicLexBFS.LinkedRead
