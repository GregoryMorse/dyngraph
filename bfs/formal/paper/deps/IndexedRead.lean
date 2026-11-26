module
public import IndexedCells

@[expose] public section

/-! Reading actual member links. Fuel bounds malformed traversals; the
correctness theorem derives the output from the represented links. -/
namespace DynamicLexBFS.IndexedRead
variable {α : Type}

def walk (next : Sum Nat α → Sum Nat α) (sent : Nat) :
    Nat → Sum Nat α → Option (List α) × Nat
  | 0,.inl c => (if c = sent then some [] else none,1)
  | 0,.inr _ => (none,1)
  | _fuel+1,.inl c => (if c = sent then some [] else none,1)
  | fuel+1,.inr v =>
      let tail := walk next sent fuel (next (.inr v))
      (tail.1.map (v :: ·),tail.2+3)

theorem walk_correct_cost (next : Sum Nat α → Sum Nat α) (sent : Nat)
    (xs : List α) (start : Sum Nat α) (fuel : Nat)
    (hp : IndexedLinks.Path next start (xs.map Sum.inr) (.inl sent))
    (hf : xs.length ≤ fuel) :
    (walk next sent fuel (next start)).1 = some xs ∧
      (walk next sent fuel (next start)).2 ≤ 3*xs.length+1 := by
  induction xs generalizing start fuel with
  | nil =>
    have he : next start = .inl sent := hp
    cases fuel <;> simp [walk,he]
  | cons v vs ih =>
    cases fuel with
    | zero => simp only [List.length_cons] at hf; omega
    | succ fuel =>
      have hs : next start = .inr v := hp.1
      have ht := ih (.inr v) fuel hp.2 (by simp only [List.length_cons] at hf; omega)
      refine ⟨?_,?_⟩
      · simp only [walk,hs,ht.1,Option.map_some]
      · simp only [walk,hs,List.length_cons]
        have hb := ht.2
        omega

def read (heap : IndexedLinks.Heap (Sum Nat α)) (sent fuel : Nat) :
    Option (List α) × Nat :=
  let out := walk heap.next sent fuel (heap.next (.inl sent))
  (out.1,out.2+1)

theorem read_correct_cost (heap : IndexedLinks.Heap (Sum Nat α))
    (sent fuel : Nat) (xs : List α)
    (hr : IndexedLinks.Rep heap (.inl sent) (xs.map Sum.inr))
    (hf : xs.length ≤ fuel) :
    (read heap sent fuel).1 = some xs ∧
      (read heap sent fuel).2 ≤ 3*xs.length+2 := by
  have h := walk_correct_cost heap.next sent xs (.inl sent) fuel hr.2.1 hf
  exact ⟨h.1,by change _+1 ≤ _; omega⟩

end DynamicLexBFS.IndexedRead
