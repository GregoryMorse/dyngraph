module
public import CircularEdits

@[expose] public section

/-! The head/field append program preserves the represented circular row.
The row appears only in the theorem, never in the program or its charge. -/
namespace DynamicLexBFS.CircularAppend
open CircularStore CircularProgram CircularEdits
variable {κ : Type} [DecidableEq κ]

theorem correct_cost (state : State κ) (xs : List κ) (v : κ)
    (hm : Model state xs) (hv : v ∉ xs) :
    Model (run (append v) state).2.1 (xs ++ [v]) ∧
      (run (append v) state).2.2 = if xs = [] then 4 else 6 := by
  cases xs with
  | nil =>
    rw [append_empty_run state v hm]
    simp [Model,singletonHeap,setField,write,lift,IndexedLinks.Rep,IndexedLinks.Path]
  | cons h tail =>
    have hl := head_links state h tail hm
    have hlast : v ≠ IndexedLinks.last h tail := fun he => hv (he.symm ▸ IndexedLinks.last_member h tail)
    have hvh : v ≠ h := fun he => hv (List.mem_cons.mpr (Or.inl he))
    have hi := IndexedLinks.insert_rep (lift state.heap) (some h) (some v) (tail.map some) []
      (by simpa only [List.append_nil] using hm.2)
      (by simpa only [List.append_nil] using some_fresh v h tail hv)
    rw [append_nonempty_run state h v hm.1]
    refine ⟨⟨rfl,?_⟩,by simp⟩
    change IndexedLinks.Rep (lift (appendHeap state.heap h v)) (some h) ((tail ++ [v]).map some)
    rw [lift_append state.heap h v (IndexedLinks.last h tail) hl.1 hvh hlast]
    simpa only [List.headD_nil,List.map_append,List.map_cons,List.map_nil] using hi

theorem nonempty (state : State κ) (xs : List κ) (v : κ)
    (hm : Model state xs) (hv : v ∉ xs) : (run (append v) state).2.1.head ≠ none := by
  have hh := model_head _ _ (correct_cost state xs v hm hv).1
  rw [hh]
  cases xs <;> simp

end DynamicLexBFS.CircularAppend
