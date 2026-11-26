module
public import IndexedDrainBound

@[expose] public section

/-! Seed live cells at their supplied persistent slots, without renumbering
the rows. This permits a later boundary edit to remove or revive a row.
The input partition is emptied by the actual drain before this procedure. -/
namespace DynamicLexBFS.NamedSeed
open IndexedRefinement
variable {α : Type} [DecidableEq α]

def append : List (Nat × List α) → State α → State α × Nat
  | [], state => (state,0)
  | (i,C) :: rest, state =>
    let first := IndexedSeed.appendCell state i C
    let out := append rest first.1
    (out.1,first.2+out.2+1)

def rowCells : List (Nat × List α) → (Nat → List α) → Nat → List α
  | [], cells => cells
  | (i,C) :: rest, cells => rowCells rest (IndexedSeed.appendMany cells i C)

theorem append_correct_cost (rows : List (Nat × List α)) (state : State α)
    (cells : Nat → List α) (order : List Nat) (hm : Valid state cells order)
    (hk : (rows.map Prod.fst).Nodup) (hf : ∀ i ∈ rows.map Prod.fst, i ∉ 0 :: order)
    (hn : (rows.map Prod.snd).flatten.Nodup)
    (ha : ∀ v ∈ (rows.map Prod.snd).flatten, state.members.owner v = none)
    (hne : ∀ row ∈ rows, row.2 ≠ []) :
    Valid (append rows state).1 (rowCells rows cells) (order ++ rows.map Prod.fst) ∧
      (order ++ rows.map Prod.fst).map (rowCells rows cells) = order.map cells ++ rows.map Prod.snd ∧
      (append rows state).2 = 7 * (rows.map Prod.snd).flatten.length + 6 * rows.length := by
  induction rows generalizing state cells order with
  | nil => simpa [append,rowCells] using hm
  | cons row rest ih =>
    rcases row with ⟨i,C⟩
    have hkeys := List.nodup_cons.mp hk
    have hmembers := List.nodup_append.mp hn
    have hfirst := IndexedSeed.append_cell_correct_cost state cells order i C hm
      (hf i (by simp)) hmembers.1 (fun v hv => ha v (List.mem_append_left _ hv)) (hne (i,C) (by simp))
    have hfresh : ∀ j ∈ rest.map Prod.fst, j ∉ 0 :: (order ++ [i]) := by
      intro j hj hbad
      have hold := hf j (List.mem_cons_of_mem _ hj)
      have hji : j ≠ i := fun he => hkeys.1 (he ▸ hj)
      rcases List.mem_cons.mp hbad with hz | ho
      · exact hold (List.mem_cons.mpr (Or.inl hz))
      · rcases List.mem_append.mp ho with ho | hi
        · exact hold (List.mem_cons_of_mem _ ho)
        · exact hji (List.mem_singleton.mp hi)
    have howners : ∀ v ∈ (rest.map Prod.snd).flatten,
        (IndexedSeed.appendCell state i C).1.members.owner v = none := by
      intro v hv
      have hnot : v ∉ C := fun h => hmembers.2.2 v h v hv rfl
      change (IndexedSeed.insertMany i C state.members).1.owner v = none
      rw [IndexedSeed.insert_many_owner_frame state.members i C v hnot]
      exact ha v (List.mem_append_right _ hv)
    have hrest := ih (IndexedSeed.appendCell state i C).1 (IndexedSeed.appendMany cells i C)
      (order ++ [i]) hfirst.1 hkeys.2 hfresh hmembers.2.1 howners
      (fun row hr => hne row (List.mem_cons_of_mem _ hr))
    refine ⟨?_,?_,?_⟩
    · simpa only [append,rowCells,List.map_cons,List.append_assoc,List.singleton_append] using hrest.1
    · have h := hrest.2.1
      rw [hfirst.2.1] at h
      simpa only [rowCells,List.map_cons,List.append_assoc,List.singleton_append] using h
    · simp only [append,hfirst.2.2,hrest.2.2,List.map_cons,List.flatten_cons,List.length_append,List.length_cons]
      omega

end DynamicLexBFS.NamedSeed
