module
public import NamedSeed

@[expose] public section

/-! Identify the named seeding program's resulting contents with the
explicit slot/member rows produced by cut restoration or boundary surgery. -/
namespace DynamicLexBFS.NamedSeedContents
open IndexedRefinement
variable {α : Type}

theorem contents_absent (rows : List (Nat × List α)) (c : Nat) (hc : c ∉ rows.map Prod.fst) :
    CutSeeding.contents rows c = [] := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rcases row with ⟨i,C⟩
    have he : c ≠ i := fun h => hc (by simp [h])
    have ht : c ∉ rest.map Prod.fst := fun h => hc (List.mem_cons_of_mem _ h)
    simp only [CutSeeding.contents,ite_eq_right he,ih ht]

theorem row_cells_value (rows : List (Nat × List α)) (cells : Nat → List α)
    (hk : (rows.map Prod.fst).Nodup) (hf : ∀ c ∈ rows.map Prod.fst, cells c = []) (c : Nat) :
    NamedSeed.rowCells rows cells c =
      if c ∈ rows.map Prod.fst then CutSeeding.contents rows c else cells c := by
  induction rows generalizing cells with
  | nil => simp [NamedSeed.rowCells]
  | cons row rest ih =>
    rcases row with ⟨i,C⟩
    have hkeys := List.nodup_cons.mp hk
    have htail : ∀ j ∈ rest.map Prod.fst, IndexedSeed.appendMany cells i C j = [] := by
      intro j hj
      have hji : j ≠ i := fun he => hkeys.1 (he ▸ hj)
      simp [IndexedSeed.appendMany,hji,hf j (List.mem_cons_of_mem _ hj)]
    have h := ih (IndexedSeed.appendMany cells i C) hkeys.2 htail
    by_cases he : c = i
    · subst c
      simpa [NamedSeed.rowCells,CutSeeding.contents,hkeys.1,IndexedSeed.appendMany,hf i (by simp)] using h
    · change NamedSeed.rowCells rest (IndexedSeed.appendMany cells i C) c =
        if c ∈ i :: rest.map Prod.fst then CutSeeding.contents ((i,C) :: rest) c else cells c
      simp only [List.mem_cons,he,false_or,CutSeeding.contents,ite_false]
      simpa only [IndexedSeed.appendMany,ite_eq_right he] using h

theorem row_cells_empty (rows : List (Nat × List α)) (hk : (rows.map Prod.fst).Nodup) :
    NamedSeed.rowCells rows (fun _ => []) = CutSeeding.contents rows := by
  funext c
  rw [row_cells_value rows (fun _ => []) hk (by simp)]
  by_cases hc : c ∈ rows.map Prod.fst
  · simp [hc]
  · simp [hc,contents_absent rows c hc]

theorem seed_correct_cost [DecidableEq α] (rows : List (Nat × List α)) (state : State α)
    (hm : Valid state (fun _ => []) []) (hk : (rows.map Prod.fst).Nodup)
    (hz : ∀ c ∈ rows.map Prod.fst, 0 < c)
    (hn : (rows.map Prod.snd).flatten.Nodup) (hne : ∀ row ∈ rows, row.2 ≠ []) :
    Valid (NamedSeed.append rows state).1 (CutSeeding.contents rows) (rows.map Prod.fst) ∧
      (rows.map Prod.fst).map (CutSeeding.contents rows) = rows.map Prod.snd ∧
      (NamedSeed.append rows state).2 ≤ 13 * (rows.map Prod.snd).flatten.length := by
  have hf : ∀ c ∈ rows.map Prod.fst, c ∉ 0 :: ([] : List Nat) := by
    intro c hc
    have hp := hz c hc
    simp
    omega
  have h := NamedSeed.append_correct_cost rows state (fun _ => []) [] hm hk hf hn
    (fun v _ => IndexedDrainBound.empty_owner state hm v) hne
  rw [row_cells_empty rows hk] at h
  have hnonempty : ∀ C ∈ rows.map Prod.snd, C ≠ [] := by
    intro C hc
    obtain ⟨row,hr,he⟩ := List.mem_map.mp hc
    rw [← he]
    exact hne row hr
  have hcount := IndexedSeed.group_count_le_mass _ hnonempty
  simp only [List.length_map] at hcount
  refine ⟨by simpa using h.1,by simpa using h.2.1,?_⟩
  have hcost := h.2.2
  omega

end DynamicLexBFS.NamedSeedContents
