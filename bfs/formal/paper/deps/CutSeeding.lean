module
public import CutRebuild

@[expose] public section

/-! The partition built from the held cut groups has exactly the cell
contents established by the node-collapse loop, including empty old slots. -/
namespace DynamicLexBFS.CutSeeding
open CertificateHeap IndexedSeed
variable {α : Type}

def contents : List (Nat × List α) → Nat → List α
  | [], _ => []
  | (i,C) :: rest, c => if c = i then C else contents rest c

theorem contents_complete (rows : List (Nat × List α)) (cells : Nat → List α) (c : Nat)
    (hs : ∀ row ∈ rows, row.2 = cells row.1)
    (hc : cells c ≠ [] → (c,cells c) ∈ rows) : contents rows c = cells c := by
  induction rows with
  | nil =>
    by_cases he : cells c = []
    · exact he.symm
    · have hm := hc he
      simp at hm
  | cons entry rest ih =>
    rcases entry with ⟨i,C⟩
    by_cases he : c = i
    · subst c
      simp only [contents]
      exact hs (i,C) (List.mem_cons_self)
    · simp only [contents,ite_eq_right he]
      apply ih (fun row hr => hs row (List.mem_cons_of_mem _ hr))
      intro hn
      have hm := hc hn
      rcases List.mem_cons.mp hm with hm | hm
      · exact False.elim (he (congrArg Prod.fst hm))
      · exact hm

theorem live_contents (cells : Nat → List α) (shape : Shape α)
    (ha : ∀ c, cells c ≠ [] → c ∈ slots shape) :
    contents (CutContext.liveCells cells shape) = cells := by
  funext c
  exact contents_complete _ cells c
    (fun row hr => (CutContext.live_cell_contents cells shape row hr).1)
    (fun hn => CutContext.live_cell_member cells shape c (ha c hn) hn)

theorem assign_below (Q : List (List α)) (next c : Nat) (hc : c < next) :
    contents (CutContext.assign Q next) c = [] := by
  induction Q generalizing next with
  | nil => rfl
  | cons C Q ih =>
    have he : c ≠ next := by omega
    simpa only [CutContext.assign,contents,ite_eq_right he] using ih (next+1) (by omega)

theorem seed_above (Q : List (List α)) (next : Nat) (cells : Nat → List α)
    (hf : ∀ c, next ≤ c → cells c = []) (c : Nat) :
    seedCells Q next cells c = if c < next then cells c else contents (CutContext.assign Q next) c := by
  induction Q generalizing next cells with
  | nil =>
    by_cases hc : c < next
    · simp [seedCells,hc]
    · simp [seedCells,hc,contents,CutContext.assign,hf c (by omega)]
  | cons C Q ih =>
    have hf' : ∀ d, next+1 ≤ d → appendMany cells next C d = [] := by
      intro d hd
      have he : d ≠ next := by omega
      simp [appendMany,he,hf d (by omega)]
    simp only [seedCells,ih (next+1) (appendMany cells next C) hf',CutContext.assign,contents]
    by_cases hc : c < next
    · have hsucc : c < next+1 := by omega
      have he : c ≠ next := by omega
      simp [hc,hsucc,appendMany,he]
    · by_cases he : c = next
      · subst c
        simp [appendMany,hf next (by omega)]
      · have hsucc : ¬c < next+1 := by omega
        simp [hc,hsucc,he]

theorem seeded_contents (Q : List (List α)) (next : Nat) :
    seedCells Q next (fun _ => []) = contents (CutContext.assign Q next) := by
  funext c
  rw [seed_above Q next (fun _ => []) (by simp)]
  by_cases hc : c < next
  · simp [hc,assign_below Q next c hc]
  · simp [hc]

theorem view_seeded (state : CollapseView.State α) (cells : Nat → List α) (shape : Shape α)
    (Q : List (List α)) (next : Nat) (hm : CollapseView.Model state cells shape)
    (hl : CutContext.liveCells cells shape = CutContext.assign Q next) :
    seedCells Q next (fun _ => []) = cells := by
  rw [seeded_contents,← hl]
  exact live_contents cells shape hm.active

end DynamicLexBFS.CutSeeding
