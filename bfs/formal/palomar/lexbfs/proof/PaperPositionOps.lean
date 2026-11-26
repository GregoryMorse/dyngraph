module
public import CleanupPositionJoin
public import PaperRankOps

@[expose] public section

/-! S01.model / S03.maintenance, supporting LEX:extra:cache and
LEX:thm:complexity. Fixed cursor loops issue dictionary assignments/erasures.
Scalar/control words are counted separately from dictionary work. Store maps
describe in-place ADT contents; counters are mathematical observations. -/
namespace DynamicLexBFS.PaperPositionOps
variable {α : Type} [DecidableEq α]

structure Result (α : Type) where
  cells : PositionStore.Store α
  selected : Nat
  words : Nat
  sets : Nat
  erases : Nat

def Within (capacity : Nat) (cells : PositionStore.Store α) : Prop :=
  ∀ v time, cells v = some time → 0 < time ∧ time ≤ capacity

def legacy (out : Result α) : PositionStore.Store α × Nat := (out.cells,out.selected)

/-- Sixteen scalar/control words per write iteration, four on exit. The
dictionary assignment itself is a separate request, never a unit-time promise. -/
def writeLoop : PositionStore.Store α → Nat → List α → Result α
  | cells, _, [] => ⟨cells,0,4,0,0⟩
  | cells, time, v :: vs =>
    let out := writeLoop (PositionStore.put cells v (some time)) (time+1) vs
    ⟨out.cells,out.selected+2,out.words+16,out.sets+1,out.erases⟩

/-- Twelve scalar/control words per cursor iteration and one ADT erasure. -/
def clearLoop : PositionStore.Store α → List α → Result α
  | cells, [] => ⟨cells,0,4,0,0⟩
  | cells, v :: vs =>
    let out := clearLoop (PositionStore.put cells v none) vs
    ⟨out.cells,out.selected+2,out.words+12,out.sets,out.erases+1⟩

def write (cells : PositionStore.Store α) (time : Nat) (xs : List α) : Result α :=
  let out := writeLoop cells time xs
  ⟨out.cells,out.selected,out.words+4,out.sets,out.erases⟩

def clear (cells : PositionStore.Store α) (xs : List α) : Result α :=
  let out := clearLoop cells xs
  ⟨out.cells,out.selected,out.words+4,out.sets,out.erases⟩

/-- The actual deferred order: write selected suffix positions, then clear
the emitted dead keys. Eight wrapper words include index arithmetic/setup. -/
def finish (cells : PositionStore.Store α) (T : Nat) (suffix dead : List α) : Result α :=
  let written := write cells (T+1) suffix
  let cleared := clear written.cells dead
  ⟨cleared.cells,written.selected+cleared.selected+2,written.words+cleared.words+8,
    written.sets+cleared.sets,written.erases+cleared.erases⟩

inductive WriteRuns (capacity : Nat) : PositionStore.Store α → Nat → List α → Result α → Prop where
  | nil (cells time) : WriteRuns capacity cells time [] ⟨cells,0,4,0,0⟩
  | cons (cells time v vs out) (rank : 0 < time ∧ time ≤ capacity)
      (tail : WriteRuns capacity (PositionStore.put cells v (some time)) (time+1) vs out) :
      WriteRuns capacity cells time (v :: vs) ⟨out.cells,out.selected+2,out.words+16,out.sets+1,out.erases⟩

inductive ClearRuns : PositionStore.Store α → List α → Result α → Prop where
  | nil (cells) : ClearRuns cells [] ⟨cells,0,4,0,0⟩
  | cons (cells v vs out) (tail : ClearRuns (PositionStore.put cells v none) vs out) :
      ClearRuns cells (v :: vs) ⟨out.cells,out.selected+2,out.words+12,out.sets,out.erases+1⟩

inductive FinishRuns (capacity : Nat) (cells : PositionStore.Store α) (T : Nat)
    (suffix dead : List α) (out : Result α) : Prop where
  | intro (written cleared : Result α)
      (write : WriteRuns capacity cells (T+1) suffix written)
      (clear : ClearRuns written.cells dead cleared)
      (result : out = ⟨cleared.cells,written.selected+cleared.selected+2,
        written.words+cleared.words+16,written.sets+cleared.sets,written.erases+cleared.erases⟩) :
      FinishRuns capacity cells T suffix dead out

theorem write_loop_runs (capacity : Nat) (cells : PositionStore.Store α) (time : Nat)
    (xs : List α) (hf : PaperRankOps.Fits capacity time xs.length) :
    WriteRuns capacity cells time xs (writeLoop cells time xs) := by
  induction xs generalizing cells time with
  | nil => exact .nil cells time
  | cons v vs ih =>
    have hi : 0 < time ∧ time ≤ capacity := by
      simp only [PaperRankOps.Fits,List.length_cons] at hf
      omega
    have ht : PaperRankOps.Fits capacity (time+1) vs.length := by
      simp only [PaperRankOps.Fits,List.length_cons] at hf ⊢
      omega
    exact .cons cells time v vs _ hi (ih _ _ ht)

theorem clear_loop_runs (cells : PositionStore.Store α) (xs : List α) :
    ClearRuns cells xs (clearLoop cells xs) := by
  induction xs generalizing cells with
  | nil => exact .nil cells
  | cons v vs ih => exact .cons cells v vs _ (ih _)

theorem write_runs_eq (capacity : Nat) (cells : PositionStore.Store α) (time : Nat)
    (xs : List α) (out : Result α) (h : WriteRuns capacity cells time xs out) : writeLoop cells time xs = out := by
  induction h with
  | nil => rfl
  | cons cells time v vs out rank tail ih => simp only [writeLoop,ih]

theorem clear_runs_eq (cells : PositionStore.Store α) (xs : List α) (out : Result α)
    (h : ClearRuns cells xs out) : clearLoop cells xs = out := by
  induction h with
  | nil => rfl
  | cons cells v vs out tail ih => simp only [clearLoop,ih]

theorem write_loop_refines (cells : PositionStore.Store α) (time : Nat) (xs : List α) :
    legacy (writeLoop cells time xs) = PositionStore.writeFrom cells time xs := by
  induction xs generalizing cells time with
  | nil => rfl
  | cons v vs ih =>
    have hs := congrArg Prod.fst (ih (PositionStore.put cells v (some time)) (time+1))
    have hc := congrArg Prod.snd (ih (PositionStore.put cells v (some time)) (time+1))
    dsimp only [legacy] at hs hc
    simp only [writeLoop,legacy,PositionStore.writeFrom,hs,hc]

theorem clear_loop_refines (cells : PositionStore.Store α) (xs : List α) :
    legacy (clearLoop cells xs) = PositionStore.clear cells xs := by
  induction xs generalizing cells with
  | nil => rfl
  | cons v vs ih =>
    have hs := congrArg Prod.fst (ih (PositionStore.put cells v none))
    have hc := congrArg Prod.snd (ih (PositionStore.put cells v none))
    dsimp only [legacy] at hs hc
    simp only [clearLoop,legacy,PositionStore.clear,hs,hc]

theorem write_refines (cells : PositionStore.Store α) (time : Nat) (xs : List α) :
    legacy (write cells time xs) = PositionStore.writeFrom cells time xs := write_loop_refines cells time xs

theorem clear_refines (cells : PositionStore.Store α) (xs : List α) :
    legacy (clear cells xs) = PositionStore.clear cells xs := clear_loop_refines cells xs

theorem write_loop_metrics (cells : PositionStore.Store α) (time : Nat) (xs : List α) :
    (writeLoop cells time xs).words = 16*xs.length+4 ∧
      (writeLoop cells time xs).sets = xs.length ∧ (writeLoop cells time xs).erases = 0 := by
  induction xs generalizing cells time with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons v vs ih =>
    have h := ih (PositionStore.put cells v (some time)) (time+1)
    simp only [writeLoop,List.length_cons]
    omega

theorem clear_loop_metrics (cells : PositionStore.Store α) (xs : List α) :
    (clearLoop cells xs).words = 12*xs.length+4 ∧
      (clearLoop cells xs).sets = 0 ∧ (clearLoop cells xs).erases = xs.length := by
  induction xs generalizing cells with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons v vs ih =>
    have h := ih (PositionStore.put cells v none)
    simp only [clearLoop,List.length_cons]
    omega

theorem write_metrics (cells : PositionStore.Store α) (time : Nat) (xs : List α) :
    (write cells time xs).words = 16*xs.length+8 ∧
      (write cells time xs).sets = xs.length ∧ (write cells time xs).erases = 0 := by
  have h := write_loop_metrics cells time xs
  dsimp only [write]
  omega

theorem clear_metrics (cells : PositionStore.Store α) (xs : List α) :
    (clear cells xs).words = 12*xs.length+8 ∧
      (clear cells xs).sets = 0 ∧ (clear cells xs).erases = xs.length := by
  have h := clear_loop_metrics cells xs
  dsimp only [clear]
  omega

theorem finish_refines (cells : PositionStore.Store α) (T : Nat) (suffix dead : List α) :
    legacy (finish cells T suffix dead) = CleanupPositionJoin.finish cells T suffix dead := by
  have hw := write_refines cells (T+1) suffix
  have hs := congrArg Prod.fst hw
  have hn := congrArg Prod.snd hw
  dsimp only [legacy] at hs hn
  have hc := clear_refines (write cells (T+1) suffix).cells dead
  have hcs := congrArg Prod.fst hc
  have hcn := congrArg Prod.snd hc
  dsimp only [legacy] at hcs hcn
  simp only [finish,legacy,CleanupPositionJoin.finish]
  rw [hcs,hcn,hs,hn]

theorem finish_metrics (cells : PositionStore.Store α) (T : Nat) (suffix dead : List α) :
    (finish cells T suffix dead).words = 16*suffix.length+12*dead.length+24 ∧
      (finish cells T suffix dead).sets = suffix.length ∧
      (finish cells T suffix dead).erases = dead.length := by
  have hw := write_metrics cells (T+1) suffix
  have hc := clear_metrics (write cells (T+1) suffix).cells dead
  dsimp only [finish]
  omega

theorem finish_runs (capacity : Nat) (cells : PositionStore.Store α) (T : Nat) (suffix dead : List α)
    (hf : PaperRankOps.Fits capacity (T+1) suffix.length) :
    FinishRuns capacity cells T suffix dead (finish cells T suffix dead) := by
  refine ⟨writeLoop cells (T+1) suffix,clearLoop (writeLoop cells (T+1) suffix).cells dead,
    write_loop_runs capacity cells (T+1) suffix hf,clear_loop_runs _ dead,?_⟩
  simp only [finish,write,clear]
  congr 1
  omega

theorem assign_within (capacity : Nat) (cells : PositionStore.Store α) (v : α) (time : Nat)
    (hc : Within capacity cells) (ht : 0 < time ∧ time ≤ capacity) :
    Within capacity (PositionStore.put cells v (some time)) := by
  intro w value hv
  by_cases he : w = v
  · simp only [PositionStore.put,ite_eq_left he] at hv
    have h := Option.some.inj hv
    omega
  · simp only [PositionStore.put,ite_eq_right he] at hv
    exact hc w value hv

theorem erase_within (capacity : Nat) (cells : PositionStore.Store α) (v : α)
    (hc : Within capacity cells) : Within capacity (PositionStore.put cells v none) := by
  intro w value hv
  by_cases he : w = v
  · simp only [PositionStore.put,ite_eq_left he] at hv
    cases hv
  · simp only [PositionStore.put,ite_eq_right he] at hv
    exact hc w value hv

theorem write_loop_within (capacity : Nat) (cells : PositionStore.Store α) (time : Nat)
    (xs : List α) (hc : Within capacity cells) (hf : PaperRankOps.Fits capacity time xs.length) :
    Within capacity (writeLoop cells time xs).cells := by
  induction xs generalizing cells time with
  | nil => exact hc
  | cons v vs ih =>
    have hi : 0 < time ∧ time ≤ capacity := by
      simp only [PaperRankOps.Fits,List.length_cons] at hf
      omega
    have ht : PaperRankOps.Fits capacity (time+1) vs.length := by
      simp only [PaperRankOps.Fits,List.length_cons] at hf ⊢
      omega
    exact ih _ _ (assign_within capacity cells v time hc hi) ht

theorem clear_loop_within (capacity : Nat) (cells : PositionStore.Store α) (xs : List α)
    (hc : Within capacity cells) : Within capacity (clearLoop cells xs).cells := by
  induction xs generalizing cells with
  | nil => exact hc
  | cons v vs ih => exact ih _ (erase_within capacity cells v hc)

theorem finish_within (capacity : Nat) (cells : PositionStore.Store α) (T : Nat) (suffix dead : List α)
    (hc : Within capacity cells) (hf : PaperRankOps.Fits capacity (T+1) suffix.length) :
    Within capacity (write cells (T+1) suffix).cells ∧ Within capacity (finish cells T suffix dead).cells := by
  have hw := write_loop_within capacity cells (T+1) suffix hc hf
  exact ⟨hw,clear_loop_within capacity _ dead hw⟩

theorem positions_within (capacity : Nat) (cells : PositionStore.Store α) (order : List α)
    (hm : PrefixVisited.Positions cells order) (hl : order.length ≤ capacity) : Within capacity cells := by
  intro v time ht
  by_cases hv : v ∈ order
  · rw [hm v,ite_eq_left hv] at ht
    have hi := List.idxOf_lt_length_iff.mpr hv
    have he := Option.some.inj ht
    omega
  · rw [hm v,ite_eq_right hv] at ht
    cases ht

theorem finish_frame (cells : PositionStore.Store α) (T : Nat) (suffix dead : List α)
    (hn : suffix.Nodup) (v : α) (hs : v ∉ suffix) (hd : v ∉ dead) :
    (finish cells T suffix dead).cells v = cells v := by
  have he := congrArg Prod.fst (finish_refines cells T suffix dead)
  dsimp only [legacy] at he
  rw [he]
  dsimp only [CleanupPositionJoin.finish]
  rw [PositionStore.clear_value,ite_eq_right hd,PositionStore.write_value _ _ suffix hn v,ite_eq_right hs]

omit [DecidableEq α] in
theorem within_word_values (capacity limit : Nat) (cells : PositionStore.Store α)
    (hc : Within capacity cells) (hw : 2*(capacity+1) ≤ limit) :
    ∀ v time, cells v = some time → 0 < time ∧ time < limit := by
  intro v time ht
  have hb := hc v time ht
  omega

end DynamicLexBFS.PaperPositionOps
