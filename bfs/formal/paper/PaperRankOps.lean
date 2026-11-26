module
public import RankStore

@[expose] public section

/-! S01.model / S03.maintenance: necessary dependencies of LEX:extra:cache
and LEX:thm:complexity. Fixed rank-array loops in a pointer/array RAM. A cell
contains a two-word optional handle. Lists are read through a cursor; no bulk
write or arbitrary callback is a primitive. Heap maps specify in-place memory,
and the result's charges are logical observers, not runtime counters. -/
namespace DynamicLexBFS.PaperRankOps
variable {α : Type}

structure Result (α : Type) where
  cells : RankStore.Store α
  selected : Nat
  words : Nat

/-- Positive one-based cursor; the final cursor may be capacity+1. -/
def Fits (capacity start count : Nat) : Prop :=
  0 < start ∧ start + count ≤ capacity + 1

/-- Four exit operations; sixteen per nonempty list iteration include the
tag test, two cursor loads, pair addressing/writes, increment, moves and control. -/
def writeLoop : RankStore.Store α → Nat → List α → Result α
  | cells, _, [] => ⟨cells,0,4⟩
  | cells, time, v :: vs =>
    let out := writeLoop (RankStore.put cells time (some v)) (time+1) vs
    ⟨out.cells,out.selected+2,out.words+16⟩

/-- Twelve per nonzero-count iteration pay the count test/decrement, pair
addressing/null writes, index increment, moves and control. -/
def clearLoop : RankStore.Store α → Nat → Nat → Result α
  | cells, _, 0 => ⟨cells,0,4⟩
  | cells, time, count+1 =>
    let out := clearLoop (RankStore.put cells time none) (time+1) count
    ⟨out.cells,out.selected+2,out.words+12⟩

def legacy (out : Result α) : RankStore.Store α × Nat := (out.cells,out.selected)

/-- Four setup moves/control operations for each loop call. -/
def write (cells : RankStore.Store α) (time : Nat) (xs : List α) : Result α :=
  let out := writeLoop cells time xs
  ⟨out.cells,out.selected,out.words+4⟩

def clear (cells : RankStore.Store α) (time count : Nat) : Result α :=
  let out := clearLoop cells time count
  ⟨out.cells,out.selected,out.words+4⟩

def replace (cells : RankStore.Store α) (T oldEnd : Nat) (xs : List α) : Result α :=
  let erased := clear cells (T+1) (oldEnd-T)
  let written := write erased.cells (T+1) xs
  ⟨written.cells,erased.selected+written.selected+2,erased.words+written.words+8⟩

/-- Bounded array execution rules, with scalar/control work paid in every
iteration. The index premise is discharged below from input lengths. -/
inductive WriteRuns (capacity : Nat) : RankStore.Store α → Nat → List α → Result α → Prop where
  | nil (cells time) : WriteRuns capacity cells time [] ⟨cells,0,4⟩
  | cons (cells time v vs out) (index : 0 < time ∧ time ≤ capacity)
      (tail : WriteRuns capacity (RankStore.put cells time (some v)) (time+1) vs out) :
      WriteRuns capacity cells time (v :: vs) ⟨out.cells,out.selected+2,out.words+16⟩

inductive ClearRuns (capacity : Nat) : RankStore.Store α → Nat → Nat → Result α → Prop where
  | zero (cells time) : ClearRuns capacity cells time 0 ⟨cells,0,4⟩
  | succ (cells time count out) (index : 0 < time ∧ time ≤ capacity)
      (tail : ClearRuns capacity (RankStore.put cells time none) (time+1) count out) :
      ClearRuns capacity cells time (count+1) ⟨out.cells,out.selected+2,out.words+12⟩

inductive ReplaceRuns (capacity : Nat) (cells : RankStore.Store α)
    (T oldEnd : Nat) (xs : List α) (out : Result α) : Prop where
  | intro (erased written : Result α)
      (clear : ClearRuns capacity cells (T+1) (oldEnd-T) erased)
      (write : WriteRuns capacity erased.cells (T+1) xs written)
      (result : out = ⟨written.cells,erased.selected+written.selected+2,erased.words+written.words+16⟩) :
      ReplaceRuns capacity cells T oldEnd xs out

theorem write_loop_runs (capacity : Nat) (cells : RankStore.Store α) (time : Nat)
    (xs : List α) (hf : Fits capacity time xs.length) :
    WriteRuns capacity cells time xs (writeLoop cells time xs) := by
  induction xs generalizing cells time with
  | nil => exact .nil cells time
  | cons v vs ih =>
    have hi : 0 < time ∧ time ≤ capacity := by
      simp only [Fits,List.length_cons] at hf
      omega
    have ht : Fits capacity (time+1) vs.length := by
      simp only [Fits,List.length_cons] at hf ⊢
      omega
    exact .cons cells time v vs _ hi (ih _ _ ht)

theorem clear_loop_runs (capacity : Nat) (cells : RankStore.Store α) (time count : Nat)
    (hf : Fits capacity time count) : ClearRuns capacity cells time count (clearLoop cells time count) := by
  induction count generalizing cells time with
  | zero => exact .zero cells time
  | succ count ih =>
    have hi : 0 < time ∧ time ≤ capacity := by dsimp only [Fits] at hf; omega
    have ht : Fits capacity (time+1) count := by dsimp only [Fits] at hf ⊢; omega
    exact .succ cells time count _ hi (ih _ _ ht)

theorem write_runs_eq (capacity : Nat) (cells : RankStore.Store α) (time : Nat)
    (xs : List α) (out : Result α) (h : WriteRuns capacity cells time xs out) :
    writeLoop cells time xs = out := by
  induction h with
  | nil => rfl
  | cons cells time v vs out index tail ih => simp only [writeLoop,ih]

theorem clear_runs_eq (capacity : Nat) (cells : RankStore.Store α) (time count : Nat)
    (out : Result α) (h : ClearRuns capacity cells time count out) : clearLoop cells time count = out := by
  induction h with
  | zero => rfl
  | succ cells time count out index tail ih => simp only [clearLoop,ih]

theorem write_loop_refines (cells : RankStore.Store α) (time : Nat) (xs : List α) :
    legacy (writeLoop cells time xs) = RankStore.writeFrom cells time xs := by
  induction xs generalizing cells time with
  | nil => rfl
  | cons v vs ih =>
    have hs := congrArg Prod.fst (ih (RankStore.put cells time (some v)) (time+1))
    have hc := congrArg Prod.snd (ih (RankStore.put cells time (some v)) (time+1))
    dsimp only [legacy] at hs hc
    simp only [writeLoop,legacy,RankStore.writeFrom,hs,hc]

theorem clear_loop_refines (cells : RankStore.Store α) (time count : Nat) :
    legacy (clearLoop cells time count) = RankStore.clearFrom cells time count := by
  induction count generalizing cells time with
  | zero => rfl
  | succ count ih =>
    have hs := congrArg Prod.fst (ih (RankStore.put cells time none) (time+1))
    have hc := congrArg Prod.snd (ih (RankStore.put cells time none) (time+1))
    dsimp only [legacy] at hs hc
    simp only [clearLoop,legacy,RankStore.clearFrom,hs,hc]

theorem write_refines (cells : RankStore.Store α) (time : Nat) (xs : List α) :
    legacy (write cells time xs) = RankStore.writeFrom cells time xs :=
  write_loop_refines cells time xs

theorem clear_refines (cells : RankStore.Store α) (time count : Nat) :
    legacy (clear cells time count) = RankStore.clearFrom cells time count :=
  clear_loop_refines cells time count

theorem write_loop_words (cells : RankStore.Store α) (time : Nat) (xs : List α) :
    (writeLoop cells time xs).words = 16*xs.length+4 := by
  induction xs generalizing cells time with
  | nil => rfl
  | cons v vs ih => simp only [writeLoop,ih,List.length_cons]; omega

theorem clear_loop_words (cells : RankStore.Store α) (time count : Nat) :
    (clearLoop cells time count).words = 12*count+4 := by
  induction count generalizing cells time with
  | zero => rfl
  | succ count ih => simp only [clearLoop,ih]; omega

theorem write_words (cells : RankStore.Store α) (time : Nat) (xs : List α) :
    (write cells time xs).words = 16*xs.length+8 := by
  simp only [write,write_loop_words]

theorem clear_words (cells : RankStore.Store α) (time count : Nat) :
    (clear cells time count).words = 12*count+8 := by
  simp only [clear,clear_loop_words]

theorem replace_refines (cells : RankStore.Store α) (T oldEnd : Nat) (xs : List α) :
    legacy (replace cells T oldEnd xs) = RankStore.replace cells T oldEnd xs := by
  have hc := clear_refines cells (T+1) (oldEnd-T)
  have hs := congrArg Prod.fst hc
  have hn := congrArg Prod.snd hc
  dsimp only [legacy] at hs hn
  have hw := write_refines (clear cells (T+1) (oldEnd-T)).cells (T+1) xs
  have hws := congrArg Prod.fst hw
  have hwn := congrArg Prod.snd hw
  dsimp only [legacy] at hws hwn
  simp only [replace,legacy,RankStore.replace]
  rw [hws,hwn,hs,hn]

theorem replace_words (cells : RankStore.Store α) (T oldEnd : Nat) (xs : List α) :
    (replace cells T oldEnd xs).words = 12*(oldEnd-T)+16*xs.length+24 := by
  simp only [replace,clear_words,write_words]; omega

theorem replace_runs (capacity : Nat) (cells : RankStore.Store α) (T oldEnd : Nat)
    (xs : List α) (hc : Fits capacity (T+1) (oldEnd-T)) (hw : Fits capacity (T+1) xs.length) :
    ReplaceRuns capacity cells T oldEnd xs (replace cells T oldEnd xs) := by
  refine ⟨clearLoop cells (T+1) (oldEnd-T),
    writeLoop (clearLoop cells (T+1) (oldEnd-T)).cells (T+1) xs,
    clear_loop_runs capacity cells (T+1) (oldEnd-T) hc,
    write_loop_runs capacity _ (T+1) xs hw,?_⟩
  simp only [replace,clear,write]
  congr 1
  omega

theorem replace_correct_words (cells : RankStore.Store α) (pre oldSuffix newSuffix : List α)
    (hm : RankStore.Model cells (pre ++ oldSuffix)) :
    RankStore.Model (replace cells pre.length (pre.length+oldSuffix.length) newSuffix).cells (pre ++ newSuffix) ∧
      (replace cells pre.length (pre.length+oldSuffix.length) newSuffix).words =
        12*oldSuffix.length+16*newSuffix.length+24 ∧
      (replace cells pre.length (pre.length+oldSuffix.length) newSuffix).words ≤
        16*(replace cells pre.length (pre.length+oldSuffix.length) newSuffix).selected := by
  have hr := RankStore.replace_correct_cost cells pre oldSuffix newSuffix hm
  have he := replace_refines cells pre.length (pre.length+oldSuffix.length) newSuffix
  have hs := congrArg Prod.fst he
  have hc := congrArg Prod.snd he
  dsimp only [legacy] at hs hc
  refine ⟨?_,?_,?_⟩
  · rw [hs]
    exact hr.1
  · simp only [replace_words,Nat.add_sub_cancel_left]
  · rw [replace_words,Nat.add_sub_cancel_left,hc,hr.2]
    omega

theorem replace_frame (cells : RankStore.Store α) (T oldEnd : Nat) (xs : List α) (i : Nat)
    (hi : i < T+1 ∨ (T+1+(oldEnd-T) ≤ i ∧ T+1+xs.length ≤ i)) :
    (replace cells T oldEnd xs).cells i = cells i := by
  have hs := congrArg Prod.fst (replace_refines cells T oldEnd xs)
  dsimp only [legacy] at hs
  rw [hs]
  dsimp only [RankStore.replace]
  rw [RankStore.write_frame _ _ _ i (by omega),RankStore.clear_value]
  rw [ite_eq_right (by omega)]

/-- This is the arithmetic required for an actual finite-word interpretation:
all accessed pair offsets, the final cursor and the count fit the word universe.
There is no modulo cast or unproved constant-time arbitrary-Nat arithmetic. -/
theorem scalar_word_bounds (capacity limit start count : Nat)
    (hf : Fits capacity start count) (hw : 2*(capacity+1) ≤ limit) :
    (∀ i < count, 0 < start+i ∧ start+i ≤ capacity ∧ 2*(start+i)+1 < limit) ∧
      start+count < limit ∧ count < limit := by
  dsimp only [Fits] at hf
  refine ⟨?_,?_,?_⟩
  · intro i hi
    omega
  · omega
  · omega

end DynamicLexBFS.PaperRankOps
