module
public import FringeExact

@[expose] public section

/-! A stored-access fringe program with no tree traversal. Function stores
denote dictionary primitives, not the runtime of Lean closures. The parent
view and leaf handles are inputs; construction and update of these stores
remain separate representation obligations. The program returns its groups
and a deterministic primitive charge. It has no ghost fresh-node lists. -/
namespace DynamicLexBFS.FringeProgram
open History Size CertificateIndex Fringe FringeInput FringeExact
variable {α : Type}

structure Walk where
  answer : Nat
  memo : MemoWalk.Memo
  cost : Nat

def walk (F : MemoWalk.Forest) (x : Nat) (memo : MemoWalk.Memo) : Walk :=
  if _hp : F.later x then
    match memo x with
    | some y => ⟨y,memo,2⟩
    | none =>
      let out := walk F (F.parent x) memo
      ⟨out.answer,MemoWalk.put out.memo x out.answer,out.cost+4⟩
  else ⟨x,memo,1⟩
termination_by F.height x
decreasing_by exact F.decreases x _hp

theorem walk_refines (F : MemoWalk.Forest) (x : Nat) (memo : MemoWalk.Memo) :
    (walk F x memo).answer = (MemoWalk.walk F x memo).answer ∧
    (walk F x memo).memo = (MemoWalk.walk F x memo).memo ∧
    (walk F x memo).cost ≤ 4*(MemoWalk.walk F x memo).visits := by
  induction hx : F.height x using Nat.strongRecOn generalizing x memo with
  | ind n ih =>
    rw [walk,MemoWalk.walk]
    split
    · rename_i hp
      cases hm : memo x with
      | some y => simp
      | none =>
        have hh := ih (F.height (F.parent x)) (by have := F.decreases x hp; omega)
          (F.parent x) memo rfl
        simp only
        refine ⟨hh.1,?_,?_⟩
        · rw [hh.1,hh.2.1]
        · omega
    · simp

structure Batch where
  answers : List Nat
  memo : MemoWalk.Memo
  cost : Nat

def batch (F : MemoWalk.Forest) : List Nat → MemoWalk.Memo → Batch
  | [], memo => ⟨[],memo,0⟩
  | x::xs, memo =>
    let a := walk F x memo
    let b := batch F xs a.memo
    ⟨a.answer::b.answers,b.memo,a.cost+b.cost⟩

theorem batch_refines (F : MemoWalk.Forest) (xs : List Nat) (memo : MemoWalk.Memo) :
    (batch F xs memo).answers = (MemoWalk.batch F xs memo).answers ∧
    (batch F xs memo).memo = (MemoWalk.batch F xs memo).memo ∧
    (batch F xs memo).cost ≤ 4*(MemoWalk.batch F xs memo).visits := by
  induction xs generalizing memo with
  | nil => simp [batch,MemoWalk.batch]
  | cons x xs ih =>
    have hw := walk_refines F x memo
    have hb := ih (walk F x memo).memo
    rw [hw.2.1] at hb
    simp only [batch,MemoWalk.batch]
    rw [hw.1,hw.2.1]
    exact ⟨by rw [hb.1],hb.2.1,by omega⟩

structure Accum (α : Type) where
  state : FringeGrouping.State α
  cost : Nat

def accumulate : List (α × Nat) → FringeGrouping.State α → Accum α
  | [], s => ⟨s,0⟩
  | z::zs, s =>
    let out := accumulate zs (FringeGrouping.add s z)
    ⟨out.state,(if s.seen z.2 then 5 else 6)+out.cost⟩

theorem accumulate_refines (xs : List (α × Nat)) (s : FringeGrouping.State α) :
    (accumulate xs s).state = FringeGrouping.accumulate xs s ∧
    (accumulate xs s).cost = FringeGrouping.additionCost xs s := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons z zs ih =>
    have hh := ih (FringeGrouping.add s z)
    simp only [accumulate,FringeGrouping.accumulate,FringeGrouping.additionCost]
    exact ⟨hh.1,by rw [hh.2]⟩

structure Result (α : Type) where
  cells : List (Nat × List α)
  charge : Nat

/-- Charges parent/time/cache reads and cache writes during walks, the
grouping dictionary/list primitives, key and bucket reversals, output
headers, and three linear passes for extracting and pairing input fields.
Scalar control and allocation overhead have constant-factor costs in the
abstract representation. Expected dictionary time is not a Lean theorem. -/
def reconstruct (F : MemoWalk.Forest) (input : List (α × Nat)) : Result α :=
  let b := batch F (input.map Prod.snd) (fun _ => none)
  let xs := List.zip (input.map Prod.fst) b.answers
  let a := accumulate xs FringeGrouping.empty
  let cells := a.state.keys.reverse.map (fun k => (k,(a.state.bucket k).reverse))
  ⟨cells,b.cost+a.cost+2*cells.length+(cells.map (fun c => c.2.length)).sum+3*input.length⟩

theorem reconstruct_refines (h : Tree α) (T : Nat) (input : List (α × Nat)) :
    (reconstruct (forest h T) input).cells = FringeGrouping.groups (FringeGrouping.labels T h input) := by
  have hb := (batch_refines (forest h T) (input.map Prod.snd) (fun _ => none)).1
  simp only [reconstruct,hb]
  rw [(accumulate_refines _ _).1]
  rfl

theorem reconstruct_bound (h : Tree α) (T : Nat) (input : List (α × Nat)) :
    (reconstruct (forest h T) input).charge ≤ 16*input.length+8*EventCharge.laterEvents T h := by
  have hb := batch_refines (forest h T) (input.map Prod.snd) (fun _ => none)
  have hw := (certificate_walk_bound h T (input.map Prod.snd)).2
  have hg := FringeGrouping.grouping_cost_bound (FringeGrouping.labels T h input)
  have hl : (FringeGrouping.labels T h input).length = input.length := by
    rw [FringeGrouping.labels_correct,List.length_map]
  rw [hl] at hg
  have hc := reconstruct_refines h T input
  change (batch (forest h T) (input.map Prod.snd) (fun _ => none)).cost +
    (accumulate (List.zip (input.map Prod.fst)
      (batch (forest h T) (input.map Prod.snd) (fun _ => none)).answers) FringeGrouping.empty).cost +
    2*(reconstruct (forest h T) input).cells.length +
    ((reconstruct (forest h T) input).cells.map (fun c => c.2.length)).sum + 3*input.length ≤ _
  rw [hb.1,(accumulate_refines _ _).2,hc]
  change (batch (forest h T) (input.map Prod.snd) (fun _ => none)).cost +
    FringeGrouping.additionCost (FringeGrouping.labels T h input) FringeGrouping.empty +
    2*(FringeGrouping.groups (FringeGrouping.labels T h input)).length +
    ((FringeGrouping.groups (FringeGrouping.labels T h input)).map (fun c => c.2.length)).sum +
    3*input.length ≤ _
  simp only [List.length_map] at hw
  unfold FringeGrouping.groupingCost at hg
  omega

/-- Correctness and the deterministic charge concern this same stored-
access procedure. Legal recording supplies the input order and parent
invariants. Efficient maintenance of the two stores is not asserted here. -/
theorem recorded_correct_cost [DecidableEq α] (E : α → α → Bool) (r : α)
    (V pre suffix : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 (pre++suffix) (initial r V))
    (he : Equiv stored (run E 1 (pre++suffix) (initial r V))) :
    let input := attach stored (suffix ++ (fringe stored).flatten)
    let out := reconstruct (forest stored pre.length) input
    out.cells.map Prod.snd = fringe (cut pre.length stored) ∧
    out.charge ≤ 16*input.length+8*EventCharge.laterEvents pre.length stored := by
  dsimp only
  refine ⟨?_,reconstruct_bound stored pre.length _⟩
  rw [reconstruct_refines]
  exact stored_fringe_exact E r V pre suffix stored hr hn hv he

end DynamicLexBFS.FringeProgram
