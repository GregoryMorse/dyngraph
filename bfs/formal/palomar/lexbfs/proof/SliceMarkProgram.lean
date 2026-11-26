module
public import SliceMarkRoot

@[expose] public section

/-! Accumulator traversal for the proved slice marks. The program never
concatenates growing lists or enumerates subtree vertices. Counts record
actual tree inspections and emitted Mark/list-cons pairs; each inspection
uses only a fixed number of field accesses and fixed-size result records.
The root replacement adds one inspection and at most one emitted pair.
This is a structural operation count, not a Python latency measurement. -/
namespace DynamicLexBFS.SliceMarkProgram
open History SliceMarks SliceMarkRoot
variable {α : Type}

structure Result (α : Type) where
  items : List (Mark α)
  visits : Nat
  emitted : Nat

def collect : Tree α → List (Mark α) → Result α
  | .cell _, tail => ⟨tail,1,0⟩
  | self@(.done v t), tail => ⟨⟨v,t,self⟩ :: tail,1,1⟩
  | self@(.branch (.pop v) t _ _ r), tail =>
      let out := collect r tail
      ⟨⟨v,t,self⟩ :: out.items,1+out.visits,1+out.emitted⟩
  | .branch .root _ _ l r, tail | .branch (.hit _) _ _ l r, tail =>
      let right := collect r tail
      let left := collect l right.items
      ⟨left.items,1+right.visits+left.visits,right.emitted+left.emitted⟩

def program (r : α) (h : Tree α) : Result α :=
  let out := collect h []
  ⟨normalize r h out.items, out.visits+1,
    out.emitted + if out.items.isEmpty then 0 else 1⟩

theorem collect_items (h : Tree α) (tail : List (Mark α)) :
    (collect h tail).items = marks h ++ tail := by
  induction h generalizing tail with
  | cell C => rfl
  | done v t => rfl
  | branch k t cache l r ihl ihr =>
    cases k <;> simp [collect, marks, ihl, ihr, List.append_assoc]

theorem collect_counts (h : Tree α) (tail : List (Mark α)) :
    (collect h tail).visits ≤ Size.nodes h ∧
      (collect h tail).emitted ≤ (collect h tail).visits := by
  induction h generalizing tail with
  | cell C => simp [collect, Size.nodes]
  | done v t => simp [collect, Size.nodes]
  | branch k t cache l r ihl ihr =>
    have hr := ihr tail
    have hl := ihl (collect r tail).items
    cases k <;> simp only [collect, Size.nodes] at * <;> omega

theorem collect_emitted (h : Tree α) (tail : List (Mark α)) :
    (collect h tail).emitted = (marks h).length := by
  induction h generalizing tail with
  | cell C => rfl
  | done v t => rfl
  | branch k t cache l r ihl ihr =>
    cases k <;> simp [collect, marks, ihl, ihr, Nat.add_comm]

theorem program_items (r : α) (h : Tree α) :
    (program r h).items = normalized r h := by
  simp only [program, collect_items, List.append_nil, normalized]

theorem program_counts (r : α) (h : Tree α) :
    (program r h).visits ≤ Size.nodes h + 1 ∧
      (program r h).emitted ≤ Size.nodes h + 1 := by
  have hc := collect_counts h []
  simp only [program]
  split <;> omega

theorem program_order [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : Completion.RootedOrder E r V order)
    (he : Equiv stored (run E 1 order (Size.initial r V))) :
    ((program r stored).items.map Mark.vertex = order) ∧
      ((program r stored).items.map Mark.vertex).Nodup ∧
      (program r stored).visits ≤ Size.nodes stored + 1 ∧
      (program r stored).emitted ≤ Size.nodes stored + 1 := by
  have hm := stored_order E r V order stored hr hn ho he
  rw [← program_items r stored] at hm
  exact ⟨hm, hm.symm ▸ ho.2.1, program_counts r stored⟩

theorem program_selected [DecidableEq α] (E : α → α → Bool) (r v : α)
    (V pre post : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hc : Completion.Closed E V)
    (ho : Completion.RootedOrder E r V (pre ++ v :: post))
    (he : Equiv stored (run E 1 (pre ++ v :: post) (Size.initial r V)))
    (m : Mark α) (hm : m ∈ (program r stored).items) (hv : m.vertex = v) :
    m.time = 1 + pre.length ∧
      CertificateIntervals.Segment (CertificateIntervals.project false m.subtree) (pre ++ v :: post) ∧
      ∀ w, w ∈ CertificateIntervals.project false m.subtree ↔ SelectionSlices.Slice E r pre v w := by
  rw [program_items] at hm
  exact SliceMarkRoot.member_correct E r v V pre post stored hr hn hc ho he m hm hv

end DynamicLexBFS.SliceMarkProgram
