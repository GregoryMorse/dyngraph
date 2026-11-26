module
public import HistoryLinear

@[expose] public section

/-! Selected vertex/time pairs, recovered solely by traversing recorded
leaves, agree with the actual replay's ordered timestamps. -/
namespace DynamicLexBFS.SelectedStamps
open History HistoryLinear
variable {α : Type}

def stamps : Tree α → List (α × Nat)
  | .cell _ => []
  | .done v t => [(v,t)]
  | .branch _ _ _ l r => stamps l ++ stamps r

theorem pieces_stamps (h : Tree α) : (pieces h).flatMap stamps = stamps h := by
  induction h with
  | cell C => by_cases hc : C = [] <;> simp [pieces, stamps, hc]
  | done v t => rfl
  | branch k t cache l r ihl ihr => simp only [pieces, List.flatMap_append, ihl, ihr, stamps]

theorem serial_stamps (h : Tree α) (ss : List (α × Nat)) (hs : Serial h ss) :
    stamps h = ss := by
  have hselected : (selected ss).flatMap stamps = ss := by
    clear hs
    induction ss with
    | nil => rfl
    | cons z zs ih => simpa [selected, stamps, selected] using congrArg (List.cons z) ih
  have hcells : ∀ cells : List (List α), (cells.map Tree.cell).flatMap stamps = [] := by
    intro cells
    simp [stamps]
  rw [← pieces_stamps h, hs, List.flatMap_append, hselected, hcells, List.append_nil]

theorem stored_stamps [DecidableEq α] (E : α → α → Bool) (r : α)
    (V order : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 order (Size.initial r V))
    (he : Equiv stored (run E 1 order (Size.initial r V))) :
    stamps stored = stamp 1 order :=
  serial_stamps stored (stamp 1 order)
    (serial_equiv stored _ (stamp 1 order) he (recorded_serial E r V order hr hn hv))

end DynamicLexBFS.SelectedStamps
