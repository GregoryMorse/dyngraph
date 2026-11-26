module
public import CellUpdate
public import PrefixVisited

@[expose] public section

/-! Connect the indexed continuation to the computed corrected fringe and
the old position index. The charge returned here covers seeding and indexed
continuation only. The existing corrected-cell construction still computes
scanning metadata views; its work is not included in this stage charge.
Recorded history in the conclusion is a specification, not mutable output. -/
namespace DynamicLexBFS.IndexedUpdate
open History Completion
variable {α : Type} [DecidableEq α]

def update (ins : Bool) (r x y : α) (fuel T : Nat) (oldSuffix : List α)
    (stored : Tree α) (position : α → Option Nat) (succ pred : α → List α) :
    IndexedCompletion.Result α :=
  IndexedResume.resume succ pred r fuel
    (CellUpdate.correctedCells ins x y T oldSuffix stored)
    (PrefixVisited.prefixFlag position T)

theorem prefix_index_seen (position : α → Option Nat) (pre : List α) (x : α)
    (oldSuffix : List α) (hp : PrefixVisited.Positions position (pre ++ x :: oldSuffix))
    (hn : (pre ++ x :: oldSuffix).Nodup) :
    IndexedReach.Seen (PrefixVisited.prefixFlag position (pre.length+1)) (pre ++ [x]) := by
  have h := PrefixVisited.prefix_seen position (pre ++ x :: oldSuffix) (pre.length+1) hp hn
  have ht : (pre ++ x :: oldSuffix).take (pre.length+1) = pre ++ [x] := by
    rw [List.take_append]
    simp [List.take_of_length_le (Nat.le_succ pre.length)]
  rw [ht] at h
  exact h

/-- The actual computed indexed suffix is a complete legal continuation
of the retained prefix after the arc edit. Correctness and the selected
seeding/continuation charge concern the same executable result. -/
theorem update_correct_cost (ins : Bool) (E : α → α → Bool) (r x y : α)
    (V pre oldSuffix : List α) (stored : Tree α) (position : α → Option Nat)
    (succ pred : α → List α) (hr : r ∈ V) (hn : V.Nodup)
    (hclosed : Closed (Dynamic.update ins E x y) V) (ha : E x y = !ins)
    (ho : RootedOrder E r V (pre ++ x :: oldSuffix))
    (hh : Equiv stored (run E 1 (pre ++ x :: oldSuffix) (Size.initial r V)))
    (hp : PrefixVisited.Positions position (pre ++ x :: oldSuffix))
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E x y v w = true)
    (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E x y p v = true) :
    let out := update ins r x y V.length (pre.length+1) oldSuffix stored position succ pred
    let Enew := Dynamic.update ins E x y
    let kept := pre ++ [x]
    let repaired := Dynamic.amend ins x y (pre.length+1) (cut (pre.length+1) stored)
    RootedOrder Enew r V (kept ++ out.suffix) ∧
    Terminal Enew r (kept ++ out.suffix) (run Enew (1+kept.length) out.suffix repaired) ∧
    Equiv (run Enew (1+kept.length) out.suffix repaired)
      (run Enew 1 (kept ++ out.suffix) (Size.initial r V)) ∧
    IndexedMachine.Model out.machine (kept ++ out.suffix)
      (run Enew (1+kept.length) out.suffix repaired) ∧
    out.charge ≤ 40 * IndexedCost.mass (fun v => (succ v).length) (remaining V kept) +
      2 * IndexedCost.mass (fun v => (pred v).length) (remaining V kept) +
      41 * (remaining V kept).length + 6 := by
  have hx : x ∉ pre := by
    intro hmem
    have hd := List.nodup_append.mp ho.2.1
    exact hd.2.2 x hmem x (by simp) rfl
  have hv : Execution.Valid E r [] 1 (pre ++ [x]) (Size.initial r V) :=
    ((valid_append E r [] (pre ++ [x]) oldSuffix 1 _).mp
      (by simpa only [List.append_assoc, List.singleton_append] using ho.2.2.2)).1
  have hnew := Execution.valid_through_tail ins E r x y pre [] 1 (Size.initial r V)
    hx (by simp) hv
  have he := CellUpdate.corrected_equiv_prefix ins E r x y V pre oldSuffix stored hr hn hx ha hh
  have hQ := CellUpdate.corrected_cells_eq ins E r x y V pre oldSuffix stored hr hn ho.2.2.2 hh
  have hs := prefix_index_seen position pre x oldSuffix hp ho.2.1
  exact IndexedResume.complete_prefix_correct_cost (Dynamic.update ins E x y) succ pred r V
    (pre ++ [x]) _ _ _ hsucc hsn hpred hclosed hr hn (by simp) hnew he hQ hs

end DynamicLexBFS.IndexedUpdate
