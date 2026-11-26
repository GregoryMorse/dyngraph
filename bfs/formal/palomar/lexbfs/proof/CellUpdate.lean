module
public import VerifiedUpdate
public import FringeProgram
public import CellCompletion
public import CellBoundary

@[expose] public section

/-! Composition of stored-access fringe reconstruction, cell boundary
correction and cell-list completion. This SAME update is proved equivalent
to the complete correct reference. compile/attach and history materialization
remain scanning specifications in this intermediate definition. There is
no claim of a whole-update complexity bound for this program. -/
namespace DynamicLexBFS.CellUpdate
open History Completion
variable {α : Type} [DecidableEq α]

def reconstructed (stored : Tree α) (T : Nat) (oldSuffix : List α) : FringeProgram.Result α :=
  FringeProgram.reconstruct (CertificateIndex.forest stored T)
    (FringeInput.attach stored (oldSuffix ++ (fringe stored).flatten))

def correctedCells (ins : Bool) (x y : α) (T : Nat)
    (oldSuffix : List α) (stored : Tree α) : List (List α) :=
  (CellBoundary.run ins y (CellBoundary.compile x T (cut T stored))
    ((reconstructed stored T oldSuffix).cells.map Prod.snd)).1

def update (ins : Bool) (E : α → α → Bool) (r x y : α) (V pre oldSuffix : List α)
    (stored : Tree α) (parents : α → Option α) : VerifiedUpdate.State α :=
  let Enew := Dynamic.update ins E x y
  let kept := pre ++ [x]
  let t := pre.length + 1
  let corrected := Dynamic.amend ins x y t (cut t stored)
  let cells := correctedCells ins x y t oldSuffix stored
  let suffix := CellCompletion.finish Enew r V.length kept cells
  ⟨kept ++ suffix, run Enew (t+1) suffix corrected,
    ParentState.scan Enew r suffix (ParentState.seed Enew r y kept parents)⟩

theorem reconstructed_correct_cost (E : α → α → Bool) (r : α)
    (V kept oldSuffix : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 (kept ++ oldSuffix) (Size.initial r V))
    (he : Equiv stored (run E 1 (kept ++ oldSuffix) (Size.initial r V))) :
    let out := reconstructed stored kept.length oldSuffix
    out.cells.map Prod.snd = fringe (cut kept.length stored) ∧
    out.charge ≤ 16 * (oldSuffix ++ (fringe stored).flatten).length +
      8 * EventCharge.laterEvents kept.length stored := by
  have h := FringeProgram.recorded_correct_cost E r V kept oldSuffix stored hr hn hv he
  simpa only [reconstructed, FringeInput.attach, List.length_map] using h

theorem corrected_cells_eq (ins : Bool) (E : α → α → Bool) (r x y : α)
    (V pre oldSuffix : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hv : Execution.Valid E r [] 1 (pre ++ x :: oldSuffix) (Size.initial r V))
    (he : Equiv stored (run E 1 (pre ++ x :: oldSuffix) (Size.initial r V))) :
    correctedCells ins x y (pre.length+1) oldSuffix stored =
      fringe (Dynamic.amend ins x y (pre.length+1) (cut (pre.length+1) stored)) := by
  apply CellBoundary.correction_eq
  have h := (reconstructed_correct_cost E r V (pre ++ [x]) oldSuffix stored hr hn
    (by simpa only [List.append_assoc, List.singleton_append] using hv)
    (by simpa only [List.append_assoc, List.singleton_append] using he)).1
  simpa only [List.length_append, List.length_singleton] using h

theorem corrected_equiv_prefix (ins : Bool) (E : α → α → Bool) (r x y : α)
    (V pre oldSuffix : List α) (stored : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (hx : x ∉ pre) (ha : E x y = !ins)
    (hold : Equiv stored (run E 1 (pre ++ x :: oldSuffix) (Size.initial r V))) :
    Equiv (Dynamic.amend ins x y (pre.length+1) (cut (pre.length+1) stored))
      (run (Dynamic.update ins E x y) 1 (pre ++ [x]) (Size.initial r V)) := by
  let t := pre.length+1
  let base := run E 1 pre (Size.initial r V)
  have hb : Bounded pre.length base := run_bounded E pre 1 pre.length _
    (bounded_mono 0 pre.length (Nat.zero_le _) _ (Size.initial_bounded r V)) (by omega)
  have hm : (vertices base).Nodup :=
    (run_vertices E 1 pre _).symm.nodup (Size.initial_sound r V hr hn).2
  have hcut := recover_prefix t E oldSuffix (History.step E x t base)
    (step_bounded t t (Nat.le_refl _) E x base (bounded_mono _ t (by omega) base hb))
  have hcorrect := (Dynamic.amend_equiv ins x y t hcut).trans
    (Dynamic.corrected_step ins E x y pre.length t (by omega) base hb hm ha)
  have hp := Dynamic.prefix_before_tail ins E x y 1 pre (Size.initial r V) hx
  apply (Dynamic.amend_equiv ins x y t (cut_equiv t hold)).trans
  simpa only [run_append, run, Nat.add_comm 1, hp, base] using hcorrect

/-- Equality of the complete computed state, not only its validity or its
fringe. No new order or correct output is supplied as a premise. -/
theorem update_eq (ins : Bool) (E : α → α → Bool) (r x y : α)
    (V pre oldSuffix : List α) (stored : Tree α) (parents : α → Option α)
    (hr : r ∈ V) (hn : V.Nodup) (ha : E x y = !ins)
    (ho : RootedOrder E r V (pre ++ x :: oldSuffix))
    (hh : Equiv stored (run E 1 (pre ++ x :: oldSuffix) (Size.initial r V))) :
    update ins E r x y V pre oldSuffix stored parents =
      VerifiedUpdate.update ins E r x y V pre stored parents := by
  have hx : x ∉ pre := by
    intro hmem
    have hd := List.nodup_append.mp ho.2.1
    exact hd.2.2 x hmem x (by simp) rfl
  have he := corrected_equiv_prefix ins E r x y V pre oldSuffix stored hr hn hx ha hh
  have hm : (vertices (Dynamic.amend ins x y (pre.length+1)
      (cut (pre.length+1) stored))).Nodup :=
    he.vertices.symm.nodup ((run_vertices (Dynamic.update ins E x y) 1 (pre ++ [x])
      (Size.initial r V)).symm.nodup (Size.initial_sound r V hr hn).2)
  dsimp only [update]
  rw [corrected_cells_eq ins E r x y V pre oldSuffix stored hr hn ho.2.2.2 hh]
  rw [CellCompletion.finish_eq _ r V.length (pre ++ [x]) (pre.length+1+1) _ hm]
  rfl

/-- The stored-access fringe procedure is in this update's correctness
dependency chain, through corrected_cells_eq and the exact completion
refinement. All conclusions concern the same computed State. -/
theorem update_correct (ins : Bool) (E : α → α → Bool) (r x y : α)
    (V pre oldSuffix : List α) (stored : Tree α) (parents : α → Option α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Closed (Dynamic.update ins E x y) V)
    (ha : E x y = !ins)
    (ho : RootedOrder E r V (pre ++ x :: oldSuffix))
    (hh : Equiv stored (run E 1 (pre ++ x :: oldSuffix) (Size.initial r V)))
    (hp : parents = ParentState.first E r (pre ++ x :: oldSuffix)) :
    let result := update ins E r x y V pre oldSuffix stored parents
    let Enew := Dynamic.update ins E x y
    RootedOrder Enew r V result.order ∧
    Equiv result.history (run Enew 1 result.order (Size.initial r V)) ∧
    result.parents = ParentState.first Enew r result.order ∧
    Reachability.ExactReach (Relabel.graph Enew r result.order) result.order.length ∧
    Reachability.RootedReplay (Relabel.graph Enew r result.order) result.order.length ∧
    Order.FourPoint (Relabel.graph Enew r result.order) result.order.length := by
  rw [update_eq ins E r x y V pre oldSuffix stored parents hr hn ha ho hh]
  exact VerifiedUpdate.update_correct ins E r x y V pre oldSuffix stored parents
    hr hn hc ha ho hh hp

end DynamicLexBFS.CellUpdate
