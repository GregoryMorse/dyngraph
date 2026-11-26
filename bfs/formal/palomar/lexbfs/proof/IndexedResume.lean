module
public import IndexedCost
public import FringeInput

@[expose] public section

/-! Seed and run the indexed continuation in one executable pipeline.
Correctness and the remaining-vertex/adjacency charge refer to that SAME
definition. This stage does not record the mutable history certificate or
update the auxiliary BFS/position stores, and does not model allocation. -/
namespace DynamicLexBFS.IndexedResume
open History Completion IndexedMachine
variable {α : Type} [DecidableEq α]

def resume (succ pred : α → List α) (r : α) (fuel : Nat)
    (Q : List (List α)) (visited : α → Bool) : IndexedCompletion.Result α :=
  let initialized := start Q visited
  let result := IndexedCompletion.finish succ pred r fuel initialized.1
  ⟨result.suffix,result.machine,initialized.2 + result.charge⟩

theorem resume_correct_cost (E : α → α → Bool) (succ pred : α → List α) (r : α)
    (V seen : List α) (t fuel : Nat) (h : Tree α) (Q : List (List α)) (visited : α → Bool)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : Ready E r V seen h) (hQ : Q = fringe h) (hs : IndexedReach.Seen visited seen)
    (hfuel : (remaining V seen).length ≤ fuel) :
    let out := resume succ pred r fuel Q visited
    Execution.Valid E r seen t out.suffix h ∧
    Ready E r V (seen ++ out.suffix) (run E t out.suffix h) ∧
    Terminal E r (seen ++ out.suffix) (run E t out.suffix h) ∧
    (∀ w, Reachable E r w ↔ w ∈ seen ++ out.suffix) ∧
    Model out.machine (seen ++ out.suffix) (run E t out.suffix h) ∧
    out.charge ≤ 40 * IndexedCost.mass (fun v => (succ v).length) (remaining V seen) +
      2 * IndexedCost.mass (fun v => (pred v).length) (remaining V seen) +
      41 * (remaining V seen).length + 6 := by
  have hi := start_correct_cost Q visited seen h hQ hr.members hs
  have hc := IndexedCompletion.finish_correct E succ pred r V seen t fuel h (start Q visited).1
    hsucc hsn hpred hclosed hr hi.1 hfuel
  have ht := IndexedCost.finish_linear_charge E succ pred r V seen t fuel h (start Q visited).1
    hsucc hsn hpred hr hi.1
  have hlen : Q.flatten.length = (remaining V seen).length := by
    rw [hQ]
    exact (FringeInput.ready_fringe_vertices E r V seen h hr).length_eq
  simp only [resume]
  refine ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2,?_⟩
  have hseed := hi.2
  rw [hlen] at hseed
  omega

/-- Complete a legal nonempty prefix from any equivalent repaired history.
The suffix is computed by the indexed program, and its implicit recorded
history is fresh-equivalent. No runtime claim for materializing that
history or the concatenated full order is included here. -/
theorem complete_prefix_correct_cost (E : α → α → Bool) (succ pred : α → List α) (r : α)
    (V pre : List α) (h : Tree α) (Q : List (List α)) (visited : α → Bool)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hclosed : Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) (hne : pre ≠ [])
    (hv : Execution.Valid E r [] 1 pre (Size.initial r V))
    (he : Equiv h (run E 1 pre (Size.initial r V)))
    (hQ : Q = fringe h) (hs : IndexedReach.Seen visited pre) :
    let out := resume succ pred r V.length Q visited
    RootedOrder E r V (pre ++ out.suffix) ∧
    Terminal E r (pre ++ out.suffix) (run E (1 + pre.length) out.suffix h) ∧
    Equiv (run E (1 + pre.length) out.suffix h) (run E 1 (pre ++ out.suffix) (Size.initial r V)) ∧
    Model out.machine (pre ++ out.suffix) (run E (1 + pre.length) out.suffix h) ∧
    out.charge ≤ 40 * IndexedCost.mass (fun v => (succ v).length) (remaining V pre) +
      2 * IndexedCost.mass (fun v => (pred v).length) (remaining V pre) +
      41 * (remaining V pre).length + 6 := by
  let out := resume succ pred r V.length Q visited
  have hready := ready_equiv E r V pre h _ (ready_prefix E r V pre hr hn hne hv) he
  have hc := resume_correct_cost E succ pred r V pre (1 + pre.length) V.length h Q visited
    hsucc hsn hpred hclosed hready hQ hs (List.length_filter_le _ V)
  have hvalid := (Execution.valid_equiv E r pre (1 + pre.length) out.suffix he).mp hc.1
  refine ⟨⟨?_,hc.2.1.unique,hc.2.2.2.1,?_⟩,hc.2.2.1,?_,hc.2.2.2.2.1,hc.2.2.2.2.2⟩
  · have hp := prefix_root E r V pre hne hv
    cases pre with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => exact hp
  · exact (valid_append E r [] pre out.suffix 1 _).mpr ⟨hv,by simpa using hvalid⟩
  · rw [run_append]
    exact run_equiv E (1 + pre.length) out.suffix he

end DynamicLexBFS.IndexedResume
