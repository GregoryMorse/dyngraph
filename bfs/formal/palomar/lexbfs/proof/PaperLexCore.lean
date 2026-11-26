module
public import PaperDegrees

@[expose] public section

/-! Paper tasks S01.model, S02.correct and S03.cost.
This interface selects the composed, stored cut/correct/resume procedure.
Its support proof is derived from the old maintained invariant. Fuel and
intermediate correct states are not inputs. The charge below remains the
procedure's selected charge; complete standard-model accounting and its
probabilistic lift are separate obligations, not conclusions of this file. -/
namespace DynamicLexBFS.PaperLexCore
open Completion IndexedCost
variable {α : Type} [DecidableEq α]

abbrev State (α : Type) := CircularLevelCore.State α
abbrev Model := @CircularLevelCore.Model

def initialWork (succ pred : α → List α) (V : List α) : Nat :=
  1 + V.length + mass (fun v => (succ v).length) V + mass (fun v => (pred v).length) V

def suffixWork (succ pred : α → List α) (V pre : List α) (pivot : α) : Nat :=
  let U := remaining V (pre ++ [pivot])
  1 + U.length + mass (fun v => (succ v).length) U + mass (fun v => (pred v).length) U

def create (succ pred : α → List α) (r : α) (V : List α) :=
  CircularLevelCore.create succ pred r V

theorem initialize_correct_charge (E : α → α → Bool) (succ pred : α → List α)
    (r : α) (V : List α)
    (hsucc : ∀ v w, w ∈ succ v ↔ E v w = true) (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ E p v = true) (hc : Closed E V)
    (hr : r ∈ V) (hn : V.Nodup) :
    let out := create succ pred r V
    Model E r V out.suffix out.state ∧ out.charge ≤ 432 * initialWork succ pred V := by
  have h := CircularLevelCore.create_correct_cost E succ pred r V hsucc hsn hpred hc hr hn
  refine ⟨h.1, ?_⟩
  change (CircularLevelCore.create succ pred r V).charge ≤ _
  dsimp only [initialWork]
  omega

theorem model_supported (E : α → α → Bool) (r : α) (V order : List α)
    (state : State α) (hm : Model E r V order state) :
    StoredExecutable.Supported state.base.base.core.machine.base :=
  CircularCore.supported E r V order state.base hm.core

def update (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : State α)
    (hm : Model E r V (pre ++ pivot :: post) state) (succ pred : α → List α) :=
  CircularRawUpdate.update state (model_supported E r V _ state hm) ins pivot y r succ pred

theorem update_same_program (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : State α)
    (hm : Model E r V (pre ++ pivot :: post) state) (succ pred : α → List α) :
    update ins E r pivot y V pre post state hm succ pred =
      CircularRawUpdate.update state (model_supported E r V _ state hm) ins pivot y r succ pred := rfl

theorem update_correct_charge (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : State α)
    (hm : Model E r V (pre ++ pivot :: post) state) (succ pred : α → List α)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot])
    (ha : E pivot y = !ins)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true)
    (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v = true)
    (hc : Closed (Dynamic.update ins E pivot y) V) :
    let out := update ins E r pivot y V pre post state hm succ pred
    Model (Dynamic.update ins E pivot y) r V ((pre ++ [pivot]) ++ out.suffix) out.state ∧
      (CertificateFootprint.allocated out.state.base.base.core.machine.base.certificate).length ≤
        2 * (V.length + Size.arcs (Dynamic.update ins E pivot y) V) + 3 ∧
      out.deleted = post.reverse.filter (fun v => !out.state.base.base.core.machine.visited v) ∧
      out.charge ≤ 1024 * suffixWork succ pred V pre pivot := by
  have h := CircularRawUpdate.update_correct_cost ins E r pivot y V pre post state
    (model_supported E r V _ state hm) succ pred hm hr hn hy hkeep ha hsucc hsn hpred hc
  have hd := PaperDegrees.remaining_weight_le_successor_mass ins E pivot y V pre succ hn hsucc
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  change (CircularRawUpdate.update state (model_supported E r V _ state hm)
    ins pivot y r succ pred).charge ≤ _
  dsimp only [suffixWork]
  have hb := h.2.2.2
  omega

theorem update_rooted (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : State α)
    (hm : Model E r V (pre ++ pivot :: post) state) (succ pred : α → List α)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot])
    (ha : E pivot y = !ins)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true)
    (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v = true)
    (hc : Closed (Dynamic.update ins E pivot y) V) :
    RootedOrder (Dynamic.update ins E pivot y) r V
      ((pre ++ [pivot]) ++ (update ins E r pivot y V pre post state hm succ pred).suffix) := by
  have h := (update_correct_charge ins E r pivot y V pre post state hm succ pred
    hr hn hy hkeep ha hsucc hsn hpred hc).1
  exact h.core.core.core.core.rooted

/-- The non-inert hypotheses themselves absorb the additive constant. This is
still a selected-charge theorem, not a full RAM or expected-time theorem. -/
theorem update_paper_charge (ins : Bool) (E : α → α → Bool) (r pivot y : α)
    (V pre post : List α) (state : State α)
    (hm : Model E r V (pre ++ pivot :: post) state) (succ pred : α → List α)
    (hr : r ∈ V) (hn : V.Nodup) (hy : y ∈ V) (hkeep : y ∉ pre ++ [pivot])
    (ha : E pivot y = !ins)
    (hsucc : ∀ v w, w ∈ succ v ↔ Dynamic.update ins E pivot y v w = true)
    (hsn : ∀ v, (succ v).Nodup)
    (hpred : ∀ v p, p ∈ pred v ↔ Dynamic.update ins E pivot y p v = true)
    (hc : Closed (Dynamic.update ins E pivot y) V) :
    let U := remaining V (pre ++ [pivot])
    (update ins E r pivot y V pre post state hm succ pred).charge ≤
      2048 * (U.length + mass (fun v => (succ v).length) U + mass (fun v => (pred v).length) U) := by
  have hb := (update_correct_charge ins E r pivot y V pre post state hm succ pred
    hr hn hy hkeep ha hsucc hsn hpred hc).2.2.2
  have hp := PaperDegrees.remaining_positive pivot y V pre hy hkeep
  dsimp only [suffixWork] at hb
  dsimp only
  omega

end DynamicLexBFS.PaperLexCore
