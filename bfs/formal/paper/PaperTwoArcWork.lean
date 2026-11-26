module
public import ComponentCut
public import PaperTimeClausesHistory

@[expose] public section

namespace DynamicLexBFS.PaperLocalConsequences
open Completion History PaperGrowingStored PaperRawHistoryModel PaperVerifierMeter
open PaperTimeClausesModel (globalMeasure CallTree)

def twoArcs (ins : Bool) (x y : Nat) : List (Action Nat) :=
  [.arc ins x y,.arc ins y x]

theorem symmetric_edit (E : Nat → Nat → Bool) (ins : Bool) (x y u v : Nat) :
    PaperStoredHistory.finalGraph E (twoArcs ins x y) u v =
      if (u=x ∧ v=y) ∨ (u=y ∧ v=x) then ins else E u v := by
  have edge (F : Nat → Nat → Bool) (a b : Nat) : Dynamic.update ins F a b u v =
      if u=a ∧ v=b then ins else F u v := by
    by_cases h : u=a
    · subst a
      simp [Dynamic.update,Dynamic.changed]
    · simp [Dynamic.update,h]
  change Dynamic.update ins (Dynamic.update ins E x y) y x u v = _
  rw [edge,edge]
  by_cases first : u=x ∧ v=y <;> by_cases second : u=y ∧ v=x <;>
    simp [first,second]

theorem symmetric_after (E : Nat → Nat → Bool) (ins : Bool) (x y : Nat)
    (symmetric : ComponentCut.Symmetric E) :
    ComponentCut.Symmetric (PaperStoredHistory.finalGraph E (twoArcs ins x y)) := by
  intro u v
  rw [symmetric_edit,symmetric_edit,symmetric u v]
  have swap : ((u=x ∧ v=y) ∨ (u=y ∧ v=x)) ↔ ((v=x ∧ u=y) ∨ (v=y ∧ u=x)) := by
    constructor
    · intro hit
      exact hit.elim (fun h => .inr ⟨h.2,h.1⟩) (fun h => .inl ⟨h.2,h.1⟩)
    · intro hit
      exact hit.elim (fun h => .inr ⟨h.2,h.1⟩) (fun h => .inl ⟨h.2,h.1⟩)
  simp only [swap]

theorem two_arc_mean {width : Nat} (bits r : Nat) (ins : Bool) (x y : Nat)
    (E : Nat → Nat → Bool) (V : List Nat) (start final : State Nat) (cost work : Nat)
    (schedule : Schedule r E V start (twoArcs ins x y) final cost work)
    (old : PaperAffineHash.Seed width → PaperRawEntryProgram.State)
    (calls : CallTree bits r old schedule) :
    let first : Action Nat := .arc ins x y
    let second : Action Nat := .arc ins y x
    PaperAffineHash.mean (fun seed =>
      units (PaperRawHistoryProgram.run bits r seed (twoArcs ins x y) (old seed))) ≤
      (13835058055282163712*(globalMeasure first E V+
        globalMeasure second (nextGraph E first) (nextUniverse V first))+192)*PaperAffineHash.samples width := by
  let first : Action Nat := .arc ins x y
  let second : Action Nat := .arc ins y x
  let enter := fun seed => PaperRawEntryProgram.step bits r first seed (old seed)
  let leave := fun seed => PaperRawEntryProgram.step bits r second seed (enter seed).value
  have pay : (fun seed => units (PaperRawHistoryProgram.run bits r seed (twoArcs ins x y) (old seed))) =
      fun seed => units (enter seed)+units (leave seed)+192 := by
    funext seed
    change units (enter seed)+(units (leave seed)+64+64)+64=_
    omega
  change PaperAffineHash.mean _ ≤ _
  rw [pay,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant,
    Nat.mul_comm (PaperAffineHash.samples width) 192]
  have bound₁ : PaperAffineHash.mean (fun seed => units (enter seed)) ≤
      13835058055282163712*globalMeasure first E V*PaperAffineHash.samples width := by
    cases schedule with
    | cons model root unique support next tail => exact calls.2.1
  have bound₂ : PaperAffineHash.mean (fun seed => units (leave seed)) ≤
      13835058055282163712*globalMeasure second (nextGraph E first) (nextUniverse V first)*
        PaperAffineHash.samples width := by
    cases schedule with
    | cons model root unique support next tail =>
      cases tail with
      | cons model' root' unique' support' next' last => exact calls.2.2.2.1
  apply Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add bound₁ bound₂) _)
  rw [←Nat.add_mul,←Nat.add_mul,←Nat.mul_add] <;> exact Nat.le_refl _

end DynamicLexBFS.PaperLocalConsequences
