module
public import LevelMarkedReturnInDegrees

@[expose] public section

/-! A concrete three-label marked physical-return graph for checking the
printed return-key convention. This is a counterexample witness, not an
all-order evaluator theorem or a finite-prefix correctness substitute. -/
namespace ReducibleFlow.Formal

def levelReturnKeyWitnessArc (a b : Bool) : Prop := a = false ∧ b = true

def levelReturnKeyWitnessRelation : Option Bool → Option Bool → Prop :=
  hubRelation levelReturnKeyWitnessArc (fun b => b = false) (fun _ => True)

def levelReturnKeyWitnessListing : FiniteListing (Option Bool) where
  elements := [none, some false, some true]
  nodup := by simp
  complete := by intro v; cases v with
    | none => simp
    | some b => cases b <;> simp

theorem level_return_key_witness_arc_acyclic : Acyclic levelReturnKeyWitnessArc := by
  intro a b edge path
  rcases edge with ⟨rfl, rfl⟩
  have sink : Sink levelReturnKeyWitnessArc true := by intro v edge; cases edge.1
  have impossible := reach_from_sink_eq sink path
  cases impossible

theorem level_return_key_witness_strong : Strong levelReturnKeyWitnessRelation := by
  have enter : ∀ v, Reach levelReturnKeyWitnessRelation none v := by
    intro v
    cases v with
    | none => exact .refl
    | some b =>
        cases b with
        | false => exact reach_edge rfl
        | true => exact .tail (reach_edge (show levelReturnKeyWitnessRelation none (some false) from rfl)) ⟨rfl, rfl⟩
  have exit : ∀ v, Reach levelReturnKeyWitnessRelation v none := by
    intro v
    cases v with
    | none => exact .refl
    | some b => exact reach_edge True.intro
  exact fun a b => reach_trans (exit a) (enter b)

theorem level_return_key_witness_old_strong :
    Strong (inducedRelation levelReturnKeyWitnessRelation (fun v => v ≠ some true)) := by
  let entry : {v : Option Bool // v ≠ some true} := ⟨none, by simp⟩
  have enter : ∀ v, Reach (inducedRelation levelReturnKeyWitnessRelation (fun v => v ≠ some true)) entry v := by
    rintro ⟨v, different⟩
    cases v with
    | none => exact .refl
    | some b =>
        cases b with
        | false => exact reach_edge rfl
        | true => exact False.elim (different rfl)
  have exit : ∀ v, Reach (inducedRelation levelReturnKeyWitnessRelation (fun v => v ≠ some true)) v entry := by
    rintro ⟨v, different⟩
    cases v with
    | none => exact .refl
    | some b => exact reach_edge True.intro
  exact fun a b => reach_trans (exit a) (enter b)

def levelReturnKeyWitnessRank : Option Bool → Nat
  | none => 2
  | some false => 0
  | some true => 1

theorem level_return_key_witness_mark_hu : HUreducible levelReturnKeyWitnessRelation (some false) := by
  let forward := fun a b => levelReturnKeyWitnessRelation a b ∧ b ≠ some false
  have increasing : ∀ a b, forward a b → levelReturnKeyWitnessRank a < levelReturnKeyWitnessRank b := by
    intro a b edge
    cases a with
    | none =>
        cases b with
        | none => exact False.elim edge.1
        | some b => cases b <;> simp_all [forward, levelReturnKeyWitnessRelation, hubRelation, levelReturnKeyWitnessArc]
    | some a =>
        cases b with
        | none => cases a <;> simp [levelReturnKeyWitnessRank]
        | some b => cases a <;> cases b <;> simp_all [forward, levelReturnKeyWitnessRelation, hubRelation,
            levelReturnKeyWitnessArc, levelReturnKeyWitnessRank]
  have monotone : ∀ a b, Reach forward a b → levelReturnKeyWitnessRank a ≤ levelReturnKeyWitnessRank b := by
    intro a b path
    induction path with
    | refl => exact Nat.le_refl _
    | tail _ edge ih => exact Nat.le_trans ih (Nat.le_of_lt (increasing _ _ edge))
  refine ⟨forward, fun _ _ edge => edge.1, ?_, ?_⟩
  · intro a b edge back
    exact Nat.not_lt_of_ge (monotone b a back) (increasing a b edge)
  · intro a b edge missing
    classical
    have root : b = some false := Classical.byContradiction (fun different => missing ⟨edge, different⟩)
    subst b
    exact Or.inl rfl

theorem level_return_key_witness_spec :
    LevelMarkedFlatSpec levelReturnKeyWitnessRelation none (fun v => v = some false) (some (some true)) where
  seedNonroot := by intro v seed; subst v; simp
  properReturn := by
    intro r returned
    have same : r = some true := (Option.some.inj returned).symm
    subst r
    simp
  strong := level_return_key_witness_strong
  flat := hub_root_deleted_acyclic level_return_key_witness_arc_acyclic _ _
  loopless := hub_loopless level_return_key_witness_arc_acyclic _ _
  marked := by
    intro v seed
    subst v
    exact (finite_collapse_iff_hu levelReturnKeyWitnessListing.elements levelReturnKeyWitnessListing.complete
      (level_return_key_witness_strong (some false))).mpr level_return_key_witness_mark_hu
  physical := by
    intro r returned
    have same : r = some true := (Option.some.inj returned).symm
    subst r
    refine ⟨level_return_key_witness_old_strong, ?_⟩
    intro v
    cases v <;> simp [levelReturnKeyWitnessRelation, hubRelation, levelReturnKeyWitnessArc]

end ReducibleFlow.Formal

