module
public import LevelReturnKeyWitnessSource

@[expose] public section

/-! The actual maximal marked cone and its normalized recursive content
in the concrete return-key witness. No alternative partition is assumed. -/
namespace ReducibleFlow.Formal

theorem level_return_key_witness_cone_iff (v : Option Bool) :
    DominatorCone levelReturnKeyWitnessRelation none (some false) v ↔ v ≠ none := by
  constructor
  · intro member same
    subst v
    exact dominator_cone_excludes_root (by simp) member
  · intro different
    refine Or.inr (Or.inr ?_)
    intro path
    have sink : Sink (deleteVertex levelReturnKeyWitnessRelation (some false)) none := by
      intro b edge
      cases b with
      | none => exact edge.2.2
      | some b =>
          cases b with
          | false => exact edge.2.1 rfl
          | true => cases edge.2.2
    exact different (reach_from_sink_eq sink path)

theorem level_return_key_witness_focus :
    ConeFocus levelReturnKeyWitnessRelation none (some false) none := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · exact fun member => (level_return_key_witness_cone_iff none).mp member rfl
  · exact ⟨some false, (level_return_key_witness_cone_iff _).mpr (by simp), True.intro⟩
  · intro a d _ outside _
    classical
    exact Classical.byContradiction (fun different => outside ((level_return_key_witness_cone_iff d).mpr different))

theorem level_return_key_witness_focus_reach {v : Option Bool}
    (path : Reach (ConeFocus levelReturnKeyWitnessRelation none) (some false) v) :
    v = some false ∨ v = none := by
  induction path with
  | refl => exact Or.inl rfl
  | @tail a b _ focus ih =>
      rcases ih with rfl | rfl
      · exact Or.inr (cone_focus_unique focus level_return_key_witness_focus)
      · exact False.elim (focus.1 rfl)

theorem level_return_key_witness_orbit_iff (v : Option Bool) :
    LevelMarkedOrbit levelReturnKeyWitnessRelation none (fun a => a = some false) v ↔ v = some false := by
  constructor
  · rintro ⟨different, s, rfl, path⟩
    rcases level_return_key_witness_focus_reach path with same | same
    · exact same
    · exact False.elim (different same)
  · rintro rfl
    exact level_marked_orbit_seed (by simp) rfl

theorem level_return_key_witness_maximal_cone_iff (v : Option Bool) :
    LevelMaximalOrbitCone levelReturnKeyWitnessRelation none (fun a => a = some false) v ↔ v = some false := by
  constructor
  · exact fun cone => (level_return_key_witness_orbit_iff v).mp cone.1
  · rintro rfl
    refine ⟨(level_return_key_witness_orbit_iff _).mpr rfl, ?_⟩
    intro y orbit _
    exact (level_return_key_witness_orbit_iff y).mp orbit

theorem level_return_key_witness_no_free (v : Option Bool) :
    ¬ LevelOrbitFree levelReturnKeyWitnessRelation none (fun a => a = some false) v := by
  rintro ⟨different, uncovered⟩
  exact uncovered ⟨some false, (level_return_key_witness_maximal_cone_iff _).mpr rfl,
    (level_return_key_witness_cone_iff v).mpr different⟩

abbrev LevelReturnKeyWitnessContent :=
  LevelConeContentVertex levelReturnKeyWitnessRelation none (some false)

def levelReturnKeyWitnessContentVertex (b : Bool) : LevelReturnKeyWitnessContent :=
  ⟨some b, (level_return_key_witness_cone_iff _).mpr (by simp)⟩

def levelReturnKeyWitnessContentListing : FiniteListing LevelReturnKeyWitnessContent where
  elements := [levelReturnKeyWitnessContentVertex false, levelReturnKeyWitnessContentVertex true]
  nodup := by simp [levelReturnKeyWitnessContentVertex]
  complete := by
    rintro ⟨v, member⟩
    cases v with
    | none => exact False.elim ((level_return_key_witness_cone_iff none).mp member rfl)
    | some b => cases b <;> simp [levelReturnKeyWitnessContentVertex]

def levelReturnKeyWitnessContentRelation : LevelReturnKeyWitnessContent → LevelReturnKeyWitnessContent → Prop :=
  levelConeContentRelation levelReturnKeyWitnessRelation none (some false) none

theorem level_return_key_witness_content_edges (a b : Bool) :
    levelReturnKeyWitnessContentRelation (levelReturnKeyWitnessContentVertex a)
      (levelReturnKeyWitnessContentVertex b) ↔ a ≠ b := by
  cases a <;> cases b <;>
    simp [levelReturnKeyWitnessContentRelation, levelReturnKeyWitnessContentVertex,
      levelConeContentRelation, levelReturnKeyWitnessRelation, hubRelation, levelReturnKeyWitnessArc]

theorem level_return_key_witness_content_root :
    levelReturnKeyWitnessContentVertex false = levelConeContentRoot levelReturnKeyWitnessRelation none (some false) :=
  Subtype.ext rfl

end ReducibleFlow.Formal

