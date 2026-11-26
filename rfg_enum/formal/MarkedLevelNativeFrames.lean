module
public import MarkedLevelPhysicalReturn
public import LevelMarkedInputNativeCoefficients

@[expose] public section

/-! Actual root and augmented-return levels inhabit the original marked
flat native input frame. Singleton marks and marked fat child slots are
disjoint; no artificial return or root is assigned either role. -/
namespace ReducibleFlow.Formal
universe u

def markedLevelChildSlots (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) : Prop :=
  q ≠ markedLevelLabel state state.header ∧ MarkedLevelFatChild state q

def markedLevelSingletonMarks (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) : Prop :=
  q ≠ markedLevelLabel state state.header ∧ MarkedLevelRoots state q ∧ ¬ MarkedLevelFatChild state q

theorem marked_level_native_seeds_iff (state : MarkedStrongState.{u}) (q : MarkedLevelVertex state) :
    markedLevelSingletonMarks state q ∨ markedLevelChildSlots state q ↔
      q ≠ markedLevelLabel state state.header ∧ MarkedLevelRoots state q := by
  classical
  constructor
  · rintro (⟨different, marked, _⟩ | ⟨different, fat⟩)
    · exact ⟨different, marked⟩
    · exact ⟨different, fat.2⟩
  · rintro ⟨different, marked⟩
    by_cases fat : MarkedLevelFatChild state q
    · exact Or.inr ⟨different, fat⟩
    · exact Or.inl ⟨different, marked, fat⟩

structure MarkedLevelNativeReturnSpec (state : MarkedStrongState.{u})
    (ret : Option (MarkedLevelVertex state)) : Prop where
  proper : ∀ r, ret = some r → r ≠ markedLevelLabel state state.header ∧ ¬ MarkedLevelRoots state r
  physical : ∀ r, ret = some r →
    Strong (inducedRelation (markedLevelRelation state) (fun v => v ≠ r)) ∧
      ∀ v, markedLevelRelation state r v ↔ v = markedLevelLabel state state.header

theorem markedLevelRootReturnSpec (state : MarkedStrongState.{u}) : MarkedLevelNativeReturnSpec state none :=
  by constructor <;> intro r impossible <;> cases impossible

theorem markedLevelPhysicalReturnSpec (state : MarkedStrongState.{u}) (block : MarkedPeelBlock state) :
    MarkedLevelNativeReturnSpec (block.returnState state)
      (some (markedLevelLabel (block.returnState state) none)) := by
  constructor
  · intro r returned
    have same := Option.some.inj returned
    subst r
    refine ⟨Ne.symm (marked_level_return_header_different state block), ?_⟩
    rintro ⟨x, marked, label⟩
    have physical := (marked_level_return_fresh_fiber state block x).mp label
    rw [physical] at marked
    exact marked
  · intro r returned
    have same := Option.some.inj returned
    subst r
    exact ⟨marked_level_return_survivors_strong state block, marked_level_return_sole_exit state block⟩

theorem markedLevelNativeSlotColors (state : MarkedStrongState.{u})
    {ret : Option (MarkedLevelVertex state)} (returns : MarkedLevelNativeReturnSpec state ret) :
    LevelSlotColorSpec (markedLevelLabel state state.header) (markedLevelSingletonMarks state)
      (markedLevelChildSlots state) ret where
  markNonroot := fun _ marked => marked.1
  childNonroot := fun _ child => child.1
  disjoint := fun _ marked child => marked.2.2 child.2
  properReturn := by
    intro r returned
    have proper := returns.proper r returned
    exact ⟨proper.1, fun marked => proper.2 marked.2.1, fun child => proper.2 child.2.2⟩

theorem marked_level_header_valid (state : MarkedStrongState.{u}) :
    T1T2Collapse (markedLevelRelation state) (markedLevelLabel state state.header) := by
  apply (marked_level_entry_validity_iff state _).mp
  rw [marked_level_entry_root]
  exact state.headerValid

/-- EXACT original marked-flat input predicate equals the complete
one-level conjunction. Actual root/return interfaces above derive every
physical hypothesis; they are not evaluator correctness assumptions. -/
theorem marked_level_native_spec_iff (state : MarkedStrongState.{u})
    {ret : Option (MarkedLevelVertex state)} (returns : MarkedLevelNativeReturnSpec state ret) :
    LevelMarkedFlatSpec (markedLevelRelation state) (markedLevelLabel state state.header)
      (fun q => markedLevelSingletonMarks state q ∨ markedLevelChildSlots state q) ret ↔
        ∀ q, MarkedLevelRoots state q → T1T2Collapse (markedLevelRelation state) q := by
  constructor
  · intro spec q marked
    by_cases root : q = markedLevelLabel state state.header
    · exact root.symm ▸ marked_level_header_valid state
    · exact spec.marked q ((marked_level_native_seeds_iff state q).mpr ⟨root, marked⟩)
  · intro all
    refine ⟨?_, ?_, marked_level_strong state, marked_level_flat state,
      (fun q edge => edge.1 rfl), ?_, returns.physical⟩
    · intro q marked
      exact ((marked_level_native_seeds_iff state q).mp marked).1
    · intro r returned
      have proper := returns.proper r returned
      exact ⟨Ne.symm proper.1, fun marked => proper.2 ((marked_level_native_seeds_iff state r).mp marked).2⟩
    · intro q marked
      exact all q ((marked_level_native_seeds_iff state q).mp marked).2

noncomputable def markedLevelNativeGraph (state : MarkedStrongState.{u})
    {ret : Option (MarkedLevelVertex state)} (returns : MarkedLevelNativeReturnSpec state ret)
    (valid : ∀ q, MarkedLevelRoots state q → T1T2Collapse (markedLevelRelation state) q) :
    LevelMarkedFlatGraph (MarkedLevelVertex state) (markedLevelLabel state state.header)
      (fun q => markedLevelSingletonMarks state q ∨ markedLevelChildSlots state q) ret :=
  ⟨markedLevelRelation state, (marked_level_native_spec_iff state returns).mpr valid⟩

end ReducibleFlow.Formal

