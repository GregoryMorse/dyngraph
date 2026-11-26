module
public import SelfcoreActualMarkedMFatSingletonRecovery
public import SelfcoreNativeChainMarkValidity
import all SelfcoreActualMarkedARoleRecovery

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_actual_marked_M_ALL_marks_validity_iff
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state) :
    T1T2Collapse state.returned.graph.val (some state.mark) ↔
      (selfcoreLiteralActualMarkedReturnState level remaining state choice).AllMarksValid := by
  have preserved := selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state choice
  constructor
  · intro valid a marked
    cases a with
    | none => exact False.elim marked
    | some a =>
      have selected : a=(selfcoreLiteralNativeChainAdvance level remaining state choice).mark := marked.1
      cases selected
      exact preserved.mp valid
  · intro valid
    exact preserved.mpr (valid _ (selfcore_actual_marked_M_mark_is_marked level remaining state choice))

theorem selfcore_literal_actual_advance_preserves_body_fat
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (remaining.length+2))
    (choice : selfcoreLiteralNativeChainChoice level remaining state)
    (fat : ∃ a : state.carrier,a≠state.mark) :
    ∃ a : (selfcoreLiteralNativeChainAdvance level remaining state choice).carrier,
      a≠(selfcoreLiteralNativeChainAdvance level remaining state choice).mark := by
  obtain ⟨a,different⟩ := fat
  refine ⟨selfcoreLiteralNativeChainOldEmbedding level remaining state choice a,?_⟩
  intro same
  have values := congrArg Subtype.val same
  change Sum.inr a=Sum.inr state.mark at values
  exact different (Sum.inr.inj values)

noncomputable def SelfcoreLiteralALLActualMExtractionReady :
    (levels : List SelfcoreLiteralMLevel) → (state : SelfcoreNativeChainState (levels.length+1)) →
      SelfcoreLiteralNativeChainCode levels state → Prop
  | [],_,_ => True
  | level::remaining,state,code =>
    let actual := selfcoreLiteralActualMarkedReturnState level remaining state code.fst
    let child := markedLevelLabel actual (some (selfcoreLiteralNativeChainAdvance level remaining state code.fst).mark)
    actual.AllMarksValid ∧ MarkedLevelFatChild actual child ∧
      (∀ q,q≠child → ∀ a,markedLevelLabel actual a=q → a=markedLevelEntry actual q) ∧
      SelfcoreLiteralALLActualMExtractionReady remaining
        (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd
termination_by structural levels => levels

theorem selfcore_literal_WHOLE_actual_M_extraction_ready
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state)
    (valid : T1T2Collapse state.returned.graph.val (some state.mark))
    (fat : ∃ a : state.carrier,a≠state.mark) :
    SelfcoreLiteralALLActualMExtractionReady levels state code := by
  induction levels with
  | nil => trivial
  | cons level remaining ih =>
    exact ⟨(selfcore_actual_marked_M_ALL_marks_validity_iff level remaining state code.fst).mp valid,
      selfcore_actual_marked_M_child_fat level remaining state code.fst fat,
      selfcore_actual_marked_M_ALL_other_components_singleton level remaining state code.fst,
      ih (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd
        ((selfcore_literal_native_chain_advance_ALL_mark_validity_iff level remaining state code.fst).mp valid)
        (selfcore_literal_actual_advance_preserves_body_fat level remaining state code.fst fat)⟩

theorem selfcore_literal_WHOLE_actual_body_fat
    (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
    (code : SelfcoreLiteralNativeChainCode levels state) (fat : ∃ a : state.carrier,a≠state.mark) :
    ∃ a : (selfcoreLiteralNativeChainProduce levels state code).carrier,
      a≠(selfcoreLiteralNativeChainProduce levels state code).mark := by
  induction levels with
  | nil => exact fat
  | cons level remaining ih =>
    exact ih (selfcoreLiteralNativeChainAdvance level remaining state code.fst) code.snd
      (selfcore_literal_actual_advance_preserves_body_fat level remaining state code.fst fat)

theorem selfcore_actual_marked_A_ALL_marks_validity_iff
    {Q C : Type} (h child : Q) (targets : FiniteListing Q) (body : FiniteListing C) (point : C)
    (primitive : FlatMarkedWholeValidGraph Q h child) (returned : SelfcoreTowerReturnGraph C point)
    (different : child≠h)
    (matrix : ExitLiftEdges (Fin (selectionSize targets.elements (fun q => primitive.val.val child q)))
      {a : C // returned.graph.val (some a) none} (fun _ => True)) (mark : C) :
    T1T2Collapse returned.graph.val (some mark) ↔
      (selfcoreCountedAOriginalMarkedState h child targets body point primitive returned different matrix mark).AllMarksValid := by
  have preserved := selfcore_independent_counted_A_ALL_physical_mark_validity_iff h child targets body point primitive returned different matrix mark
  constructor
  · intro valid a marked
    change a=Sum.inr mark at marked
    cases marked
    exact preserved.mp valid
  · intro valid
    exact preserved.mpr (valid (Sum.inr mark) rfl)

section
variable (levels : List SelfcoreLiteralMLevel) (state : SelfcoreNativeChainState (levels.length+1))
  (code : SelfcoreLiteralNativeChainCode levels state) (size : Nat)
  (primitive : FlatMarkedWholeValidGraph (Fin (size+2)) ⟨0,Nat.zero_lt_succ (size+1)⟩ ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩)
  (matrix : ExitLiftEdges (Fin (selectionSize (finListing (size+2)).elements (fun q => primitive.val.val ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ q)))
    {a : (selfcoreLiteralNativeChainProduce levels state code).carrier //
      (selfcoreLiteralNativeChainProduce levels state code).returned.graph.val (some a) none} (fun _ => True))

noncomputable def selfcoreLiteralWholeActualMarkedOuterState : MarkedStrongState :=
  selfcoreCountedAOriginalMarkedState (⟨0,Nat.zero_lt_succ (size+1)⟩ : Fin (size+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩ (finListing (size+2))
    (selfcoreLiteralNativeChainProduce levels state code).vertices
    (selfcoreLiteralNativeChainProduce levels state code).point primitive
    (selfcoreLiteralNativeChainProduce levels state code).returned
    (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix
    (selfcoreLiteralNativeChainProduce levels state code).mark

theorem selfcore_literal_WHOLE_actual_chain_AND_outer_extraction_ready
    (valid : T1T2Collapse state.returned.graph.val (some state.mark))
    (fat : ∃ a : state.carrier,a≠state.mark) :
    let actual := selfcoreLiteralWholeActualMarkedOuterState levels state code size primitive matrix
    let child := markedLevelLabel actual (Sum.inr (selfcoreLiteralNativeChainProduce levels state code).mark)
    SelfcoreLiteralALLActualMExtractionReady levels state code ∧ actual.AllMarksValid ∧
      MarkedLevelFatChild actual child ∧
      (∀ q,q≠child → ∀ a,markedLevelLabel actual a=q → a=markedLevelEntry actual q) := by
  have finalValid := (selfcore_literal_WHOLE_native_chain_ALL_mark_validity_iff levels state code).mp valid
  have finalFat := selfcore_literal_WHOLE_actual_body_fat levels state code fat
  refine ⟨selfcore_literal_WHOLE_actual_M_extraction_ready levels state code valid fat,?_,?_,?_⟩
  · exact (selfcore_actual_marked_A_ALL_marks_validity_iff (⟨0,Nat.zero_lt_succ (size+1)⟩ : Fin (size+2)) ⟨1,Nat.succ_lt_succ (Nat.zero_lt_succ size)⟩
      (finListing (size+2)) (selfcoreLiteralNativeChainProduce levels state code).vertices
      (selfcoreLiteralNativeChainProduce levels state code).point primitive
      (selfcoreLiteralNativeChainProduce levels state code).returned
      (by intro same; have values := congrArg Fin.val same; change 1=0 at values; omega) matrix
      (selfcoreLiteralNativeChainProduce levels state code).mark).mp finalValid
  · exact selfcore_actual_marked_A_child_fat size (selfcoreLiteralNativeChainProduce levels state code).vertices
      (selfcoreLiteralNativeChainProduce levels state code).point primitive
      (selfcoreLiteralNativeChainProduce levels state code).returned matrix
      (selfcoreLiteralNativeChainProduce levels state code).mark finalFat
  · exact selfcore_actual_marked_A_ALL_other_components_singleton size (selfcoreLiteralNativeChainProduce levels state code).vertices
      (selfcoreLiteralNativeChainProduce levels state code).point primitive
      (selfcoreLiteralNativeChainProduce levels state code).returned matrix
      (selfcoreLiteralNativeChainProduce levels state code).mark
end

end ReducibleFlow.Formal

