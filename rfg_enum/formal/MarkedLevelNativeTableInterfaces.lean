module
public import MarkedLevelNativeFrames
public import LevelNativeFullChildReturnSource
public import LevelNamedInputNativeTotals

@[expose] public section

/-! Every canonical root/return level has its literal FULL degree/Q
getters and complete native candidate-table interface. These counts
are for whole fixed-role level families, not a census of core trees. -/
namespace ReducibleFlow.Formal
universe u

theorem marked_level_relation_loopless (state : MarkedStrongState.{u}) : Loopless (markedLevelRelation state) :=
  fun _q edge => edge.1 rfl

noncomputable def markedLevelNativeKey (state : MarkedStrongState.{u}) (ret : Option (MarkedLevelVertex state)) :
    LevelFiniteRefinedKey ((markedLevelVertices state).elements.length - 1)
      (selectionSize (markedLevelVertices state).elements (markedLevelChildSlots state)) :=
  levelActualFiniteRefinedKey (markedLevelVertices state) (markedLevelLabel state state.header)
    (markedLevelChildSlots state) ret (markedLevelRelation state) (marked_level_relation_loopless state)

theorem marked_level_native_FULL_root_getter (state : MarkedStrongState.{u}) (ret : Option (MarkedLevelVertex state)) :
    levelFiniteRefinedEntry (markedLevelNativeKey state ret) =
      (bipartiteOutDegree (markedLevelVertices state) (markedLevelRelation state) (markedLevelLabel state state.header),
        levelActualReturnShot (markedLevelRelation state) ret (markedLevelLabel state state.header)) := rfl

theorem marked_level_native_FULL_Q_getter (state : MarkedStrongState.{u}) (ret : Option (MarkedLevelVertex state)) :
    levelFiniteRefinedReturn (markedLevelNativeKey state ret) =
      levelActualReturnInDegree (markedLevelVertices state) (markedLevelRelation state) ret := rfl

theorem marked_level_native_FULL_child_getter (state : MarkedStrongState.{u}) (ret : Option (MarkedLevelVertex state))
    (tag : LevelBoundedDegreeShot ((markedLevelVertices state).elements.length - 1)) :
    levelFiniteFullChildHistogram (markedLevelNativeKey state ret) tag =
      levelActualFullChildKeyHistogram (markedLevelVertices state) (markedLevelRelation state)
        ret (markedLevelChildSlots state) (tag.1.val, tag.2) :=
  level_actual_finite_full_child_histogram _ _ _ _ _ _ tag

/-- Entire original fixed-role family at EVERY finite native key. The
color/return hypotheses come from actual canonical root/return levels. -/
theorem marked_level_native_key_family_count (state : MarkedStrongState.{u})
    {ret : Option (MarkedLevelVertex state)} (returns : MarkedLevelNativeReturnSpec state ret)
    (key : LevelFiniteRefinedKey ((markedLevelVertices state).elements.length - 1)
      (selectionSize (markedLevelVertices state).elements (markedLevelChildSlots state))) :
    finiteCardinality ⟨levelMarkedFiniteKeyFiberListing (markedLevelVertices state)
      (markedLevelLabel state state.header)
      (fun q => markedLevelSingletonMarks state q ∨ markedLevelChildSlots state q)
      (markedLevelChildSlots state) ret key⟩ =
        levelRefinedNativeCoefficient ((markedLevelVertices state).elements.length - 1)
          (selectionSize (markedLevelVertices state).elements (markedLevelSingletonMarks state))
          (selectionSize (markedLevelVertices state).elements (markedLevelChildSlots state)) ret.isSome key :=
  level_marked_finite_key_native_coefficient_count _ (markedLevelNativeSlotColors state returns) key

theorem marked_level_native_whole_family_count (state : MarkedStrongState.{u})
    {ret : Option (MarkedLevelVertex state)} (returns : MarkedLevelNativeReturnSpec state ret) :
    finiteCardinality ⟨levelMarkedFlatGraphListing (markedLevelVertices state)
      (markedLevelLabel state state.header)
      (fun q => markedLevelSingletonMarks state q ∨ markedLevelChildSlots state q) ret⟩ =
        levelRefinedNativeTotal ((markedLevelVertices state).elements.length - 1)
          (selectionSize (markedLevelVertices state).elements (markedLevelSingletonMarks state))
          (selectionSize (markedLevelVertices state).elements (markedLevelChildSlots state)) ret.isSome :=
  level_marked_input_native_total_count _ (markedLevelNativeSlotColors state returns)

/-- FULL child degrees and FULL return Q remain literal under marginal
queries. The nonreturn/reduced coordinate conversion is already proved
in the existing native table, and is not silently substituted here. -/
theorem marked_level_native_FULL_child_Q_family_count (state : MarkedStrongState.{u})
    {ret : Option (MarkedLevelVertex state)} (returns : MarkedLevelNativeReturnSpec state ret)
    (wanted : LevelBoundedDegreeShot ((markedLevelVertices state).elements.length - 1) → Nat) (returnIn : Nat) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing (markedLevelVertices state)
      (markedLevelLabel state state.header)
      (fun q => markedLevelSingletonMarks state q ∨ markedLevelChildSlots state q) ret)
      (LevelMarkedFullChildReturnSelection (markedLevelVertices state) (markedLevelChildSlots state) ret
        (levelLiftFiniteChildHistogram ((markedLevelVertices state).elements.length - 1) wanted) returnIn)⟩ =
      levelRefinedNativeFullChildReturnMarginal ((markedLevelVertices state).elements.length - 1)
        (selectionSize (markedLevelVertices state).elements (markedLevelSingletonMarks state))
        (selectionSize (markedLevelVertices state).elements (markedLevelChildSlots state)) ret.isSome wanted returnIn :=
  level_marked_native_full_child_return_marginal_count _ (markedLevelNativeSlotColors state returns) wanted returnIn

theorem marked_level_actual_native_key_membership (state : MarkedStrongState.{u})
    {ret : Option (MarkedLevelVertex state)} (returns : MarkedLevelNativeReturnSpec state ret)
    (valid : ∀ q, MarkedLevelRoots state q → T1T2Collapse (markedLevelRelation state) q) :
    levelActualFiniteRefinedKey (markedLevelVertices state) (markedLevelLabel state state.header)
      (markedLevelChildSlots state) ret (markedLevelNativeGraph state returns valid).val
      (markedLevelNativeGraph state returns valid).property.loopless = markedLevelNativeKey state ret := rfl

end ReducibleFlow.Formal

