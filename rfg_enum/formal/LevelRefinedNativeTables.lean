module
public import LevelMarkedInputNativeCoefficients

@[expose] public section

/-! Complete genuine native G tables and totals. Every original graph
occupies exactly one key; source counts use every supported key once. -/
namespace ReducibleFlow.Formal

def levelRefinedNativeTable (parentSize mu chi : Nat) (parentReturn : Bool) :
    List (LevelFiniteRefinedKey parentSize chi × Nat) :=
  (levelFiniteRefinedKeyExecutableListing parentSize chi).elements.map
    (fun key => (key, levelRefinedNativeCoefficient parentSize mu chi parentReturn key))

def levelRefinedNativeTotal (parentSize mu chi : Nat) (parentReturn : Bool) : Nat :=
  if mu + chi + bitValue parentReturn ≤ parentSize then
    ((levelRefinedNativeTable parentSize mu chi parentReturn).map Prod.snd).sum
  else 0

theorem level_refined_native_table_keys (parentSize mu chi : Nat) (parentReturn : Bool) :
    (levelRefinedNativeTable parentSize mu chi parentReturn).map Prod.fst =
      (levelFiniteRefinedKeyExecutableListing parentSize chi).elements := by
  simp only [levelRefinedNativeTable, List.map_map, Function.comp_def]
  exact List.map_id _

theorem level_refined_native_table_key_nodup (parentSize mu chi : Nat) (parentReturn : Bool) :
    ((levelRefinedNativeTable parentSize mu chi parentReturn).map Prod.fst).Nodup := by
  rw [level_refined_native_table_keys]
  exact (levelFiniteRefinedKeyExecutableListing parentSize chi).nodup

theorem level_refined_native_table_entry (parentSize mu chi : Nat) (parentReturn : Bool)
    (key : LevelFiniteRefinedKey parentSize chi) (value : Nat) :
    (key, value) ∈ levelRefinedNativeTable parentSize mu chi parentReturn ↔
      value = levelRefinedNativeCoefficient parentSize mu chi parentReturn key := by
  constructor
  · intro member
    obtain ⟨candidate, _, same⟩ := List.mem_map.mp member
    have keys := congrArg (fun entry : LevelFiniteRefinedKey parentSize chi × Nat => entry.1) same
    cases keys
    exact (congrArg (fun entry : LevelFiniteRefinedKey parentSize chi × Nat => entry.2) same).symm
  · intro same
    subst value
    exact List.mem_map.mpr ⟨key, (levelFiniteRefinedKeyExecutableListing parentSize chi).complete key, rfl⟩

theorem level_refined_native_total_valid (parentSize mu chi : Nat) (parentReturn : Bool)
    (guard : mu + chi + bitValue parentReturn ≤ parentSize) :
    levelRefinedNativeTotal parentSize mu chi parentReturn =
      ((levelFiniteRefinedKeyExecutableListing parentSize chi).elements.map
        (levelRefinedNativeCoefficient parentSize mu chi parentReturn)).sum := by
  rw [levelRefinedNativeTotal, ite_eq_left guard]
  simp only [levelRefinedNativeTable, List.map_map, Function.comp_def]

theorem level_refined_native_total_invalid (parentSize mu chi : Nat) (parentReturn : Bool)
    (invalid : ¬ mu + chi + bitValue parentReturn ≤ parentSize) :
    levelRefinedNativeTotal parentSize mu chi parentReturn = 0 := by
  rw [levelRefinedNativeTotal, ite_eq_right invalid]

universe u
variable {V : Type u}

theorem level_marked_input_native_total_count (listing : FiniteListing V) {h : V}
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h (fun vertex => marks vertex ∨ children vertex) ret⟩ =
      levelRefinedNativeTotal (listing.elements.length - 1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome := by
  have grouped := level_marked_finite_key_count_sum listing h (fun vertex => marks vertex ∨ children vertex) children ret
  rw [level_refined_native_total_valid _ _ _ _ (level_marked_input_numeric_guard listing colors)]
  have complete := level_finite_refined_key_executable_weighted_sum (listing.elements.length - 1)
    (selectionSize listing.elements children)
    (levelRefinedNativeCoefficient (listing.elements.length - 1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome)
  apply grouped.trans
  apply Eq.trans _ complete.symm
  apply congrArg List.sum
  apply List.map_congr_left
  intro key _
  exact level_marked_finite_key_native_coefficient_count listing colors key

end ReducibleFlow.Formal

