module
public import SelfcoreWholeOriginalTerminalListingRecovery
public import NumericMultinomialWeights
public import LevelReturnShooterCoordinates
public import LevelNamedReturnCoordinateTables
public import FiniteWeightedObservationExt
public import LevelReducedReturnNativeTables
public import TowerOriginalIndependentPhysicalGraftPart06
import all TowerOriginalIndependentPhysicalGraftPart06

@[expose] public section

/-! FR465: ENTIRE original graph and all-fuel native census over ALL distinct
numeric physical profiles, with both naming divisions and reference independence.
Returned-node routed recurrence and SOURCE/cache/PROGRAM remain open. -/

set_option autoImplicit false



namespace ReducibleFlow.Formal
open Classical
universe u v
variable {C : Type u} {F : Type v}

/-- Expand the literal sorted tuple into unit-mass classes, retaining repeated tags. -/
def markedTowerRefinedWordClasses (word : List (Nat×Bool)) : LayerRefinedProductionClasses :=
  word.map (fun tag => (tag,1))

theorem marked_tower_refined_word_ENTIRE_histogram (word : List (Nat×Bool)) (tag : Nat×Bool) :
    layerRefinedProductionClassHistogram (markedTowerRefinedWordClasses word) tag=word.count tag := by
  induction word with
  | nil => rfl
  | cons head tail ih =>
    change (if head=tag then 1 else 0)+
      layerRefinedProductionClassHistogram (markedTowerRefinedWordClasses tail) tag=(head::tail).count tag
    rw [ih,List.count_cons]
    by_cases same : head=tag <;> simp only [beq_iff_eq,same,ite_true,ite_false,Nat.add_comm]

theorem marked_tower_refined_word_ENTIRE_filtered_count
    {X : Type u} (xs : List X) (physical : X → Bool) (key : X → Nat×Bool) (tag : Nat×Bool) :
    ((xs.filter physical).map key).count tag=
      selectionSize xs (fun x => physical x=true ∧ key x=tag) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have right : selectionSize (x::xs) (fun x => physical x=true ∧ key x=tag)=
        (if physical x=true ∧ key x=tag then 1 else 0)+selectionSize xs (fun x => physical x=true ∧ key x=tag) := by
      by_cases hit : physical x=true ∧ key x=tag <;> simp [selectionSize,hit,Nat.add_comm]
    rw [right]
    cases included : physical x <;> by_cases same : key x=tag <;>
      simp only [List.filter_cons,included,Bool.false_eq_true,ite_false,ite_true,List.map_cons,
        List.count_cons,beq_iff_eq,same,false_and,true_and,ih,Nat.zero_add,Nat.add_comm]

noncomputable def markedTowerAssemblyPhysicalRefinedWord
    (cones : FiniteListing C) (frees : FiniteListing F) (data : LevelAssemblyData C F)
    (ret : Option F) (escape : LevelFreeEscapeBits cones frees data ret) : List (Nat×Bool) :=
  ((frees.elements.filter (fun f => decide (ret≠some f))).map
    (levelFreeRefinedKey cones frees data escape.val ret)).mergeSort markedTowerLevelRawChildLE

theorem marked_tower_assembly_refined_word_ENTIRE_histogram
    (cones : FiniteListing C) (frees : FiniteListing F) (data : LevelAssemblyData C F)
    (ret : Option F) (escape : LevelFreeEscapeBits cones frees data ret) (tag : Nat×Bool) :
    (markedTowerAssemblyPhysicalRefinedWord cones frees data ret escape).count tag=
      levelAssemblyPhysicalHistogram cones frees data ret escape tag := by
  unfold levelAssemblyPhysicalHistogram
  rw [markedTowerAssemblyPhysicalRefinedWord,(List.mergeSort_perm _ _).count_eq]
  simpa only [decide_eq_true_eq] using
    (marked_tower_refined_word_ENTIRE_filtered_count frees.elements (fun f => decide (ret≠some f))
      (levelFreeRefinedKey cones frees data escape.val ret) tag)

theorem marked_tower_assembly_refined_word_ENTIRE_sorted
    (cones : FiniteListing C) (frees : FiniteListing F) (data : LevelAssemblyData C F)
    (ret : Option F) (escape : LevelFreeEscapeBits cones frees data ret) :
    (markedTowerAssemblyPhysicalRefinedWord cones frees data ret escape).mergeSort markedTowerLevelRawChildLE=
      markedTowerAssemblyPhysicalRefinedWord cones frees data ret escape := by
  apply (marked_tower_source_child_sort_ENTIRE_permutation _ _).mpr
  exact List.mergeSort_perm _ _

theorem marked_tower_assembly_refined_word_ENTIRE_query
    (cones : FiniteListing C) (frees : FiniteListing F) (data : LevelAssemblyData C F)
    (ret : Option F) (escape : LevelFreeEscapeBits cones frees data ret) (word : List (Nat×Bool)) :
    levelAssemblyPhysicalHistogram cones frees data ret escape=
      layerRefinedProductionClassHistogram (markedTowerRefinedWordClasses word) ↔
    markedTowerAssemblyPhysicalRefinedWord cones frees data ret escape=
      word.mergeSort markedTowerLevelRawChildLE := by
  constructor
  · intro same
    apply marked_tower_level_raw_child_words_ENTIRE_equal
    · exact List.pairwise_mergeSort marked_tower_level_raw_child_order_ENTIRE_transitive
        marked_tower_level_raw_child_order_ENTIRE_total _
    · exact List.pairwise_mergeSort marked_tower_level_raw_child_order_ENTIRE_transitive
        marked_tower_level_raw_child_order_ENTIRE_total _
    · intro tag
      rw [marked_tower_assembly_refined_word_ENTIRE_histogram,same,
        marked_tower_refined_word_ENTIRE_histogram,(List.mergeSort_perm _ _).count_eq]
  · intro same
    funext tag
    rw [←marked_tower_assembly_refined_word_ENTIRE_histogram,same,
      (List.mergeSort_perm _ _).count_eq,marked_tower_refined_word_ENTIRE_histogram]

/-- Genuine generated-shape/memo query with the literal sorted physical tuple.
Unsorted tuples are absent keys, as in the production refined dictionary. -/
noncomputable def markedTowerRefinedAssemblyDPWordQuery
    (c f allowed : Nat) (present : Bool) (up : Fin c → Bool)
    (plain : Nat×Nat×Bool) (word : List (Nat×Bool)) : Int :=
  if word.mergeSort markedTowerLevelRawChildLE=word then
    layerRefinedProductionGeneratedOrbitQuery (finListing c) (fun i => allowed.testBit i.val) up
      (f-bitValue present) present plain (markedTowerRefinedWordClasses word)
  else 0

theorem marked_tower_refined_assembly_ENTIRE_word_coefficient
    (c f allowed : Nat) (ret : Option (Fin f)) (up : Fin c → Bool)
    (plain : Nat×Nat×Bool) (word : List (Nat×Bool)) :
    markedTowerRefinedAssemblyDPWordQuery c f allowed ret.isSome up plain word=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
          (fun escape => if (fun i => assembly.val.focus i=none)=(fun i => up i=true) ∧
            levelAssemblyPlainKey (finListing c) (finListing f) assembly.val ret=plain ∧
            markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing f) assembly.val ret escape=word
            then (1 : Int) else 0)).sum)).sum := by
  unfold markedTowerRefinedAssemblyDPWordQuery
  by_cases canonical : word.mergeSort markedTowerLevelRawChildLE=word
  · rw [ite_eq_left canonical]
    have query := layer_refined_production_generated_orbit_query_assembly (finListing c) (finListing f)
      (fun i => allowed.testBit i.val) up ret plain (markedTowerRefinedWordClasses word)
    rw [fin_listing_length] at query
    rw [query]
    unfold levelAssemblyExitMaskedTable levelPhysicalRefinedDataWeight levelAssemblyPhysicalRefinedWeight
    apply congrArg List.sum
    apply List.map_congr_left
    intro assembly _
    by_cases mask : (fun i => assembly.val.focus i=none)=(fun i => up i=true)
    · rw [ite_eq_left mask]
      by_cases key : levelAssemblyPlainKey (finListing c) (finListing f) assembly.val ret=plain
      · rw [ite_eq_left key]
        apply congrArg List.sum
        apply List.map_congr_left
        intro escape _
        rw [marked_tower_assembly_refined_word_ENTIRE_query,canonical]
        by_cases same : markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing f) assembly.val ret escape=word <;>
          simp only [mask,key,true_and,same,ite_true,ite_false]
      · rw [ite_eq_right key]
        symm
        refine Eq.trans ?_ (sum_map_zero_integer
          (levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements)
        apply congrArg List.sum
        apply List.map_congr_left
        intro escape _
        simp only [mask,key,false_and,and_false,ite_false]
    · rw [ite_eq_right mask]
      symm
      refine Eq.trans ?_ (sum_map_zero_integer
        (levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements)
      apply congrArg List.sum
      apply List.map_congr_left
      intro escape _
      simp only [mask,false_and,ite_false]
  · rw [ite_eq_right canonical]
    symm
    refine Eq.trans ?_ (sum_map_zero_integer
      (levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements)
    apply congrArg List.sum
    apply List.map_congr_left
    intro assembly _
    refine Eq.trans ?_ (sum_map_zero_integer
      (levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements)
    apply congrArg List.sum
    apply List.map_congr_left
    intro escape _
    have absent : markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing f) assembly.val ret escape≠word := by
      intro same
      exact canonical (same ▸ marked_tower_assembly_refined_word_ENTIRE_sorted (finListing c) (finListing f) assembly.val ret escape)
    simp only [absent,and_false,ite_false]

abbrev MarkedTowerRefinedAssemblyRawKey := Nat×Nat×Nat×Bool×List (Nat×Bool)

noncomputable def markedTowerAssemblyPhysicalRefinedRawKey {c f : Nat}
    (data : LevelAssemblyData (Fin c) (Fin f)) (ret : Option (Fin f))
    (escape : LevelFreeEscapeBits (finListing c) (finListing f) data ret) : MarkedTowerRefinedAssemblyRawKey :=
  let plain := levelAssemblyPlainKey (finListing c) (finListing f) data ret
  (plain.1,markedTowerLevelLiteralPackedMask (List.ofFn (fun i => decide (data.focus i=none))),
    plain.2.1,plain.2.2,markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing f) data ret escape)

noncomputable def markedTowerRefinedAssemblyDPRawQuery
    (c f allowed : Nat) (present : Bool) (wanted : MarkedTowerRefinedAssemblyRawKey) : Int :=
  ((computablePiListing (finListing c) (fun _ => boolListing) (fun _ => false)).elements.map (fun up =>
    markedTowerRefinedAssemblyDPWordQuery c f allowed present up
      (wanted.1,wanted.2.2.1,wanted.2.2.2.1) wanted.2.2.2.2 *
      (if markedTowerLevelLiteralPackedMask (List.ofFn up)=wanted.2.1 then 1 else 0))).sum

theorem marked_tower_assembly_ENTIRE_exit_word_unique {c f : Nat}
    (data : LevelAssemblyData (Fin c) (Fin f)) (up : Fin c → Bool) :
    ((fun i => data.focus i=none)=(fun i => up i=true)) ↔
      up=(fun i => decide (data.focus i=none)) := by
  constructor
  · intro same
    funext i
    have point := congrFun same i
    cases bit : up i <;> simp_all
  · intro same
    subst up
    exact funext (fun i => propext (by simp only [decide_eq_true_eq]))

theorem marked_tower_assembly_refined_raw_ENTIRE_coordinates {c f : Nat}
    (data : LevelAssemblyData (Fin c) (Fin f)) (ret : Option (Fin f))
    (escape : LevelFreeEscapeBits (finListing c) (finListing f) data ret) (wanted : MarkedTowerRefinedAssemblyRawKey) :
    markedTowerAssemblyPhysicalRefinedRawKey data ret escape=wanted ↔
      levelAssemblyPlainKey (finListing c) (finListing f) data ret=(wanted.1,wanted.2.2.1,wanted.2.2.2.1) ∧
      markedTowerLevelLiteralPackedMask (List.ofFn (fun i => decide (data.focus i=none)))=wanted.2.1 ∧
      markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing f) data ret escape=wanted.2.2.2.2 := by
  dsimp only [markedTowerAssemblyPhysicalRefinedRawKey]
  simp only [Prod.ext_iff]
  constructor
  · rintro ⟨d,exm,rin,rd,ms⟩
    exact ⟨⟨d,rin,rd⟩,exm,ms⟩
  · rintro ⟨⟨d,rin,rd⟩,exm,ms⟩
    exact ⟨d,exm,rin,rd,ms⟩

/-- EVERY literal refined raw key has the complete independent assembly and
escape-bit fiber. The exit mask and degree tuple are retained together. -/
theorem marked_tower_refined_assembly_ENTIRE_raw_coefficient
    (c f allowed : Nat) (ret : Option (Fin f)) (wanted : MarkedTowerRefinedAssemblyRawKey) :
    markedTowerRefinedAssemblyDPRawQuery c f allowed ret.isSome wanted=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
          (fun escape => if markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape=wanted
            then (1 : Int) else 0)).sum)).sum := by
  let masks := computablePiListing (finListing c) (fun _ => boolListing) (fun _ => false)
  let population := levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret
  rw [markedTowerRefinedAssemblyDPRawQuery]
  simp only [marked_tower_refined_assembly_ENTIRE_word_coefficient,←sum_map_mul_right_integer]
  change (masks.elements.map (fun up => (population.elements.map (fun assembly => _)).sum)).sum=_
  rw [sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro assembly _
  rw [sum_map_exchange_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro escape _
  let actual : Fin c → Bool := fun i => decide (assembly.val.focus i=none)
  have each : ∀ up : Fin c → Bool,
      (if (fun i => assembly.val.focus i=none)=(fun i => up i=true) ∧
          levelAssemblyPlainKey (finListing c) (finListing f) assembly.val ret=(wanted.1,wanted.2.2.1,wanted.2.2.2.1) ∧
          markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing f) assembly.val ret escape=wanted.2.2.2.2
        then (1 : Int) else 0)*
      (if markedTowerLevelLiteralPackedMask (List.ofFn up)=wanted.2.1 then 1 else 0)=
      if up=actual then
        (if markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape=wanted then 1 else 0)
      else 0 := by
    intro up
    rw [marked_tower_assembly_ENTIRE_exit_word_unique]
    change (if up=actual ∧
        levelAssemblyPlainKey (finListing c) (finListing f) assembly.val ret=(wanted.1,wanted.2.2.1,wanted.2.2.2.1) ∧
        markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing f) assembly.val ret escape=wanted.2.2.2.2
      then (1 : Int) else 0)*
      (if markedTowerLevelLiteralPackedMask (List.ofFn up)=wanted.2.1 then 1 else 0)=_
    by_cases same : up=actual
    · subst up
      simp only [true_and, marked_tower_assembly_refined_raw_ENTIRE_coordinates]
      change (if levelAssemblyPlainKey (finListing c) (finListing f) assembly.val ret=(wanted.1,wanted.2.2.1,wanted.2.2.2.1) ∧
          markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing f) assembly.val ret escape=wanted.2.2.2.2
        then (1 : Int) else 0)*
        (if markedTowerLevelLiteralPackedMask (List.ofFn actual)=wanted.2.1 then 1 else 0)=
        if levelAssemblyPlainKey (finListing c) (finListing f) assembly.val ret=(wanted.1,wanted.2.2.1,wanted.2.2.2.1) ∧
          markedTowerLevelLiteralPackedMask (List.ofFn actual)=wanted.2.1 ∧
          markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing f) assembly.val ret escape=wanted.2.2.2.2
        then 1 else 0
      by_cases plain : levelAssemblyPlainKey (finListing c) (finListing f) assembly.val ret=
          (wanted.1,wanted.2.2.1,wanted.2.2.2.1) <;>
        by_cases word : markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing f) assembly.val ret escape=wanted.2.2.2.2 <;>
        by_cases mask : markedTowerLevelLiteralPackedMask (List.ofFn actual)=wanted.2.1 <;>
        simp only [plain,word,mask,ite_true,ite_false,true_and,false_and,and_false,Int.mul_one,Int.mul_zero]
    · simp only [same,false_and,ite_false,Int.zero_mul]
  exact (congrArg List.sum (List.map_congr_left (fun up _ => each up))).trans
    (sum_map_single_integer masks.nodup actual (masks.complete actual) _)

/-- The assembly's raw ms word is the original marked graph's actual free
base-degree/return-shot word in its recovered physical partition. -/
theorem marked_tower_original_flat_ENTIRE_raw_free_word
    {V : Type u} {h : V} {seeds : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (graph : LevelMarkedFlatGraph V h seeds ret) :
    let decoration := levelMarkedGraphDecoration listing graph
    (((levelPartialFreeListing listing decoration.fst).elements.filter (fun f => decide (ret≠some f.val))).map
      (fun f => (levelActualNonReturnDegree listing graph.val ret f.val,
        levelActualReturnShot graph.val ret f.val))).mergeSort markedTowerLevelRawChildLE=
    markedTowerAssemblyPhysicalRefinedWord (levelPartialRootListing listing decoration.fst)
      (levelPartialFreeListing listing decoration.fst) decoration.snd.val.assembly
      (levelPartialAssemblyReturn decoration.fst ret) ⟨decoration.snd.val.freeEscape,decoration.snd.property.freeEscape⟩ := by
  dsimp only
  rw [level_marked_graph_free_physical_key_list listing graph]
  unfold markedTowerAssemblyPhysicalRefinedWord
  congr 2
  apply List.filter_congr
  intro f _
  by_cases physical : levelPartialAssemblyReturn (levelMarkedGraphDecoration listing graph).fst ret≠some f <;>
    simp [physical]

/-- The two literal _ffd_levelG assembly guards retain the entire ms tuple. -/
def markedTowerRefinedAssemblyRawAccepted (forcedMask : Nat) (present : Bool)
    (key : MarkedTowerRefinedAssemblyRawKey) : Prop :=
  key.2.1 &&& forcedMask=forcedMask ∧
    markedTowerLevelLiteralAssemblyGuard present (key.1,key.2.2.1,key.2.2.2.1)=true

noncomputable def markedTowerRefinedAssemblyFilteredRawQuery
    (c f allowed forced : Nat) (present : Bool) (wanted : MarkedTowerRefinedAssemblyRawKey) : Int :=
  if markedTowerRefinedAssemblyRawAccepted forced present wanted then
    markedTowerRefinedAssemblyDPRawQuery c f allowed present wanted else 0

theorem marked_tower_assembly_refined_raw_ENTIRE_physical_guard {c f : Nat}
    (data : LevelAssemblyData (Fin c) (Fin f)) (ret : Option (Fin f))
    (escape : LevelFreeEscapeBits (finListing c) (finListing f) data ret)
    (forced : Fin c → Bool) :
    markedTowerRefinedAssemblyRawAccepted (markedTowerLevelLiteralPackedMask (List.ofFn forced)) ret.isSome
      (markedTowerAssemblyPhysicalRefinedRawKey data ret escape) ↔
      ∀ i,forced i=true → data.focus i=none := by
  have guard : markedTowerLevelLiteralAssemblyGuard ret.isSome
      (levelAssemblyPlainKey (finListing c) (finListing f) data ret)=true := by
    cases ret <;> simp [markedTowerLevelLiteralAssemblyGuard,levelAssemblyPlainKey]
  change (_ ∧ markedTowerLevelLiteralAssemblyGuard ret.isSome
    (levelAssemblyPlainKey (finListing c) (finListing f) data ret)=true) ↔ _
  rw [guard]
  simp only [and_true]
  change (markedTowerLevelLiteralPackedMask (List.ofFn (fun i => decide (data.focus i=none))) &&&
    markedTowerLevelLiteralPackedMask (List.ofFn forced)=markedTowerLevelLiteralPackedMask (List.ofFn forced)) ↔ _
  rw [marked_tower_level_packed_mask_ENTIRE_forced_filter,level_forced_exit_mask_check]
  simp only [decide_eq_true_eq]

/-- The genuine refined engine, complete packed key and BOTH production
filters count exactly the independent assemblies with the required exits. -/
theorem marked_tower_refined_assembly_ENTIRE_filtered_raw_coefficient
    (c f allowed : Nat) (ret : Option (Fin f)) (forced : Fin c → Bool)
    (wanted : MarkedTowerRefinedAssemblyRawKey) :
    markedTowerRefinedAssemblyFilteredRawQuery c f allowed
      (markedTowerLevelLiteralPackedMask (List.ofFn forced)) ret.isSome wanted=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
          (fun escape => if markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape=wanted ∧
              (∀ i,forced i=true → assembly.val.focus i=none)
            then (1 : Int) else 0)).sum)).sum := by
  let accepted := markedTowerRefinedAssemblyRawAccepted
    (markedTowerLevelLiteralPackedMask (List.ofFn forced)) ret.isSome wanted
  have each (assembly : LevelAssembly (Fin c) (Fin f) (fun i => allowed.testBit i.val=true) ret)
      (escape : LevelFreeEscapeBits (finListing c) (finListing f) assembly.val ret) :
      (if accepted then
        (if markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape=wanted then (1 : Int) else 0) else 0)=
      if markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape=wanted ∧
        (∀ i,forced i=true → assembly.val.focus i=none) then 1 else 0 := by
    by_cases same : markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape=wanted
    · have actual := marked_tower_assembly_refined_raw_ENTIRE_physical_guard assembly.val ret escape forced
      rw [same] at actual
      change accepted ↔ _ at actual
      by_cases exits : ∀ i,forced i=true → assembly.val.focus i=none
      · rw [ite_eq_left (actual.mpr exits),ite_eq_left same,ite_eq_left ⟨same,exits⟩]
      · have absent : ¬accepted := fun hit => exits (actual.mp hit)
        simp only [same,absent,exits,ite_false,true_and]
    · by_cases hit : accepted <;> simp only [same,hit,false_and,ite_true,ite_false]
  unfold markedTowerRefinedAssemblyFilteredRawQuery
  rw [marked_tower_refined_assembly_ENTIRE_raw_coefficient]
  change (if accepted then _ else 0)=_
  by_cases hit : accepted
  · rw [ite_eq_left hit]
    apply congrArg List.sum
    apply List.map_congr_left
    intro assembly _
    apply congrArg List.sum
    apply List.map_congr_left
    intro escape _
    simpa only [hit,ite_true] using each assembly escape
  · rw [ite_eq_right hit]
    symm
    refine Eq.trans ?_ (sum_map_zero_integer
      (levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements)
    apply congrArg List.sum
    apply List.map_congr_left
    intro assembly _
    refine Eq.trans ?_ (sum_map_zero_integer
      (levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements)
    apply congrArg List.sum
    apply List.map_congr_left
    intro escape _
    exact (each assembly escape).symm.trans (ite_eq_right hit)

end ReducibleFlow.Formal


/-! Complete physical refined slot routing and original recursive key fibers. -/

namespace ReducibleFlow.Formal
open Classical
universe u

/-- The complete free-position word in a flat level, read on physical labels. -/
noncomputable def markedTowerFlatRefinedFreeWord {V : Type u}
    (vertices : FiniteListing V) (E : V → V → Prop) (h : V)
    (seeds : V → Prop) (ret : Option V) : List (Nat×Bool) :=
  ((vertices.elements.filter (fun a => decide (ret≠some a ∧ a≠h ∧ ¬seeds a))).map
    (fun a => (levelActualNonReturnDegree vertices E ret a,levelActualReturnShot E ret a))).mergeSort
      markedTowerLevelRawChildLE

theorem marked_tower_flat_refined_free_word_ENTIRE_count {V : Type u}
    (vertices : FiniteListing V) (E : V → V → Prop) (h : V)
    (seeds : V → Prop) (ret : Option V) (tag : Nat×Bool) :
    (markedTowerFlatRefinedFreeWord vertices E h seeds ret).count tag=
      selectionSize vertices.elements (fun a => ret≠some a ∧ a≠h ∧ ¬seeds a ∧
        (levelActualNonReturnDegree vertices E ret a,levelActualReturnShot E ret a)=tag) := by
  rw [markedTowerFlatRefinedFreeWord,(List.mergeSort_perm _ _).count_eq,
    marked_tower_refined_word_ENTIRE_filtered_count]
  apply congrArg (selectionSize vertices.elements)
  funext a
  simp only [decide_eq_true_eq,and_assoc]

theorem marked_tower_flat_ENTIRE_singleton_hierarchy_position {V : Type u}
    (vertices : FiniteListing V) {E : V → V → Prop} {h a : V}
    (strong : Strong E) (flat : Acyclic (deleteVertex E h)) (different : a≠h) :
    HierarchyDescent E (fun _ => True) h (fun b => b=a) a := by
  have hierarchy := (hierarchy_characterization vertices.elements vertices.complete (strong h)).mp
    (flat_root_reducible vertices.elements vertices.complete (strong h) flat)
  have actual : Acyclic (deleteVertex (inside E (fun _ => True)) h) := by
    simpa only [inside_true_eq] using flat
  have singleton : ChildRegion E (fun _ => True) h a=(fun b => b=a) := by
    funext b
    apply propext
    constructor
    · intro member
      exact (acyclic_same_scc_eq actual member.2.2).symm
    · intro same
      subst b
      exact ⟨trivial,different,sameSCC_refl _ _⟩
  cases hierarchy with
  | node rootIn entry header headerIn children =>
    have point : header a=a := by
      have member := headerIn a trivial different
      rw [singleton] at member
      exact member
    have descent : HierarchyDescent E (fun _ => True) h
        (ChildRegion E (fun _ => True) h a) (header a) :=
      .child .self trivial different (headerIn a trivial different) (children a trivial different)
    rwa [singleton,point] at descent

theorem marked_tower_original_flat_ENTIRE_inflatable_word {V : Type u} {h : V}
    {seeds : V → Prop} {ret : Option V} (vertices : FiniteListing V)
    (graph : LevelMarkedFlatGraph V h seeds ret) :
    markedTowerRefinedInflatableWord vertices graph.val h seeds ret=
      markedTowerFlatRefinedFreeWord vertices graph.val h seeds ret := by
  let original := fun a => ret≠some a ∧ a≠h ∧ ¬seeds a ∧
    HierarchyDescent graph.val (fun _ => True) h (fun b => b=a) a
  let physical := fun a => ret≠some a ∧ a≠h ∧ ¬seeds a
  have positions (a : V) : original a ↔ physical a := by
    constructor
    · intro member
      exact ⟨member.1,member.2.1,member.2.2.1⟩
    · intro member
      exact ⟨member.1,member.2.1,member.2.2,
        marked_tower_flat_ENTIRE_singleton_hierarchy_position vertices graph.property.strong
          graph.property.flat member.2.1⟩
  have perm := (label_iso_listing_permutation (subtypeListing vertices original)
    (subtypeListing vertices physical)
    (markedSubtypeLabels (⟨id,id,fun _ => rfl,fun _ => rfl⟩ : LabelIso V V)
      original physical (fun a => (positions a).symm))).map
        (fun a => (levelActualNonReturnDegree vertices graph.val ret a.val,
          levelActualReturnShot graph.val ret a.val))
  rw [List.map_map] at perm
  have physicalWord : (subtypeListing vertices physical).elements.map
      (fun a => (levelActualNonReturnDegree vertices graph.val ret a.val,
        levelActualReturnShot graph.val ret a.val))=
      (vertices.elements.filter (fun a => decide (physical a))).map
        (fun a => (levelActualNonReturnDegree vertices graph.val ret a,levelActualReturnShot graph.val ret a)) := by
    have values := congrArg (List.map (fun a =>
      (levelActualNonReturnDegree vertices graph.val ret a,levelActualReturnShot graph.val ret a)))
      (subtype_listing_values vertices physical)
    rw [List.map_map] at values
    apply values.trans
    apply congrArg (List.map _)
    apply List.filter_congr
    intro a _
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq])
  unfold markedTowerRefinedInflatableWord markedTowerFlatRefinedFreeWord
  apply (marked_tower_source_child_sort_ENTIRE_permutation _ _).mpr
  exact perm.trans (List.Perm.of_eq physicalWord)

section PhysicalConeWords
variable {V : Type u} {h : V}
    (vertices : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V)
    (spec : LevelMarkedDecorationSpec vertices partition data seeds ret)

/-- The mapped portal entry is appended only for a genuine free entry.
All recursive interior positions and their return flags are retained. -/
noncomputable def markedTowerConeMappedRefinedFreeWord (c : LevelPartialRoot partition) : List (Nat×Bool) :=
  (markedTowerFlatRefinedFreeWord (levelPartialFiberListing vertices partition c) (data.content c)
      (data.root c) (levelPartialContentSeeds partition data seeds c) (levelPartialContentReturn partition ret c) ++
    if seeds c.val then [] else [levelConeChildRootKey vertices partition data ret c]).mergeSort
      markedTowerLevelRawChildLE

include spec in
theorem marked_tower_cone_mapped_ENTIRE_refined_free_histogram
    (c : LevelPartialRoot partition) (tag : Nat×Bool) :
    (markedTowerConeMappedRefinedFreeWord vertices partition data seeds ret c).count tag=
      selectionSize (levelPartialFiberListing vertices partition c).elements
        (fun a => ret≠some a.val ∧ ¬seeds a.val ∧
          (levelActualNonReturnDegree vertices (levelPartialGraftRelation partition data) ret a.val,
            levelActualReturnShot (levelPartialGraftRelation partition data) ret a.val)=tag) := by
  let fiber := levelPartialFiberListing vertices partition c
  let selected := fun a : LevelPartialFiber partition c => ret≠some a.val ∧ ¬seeds a.val ∧
    (levelActualNonReturnDegree vertices (levelPartialGraftRelation partition data) ret a.val,
      levelActualReturnShot (levelPartialGraftRelation partition data) ret a.val)=tag
  have split := selection_size_test_partition fiber.elements selected (fun a => a=data.root c)
  have interior : (fun a : LevelPartialFiber partition c => ¬a=data.root c ∧ selected a)=
      (fun a => levelPartialContentReturn partition ret c≠some a ∧ a≠data.root c ∧
        ¬levelPartialContentSeeds partition data seeds c a ∧
        (levelActualNonReturnDegree fiber (data.content c) (levelPartialContentReturn partition ret c) a,
          levelActualReturnShot (data.content c) (levelPartialContentReturn partition ret c) a)=tag) := by
    funext a
    apply propext
    constructor
    · rintro ⟨nonroot,nonret,unmarked,key⟩
      refine ⟨(not_congr (level_partial_content_return_some_iff partition ret c a)).mpr nonret,
        nonroot,fun marked => unmarked marked.1,?_⟩
      exact (level_marked_interior_refined_key vertices partition data seeds ret spec c a nonroot).symm.trans key
    · rintro ⟨nonret,nonroot,unmarked,key⟩
      refine ⟨nonroot,(not_congr (level_partial_content_return_some_iff partition ret c a)).mp nonret,
        fun marked => unmarked ⟨marked,nonroot⟩,?_⟩
      exact (level_marked_interior_refined_key vertices partition data seeds ret spec c a nonroot).trans key
  have root := selection_size_at_point fiber (data.root c) selected
  have value : (data.root c).val=c.val := congrArg Subtype.val (spec.roots c)
  have atRoot : selected (data.root c) ↔ ¬seeds c.val ∧ levelConeChildRootKey vertices partition data ret c=tag := by
    dsimp only [selected]
    rw [value,level_marked_root_refined_key vertices partition data seeds ret spec c]
    change (ret≠some c.val ∧ ¬seeds c.val ∧ levelConeChildRootKey vertices partition data ret c=tag) ↔ _
    exact ⟨fun member => member.2,fun member =>
      ⟨level_marked_root_not_return vertices partition data seeds ret spec c,member⟩⟩
  have rootCount : selectionSize fiber.elements (fun a => a=data.root c ∧ selected a)=
      if ¬seeds c.val ∧ levelConeChildRootKey vertices partition data ret c=tag then 1 else 0 := by
    rw [root]
    by_cases hit : ¬seeds c.val ∧ levelConeChildRootKey vertices partition data ret c=tag <;>
      simp [atRoot,hit,bitValue]
  rw [interior,rootCount,←marked_tower_flat_refined_free_word_ENTIRE_count] at split
  rw [markedTowerConeMappedRefinedFreeWord,(List.mergeSort_perm _ _).count_eq,List.count_append]
  rw [split]
  by_cases marked : seeds c.val <;> by_cases same : levelConeChildRootKey vertices partition data ret c=tag <;>
    simp [marked,same,fiber]

include spec in
theorem marked_tower_flat_graft_ENTIRE_refined_free_word :
    markedTowerFlatRefinedFreeWord vertices (levelPartialGraftRelation partition data) h seeds ret=
      (((levelPartialRootListing vertices partition).elements.flatMap
          (markedTowerConeMappedRefinedFreeWord vertices partition data seeds ret)) ++
        markedTowerAssemblyPhysicalRefinedWord (levelPartialRootListing vertices partition)
          (levelPartialFreeListing vertices partition) data.assembly (levelPartialAssemblyReturn partition ret)
            ⟨data.freeEscape,spec.freeEscape⟩).mergeSort markedTowerLevelRawChildLE := by
  apply (marked_tower_source_child_sort_ENTIRE_permutation _ _).mpr
  apply List.perm_iff_count.mpr
  intro tag
  rw [marked_tower_refined_word_ENTIRE_filtered_count]
  have split := level_partial_vertex_selection_split vertices partition (fun a =>
    ret≠some a ∧ a≠h ∧ ¬seeds a ∧
      (levelActualNonReturnDegree vertices (levelPartialGraftRelation partition data) ret a,
        levelActualReturnShot (levelPartialGraftRelation partition data) ret a)=tag)
  have cones : ((levelPartialRootListing vertices partition).elements.map (fun c =>
      selectionSize (levelPartialFiberListing vertices partition c).elements (fun a =>
        ret≠some a.val ∧ a.val≠h ∧ ¬seeds a.val ∧
          (levelActualNonReturnDegree vertices (levelPartialGraftRelation partition data) ret a.val,
            levelActualReturnShot (levelPartialGraftRelation partition data) ret a.val)=tag))).sum=
      ((levelPartialRootListing vertices partition).elements.map (fun c =>
        (markedTowerConeMappedRefinedFreeWord vertices partition data seeds ret c).count tag)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro c _
    rw [marked_tower_cone_mapped_ENTIRE_refined_free_histogram vertices partition data seeds ret spec]
    apply congrArg (selectionSize (levelPartialFiberListing vertices partition c).elements)
    funext a
    exact propext ⟨fun member => ⟨member.1,member.2.2⟩,fun member =>
      ⟨member.1,level_partial_fiber_nonentry partition c a,member.2⟩⟩
  have frees : selectionSize (levelPartialFreeListing vertices partition).elements (fun f =>
      ret≠some f.val ∧ f.val≠h ∧ ¬seeds f.val ∧
        (levelActualNonReturnDegree vertices (levelPartialGraftRelation partition data) ret f.val,
          levelActualReturnShot (levelPartialGraftRelation partition data) ret f.val)=tag)=
      levelAssemblyPhysicalHistogram (levelPartialRootListing vertices partition)
        (levelPartialFreeListing vertices partition) data.assembly (levelPartialAssemblyReturn partition ret)
          ⟨data.freeEscape,spec.freeEscape⟩ tag := by
    rw [levelAssemblyPhysicalHistogram]
    apply congrArg (selectionSize (levelPartialFreeListing vertices partition).elements)
    funext f
    have unmarked : ¬seeds f.val := fun marked => spec.covered f.val marked f.property.2
    rw [level_marked_free_refined_key vertices partition data seeds ret spec]
    apply propext
    constructor
    · rintro ⟨nonret,_nonroot,_unmarked,key⟩
      exact ⟨(not_congr (level_partial_return_flag_some_iff partition ret f)).mpr nonret,key⟩
    · rintro ⟨nonret,key⟩
      exact ⟨(not_congr (level_partial_return_flag_some_iff partition ret f)).mp nonret,
        f.property.1,unmarked,key⟩
  rw [cones,frees] at split
  simp only [ne_self_iff_false,false_and,and_false,ite_false,Nat.zero_add] at split
  have counts : ∀ roots : List (LevelPartialRoot partition),
      (roots.flatMap (markedTowerConeMappedRefinedFreeWord vertices partition data seeds ret)).count tag=
        (roots.map (fun c => (markedTowerConeMappedRefinedFreeWord vertices partition data seeds ret c).count tag)).sum := by
    intro roots
    induction roots with
    | nil => rfl
    | cons c roots ih => simp only [List.flatMap_cons,List.count_append,List.map_cons,List.sum_cons,ih]
  rw [List.count_append,counts,
    marked_tower_assembly_refined_word_ENTIRE_histogram]
  simpa only [decide_eq_true_eq,and_assoc] using split

end PhysicalConeWords

/-- Child slots retain every actual degree and return-shot pair. -/
noncomputable def markedTowerFlatRefinedChildWord {V : Type u}
    (vertices : FiniteListing V) (E : V → V → Prop) (h : V)
    (children : V → Prop) (ret : Option V) : List (Nat×Bool) :=
  ((vertices.elements.filter (fun a => decide (children a ∧ a≠h))).map
    (fun a => (levelActualNonReturnDegree vertices E ret a,levelActualReturnShot E ret a))).mergeSort
      markedTowerLevelRawChildLE

/-- In the refined engine only marked vertices contribute hard shooters;
free shooters stay in their individual degree/shot pairs. -/
noncomputable def markedTowerFlatRefinedHardShooters {V : Type u}
    (vertices : FiniteListing V) (E : V → V → Prop) (h : V)
    (marks : V → Prop) (ret : Option V) : Nat :=
  selectionSize vertices.elements (fun a => marks a ∧ a≠h ∧ levelActualReturnShot E ret a=true)

theorem marked_tower_flat_refined_child_word_ENTIRE_count {V : Type u}
    (vertices : FiniteListing V) (E : V → V → Prop) (h : V)
    (children : V → Prop) (ret : Option V) (tag : Nat×Bool) :
    (markedTowerFlatRefinedChildWord vertices E h children ret).count tag=
      selectionSize vertices.elements (fun a => children a ∧ a≠h ∧
        (levelActualNonReturnDegree vertices E ret a,levelActualReturnShot E ret a)=tag) := by
  rw [markedTowerFlatRefinedChildWord,(List.mergeSort_perm _ _).count_eq,
    marked_tower_refined_word_ENTIRE_filtered_count]
  apply congrArg (selectionSize vertices.elements)
  funext a
  simp only [decide_eq_true_eq,and_assoc]

section RefinedPhysicalColors
variable {V : Type u} {h : V}
    (vertices : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (marks children : V → Prop) (ret : Option V)
    (spec : LevelMarkedDecorationSpec vertices partition data (fun a => marks a ∨ children a) ret)

/-- The child branch appends its portal pair in the same order as _ffd_mapped_slot.
The parent slot product subsequently sorts the entire child word. -/
noncomputable def markedTowerConeMappedRefinedChildWord (c : LevelPartialRoot partition) : List (Nat×Bool) :=
  markedTowerFlatRefinedChildWord (levelPartialFiberListing vertices partition c) (data.content c)
    (data.root c) (fun a => children a.val) (levelPartialContentReturn partition ret c) ++
      if children c.val then [levelConeChildRootKey vertices partition data ret c] else []

noncomputable def markedTowerConeMappedRefinedHardShooters (c : LevelPartialRoot partition) : Nat :=
  markedTowerFlatRefinedHardShooters (levelPartialFiberListing vertices partition c) (data.content c)
    (data.root c) (fun a => marks a.val) (levelPartialContentReturn partition ret c) +
      if marks c.val then bitValue (levelConeContentReturnShot partition data ret c) else 0

include spec in
theorem marked_tower_cone_mapped_ENTIRE_refined_child_histogram
    (c : LevelPartialRoot partition) (tag : Nat×Bool) :
    (markedTowerConeMappedRefinedChildWord vertices partition data children ret c).count tag=
      selectionSize (levelPartialFiberListing vertices partition c).elements (fun a => children a.val ∧
        (levelActualNonReturnDegree vertices (levelPartialGraftRelation partition data) ret a.val,
          levelActualReturnShot (levelPartialGraftRelation partition data) ret a.val)=tag) := by
  rw [markedTowerConeMappedRefinedChildWord,List.count_append,
    marked_tower_flat_refined_child_word_ENTIRE_count,
    level_marked_fiber_child_key_histogram vertices partition data (fun a => marks a ∨ children a) ret spec]
  change _ + _ = _ + _
  congr 1
  by_cases child : children c.val <;> by_cases same : levelConeChildRootKey vertices partition data ret c=tag <;>
    simp [child,same,bitValue]

include spec in
theorem marked_tower_cone_mapped_ENTIRE_refined_hard_shooters
    (c : LevelPartialRoot partition) :
    markedTowerConeMappedRefinedHardShooters vertices partition data marks ret c=
      selectionSize (levelPartialFiberListing vertices partition c).elements (fun a => marks a.val ∧
        levelActualReturnShot (levelPartialGraftRelation partition data) ret a.val=true) := by
  let fiber := levelPartialFiberListing vertices partition c
  let selected := fun a : LevelPartialFiber partition c => marks a.val ∧
    levelActualReturnShot (levelPartialGraftRelation partition data) ret a.val=true
  have split := selection_size_test_partition fiber.elements selected (fun a => a=data.root c)
  have interior : (fun a : LevelPartialFiber partition c => ¬a=data.root c ∧ selected a)=
      (fun a => marks a.val ∧ a≠data.root c ∧
        levelActualReturnShot (data.content c) (levelPartialContentReturn partition ret c) a=true) := by
    funext a
    apply propext
    constructor
    · rintro ⟨nonroot,marked,shot⟩
      exact ⟨marked,nonroot,(congrArg Prod.snd
        (level_marked_interior_refined_key vertices partition data (fun a => marks a ∨ children a) ret spec c a nonroot)).symm.trans shot⟩
    · rintro ⟨marked,nonroot,shot⟩
      exact ⟨nonroot,marked,(congrArg Prod.snd
        (level_marked_interior_refined_key vertices partition data (fun a => marks a ∨ children a) ret spec c a nonroot)).trans shot⟩
  have root := selection_size_at_point fiber (data.root c) selected
  have value : (data.root c).val=c.val := congrArg Subtype.val (spec.roots c)
  have atRoot : selected (data.root c) ↔ marks c.val ∧ levelConeContentReturnShot partition data ret c=true := by
    dsimp only [selected]
    rw [value]
    have key := congrArg Prod.snd
      (level_marked_root_refined_key vertices partition data (fun a => marks a ∨ children a) ret spec c)
    change levelActualReturnShot (levelPartialGraftRelation partition data) ret c.val=
      levelConeContentReturnShot partition data ret c at key
    rw [key]
  have rootCount : selectionSize fiber.elements (fun a => a=data.root c ∧ selected a)=
      if marks c.val then bitValue (levelConeContentReturnShot partition data ret c) else 0 := by
    rw [root]
    by_cases marked : marks c.val <;> cases shot : levelConeContentReturnShot partition data ret c <;>
      simp [atRoot,marked,shot,bitValue]
  rw [interior,rootCount] at split
  exact split.symm

include spec in
theorem marked_tower_flat_graft_ENTIRE_refined_child_word
    (childNonroot : ∀ a, children a → a≠h) :
    markedTowerFlatRefinedChildWord vertices (levelPartialGraftRelation partition data) h children ret=
      ((levelPartialRootListing vertices partition).elements.flatMap
        (markedTowerConeMappedRefinedChildWord vertices partition data children ret)).mergeSort
          markedTowerLevelRawChildLE := by
  apply (marked_tower_source_child_sort_ENTIRE_permutation _ _).mpr
  apply List.perm_iff_count.mpr
  intro tag
  rw [marked_tower_refined_word_ENTIRE_filtered_count]
  have original : selectionSize vertices.elements (fun a => decide (children a ∧ a≠h)=true ∧
      (levelActualNonReturnDegree vertices (levelPartialGraftRelation partition data) ret a,
        levelActualReturnShot (levelPartialGraftRelation partition data) ret a)=tag)=
      levelActualChildKeyHistogram vertices (levelPartialGraftRelation partition data) ret children tag := by
    apply congrArg (selectionSize vertices.elements)
    funext a
    apply propext
    simp only [decide_eq_true_eq]
    exact ⟨fun member => ⟨member.1.1,member.2⟩,
      fun member => ⟨⟨member.1,childNonroot a member.1⟩,member.2⟩⟩
  rw [original,level_marked_child_key_histogram_convolution vertices partition data
    (fun a => marks a ∨ children a) ret spec children (fun _ child => Or.inr child)]
  have counts : ∀ roots : List (LevelPartialRoot partition),
      (roots.flatMap (markedTowerConeMappedRefinedChildWord vertices partition data children ret)).count tag=
        (roots.map (fun c => (markedTowerConeMappedRefinedChildWord vertices partition data children ret c).count tag)).sum := by
    intro roots
    induction roots with
    | nil => rfl
    | cons c roots ih => simp only [List.flatMap_cons,List.count_append,List.map_cons,List.sum_cons,ih]
  rw [counts]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  rw [marked_tower_cone_mapped_ENTIRE_refined_child_histogram vertices partition data marks children ret spec,
    level_marked_fiber_child_key_histogram vertices partition data (fun a => marks a ∨ children a) ret spec]

include spec in
theorem marked_tower_flat_graft_ENTIRE_refined_hard_shooters
    (markNonroot : ∀ a, marks a → a≠h) :
    markedTowerFlatRefinedHardShooters vertices (levelPartialGraftRelation partition data) h marks ret=
      ((levelPartialRootListing vertices partition).elements.map
        (markedTowerConeMappedRefinedHardShooters vertices partition data marks ret)).sum := by
  have total := level_partial_color_conservation vertices partition
    (fun a => marks a ∧ levelActualReturnShot (levelPartialGraftRelation partition data) ret a=true)
    (fun a selected => spec.covered a (Or.inl selected.1))
  have original : (fun a => marks a ∧ a≠h ∧ levelActualReturnShot (levelPartialGraftRelation partition data) ret a=true)=
      (fun a => marks a ∧ levelActualReturnShot (levelPartialGraftRelation partition data) ret a=true) := by
    funext a
    exact propext ⟨fun member => ⟨member.1,member.2.2⟩,
      fun member => ⟨member.1,markNonroot a member.1,member.2⟩⟩
  rw [markedTowerFlatRefinedHardShooters,original,total]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  exact (marked_tower_cone_mapped_ENTIRE_refined_hard_shooters vertices partition data marks children ret spec c).symm

end RefinedPhysicalColors

/-- The complete degree-refined level key, including all free-position pairs. -/
abbrev MarkedTowerRefinedLevelRawKey := Nat × Bool × List (Nat×Bool) × Nat × List (Nat×Bool)
abbrev MarkedTowerRefinedMappedSlotKey := List (Nat×Bool) × Nat × List (Nat×Bool)

noncomputable def markedTowerFlatRefinedLevelRawKey {V : Type u}
    (vertices : FiniteListing V) (E : V → V → Prop) (h : V)
    (marks children : V → Prop) (ret : Option V) : MarkedTowerRefinedLevelRawKey :=
  (bipartiteOutDegree vertices E h,levelActualReturnShot E ret h,
    markedTowerFlatRefinedChildWord vertices E h children ret,
    markedTowerFlatRefinedHardShooters vertices E h marks ret,
    markedTowerFlatRefinedFreeWord vertices E h (fun a => marks a ∨ children a) ret)

/-- The literal three-color refined mapping, including its unsorted child append. -/
def markedTowerRefinedLiteralMappedSlotKey (color : LevelSlotRootColor)
    (input : MarkedTowerRefinedLevelRawKey) (escape : Bool) : MarkedTowerRefinedMappedSlotKey :=
  let root := (input.1-bitValue input.2.1+bitValue escape,input.2.1)
  match color with
  | .child => (input.2.2.1++[root],input.2.2.2.1,input.2.2.2.2)
  | .mark => (input.2.2.1,input.2.2.2.1+bitValue input.2.1,input.2.2.2.2)
  | .filler => (input.2.2.1,input.2.2.2.1,
      (input.2.2.2.2++[root]).mergeSort markedTowerLevelRawChildLE)

noncomputable def markedTowerPhysicalRootColor {V : Type u} (marks children : V → Prop) (a : V) : LevelSlotRootColor :=
  if marks a then .mark else if children a then .child else .filler

theorem marked_tower_flat_refined_free_word_ENTIRE_entry_seed_removal {V : Type u}
    (vertices : FiniteListing V) (E : V → V → Prop) (h : V) (seeds : V → Prop) (ret : Option V) :
    markedTowerFlatRefinedFreeWord vertices E h (fun a => seeds a ∧ a≠h) ret=
      markedTowerFlatRefinedFreeWord vertices E h seeds ret := by
  unfold markedTowerFlatRefinedFreeWord
  congr 2
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨nonret,nonroot,unmarked⟩
    exact ⟨nonret,nonroot,fun marked => unmarked ⟨marked,nonroot⟩⟩
  · rintro ⟨nonret,nonroot,unmarked⟩
    exact ⟨nonret,nonroot,fun marked => unmarked marked.1⟩

theorem marked_tower_flat_refined_free_word_ENTIRE_sorted {V : Type u}
    (vertices : FiniteListing V) (E : V → V → Prop) (h : V) (seeds : V → Prop) (ret : Option V) :
    (markedTowerFlatRefinedFreeWord vertices E h seeds ret).mergeSort markedTowerLevelRawChildLE=
      markedTowerFlatRefinedFreeWord vertices E h seeds ret := by
  apply (marked_tower_source_child_sort_ENTIRE_permutation _ _).mpr
  exact List.mergeSort_perm _ _

section CompleteRefinedSlot
variable {V : Type u} {h : V}
    (vertices : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (marks children : V → Prop) (ret : Option V)
    (spec : LevelMarkedDecorationSpec vertices partition data (fun a => marks a ∨ children a) ret)

theorem marked_tower_cone_mapped_ENTIRE_refined_literal_key
    (disjoint : ∀ a,marks a → ¬children a) (c : LevelPartialRoot partition) :
    markedTowerRefinedLiteralMappedSlotKey (markedTowerPhysicalRootColor marks children c.val)
      (markedTowerFlatRefinedLevelRawKey (levelPartialFiberListing vertices partition c) (data.content c)
        (data.root c) (fun a => marks a.val) (fun a => children a.val)
          (levelPartialContentReturn partition ret c)) (data.ownEscape c)=
      (markedTowerConeMappedRefinedChildWord vertices partition data children ret c,
        markedTowerConeMappedRefinedHardShooters vertices partition data marks ret c,
        markedTowerConeMappedRefinedFreeWord vertices partition data (fun a => marks a ∨ children a) ret c) := by
  have shot : levelActualReturnShot (data.content c) (levelPartialContentReturn partition ret c) (data.root c)=
      levelConeContentReturnShot partition data ret c := by
    unfold levelActualReturnShot levelConeContentReturnShot
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact exists_congr (fun a => and_congr (level_partial_content_return_some_iff partition ret c a) Iff.rfl)
  have free : markedTowerFlatRefinedFreeWord (levelPartialFiberListing vertices partition c) (data.content c)
      (data.root c) (levelPartialContentSeeds partition data (fun a => marks a ∨ children a) c)
        (levelPartialContentReturn partition ret c)=
      markedTowerFlatRefinedFreeWord (levelPartialFiberListing vertices partition c) (data.content c)
        (data.root c) (fun a => marks a.val ∨ children a.val) (levelPartialContentReturn partition ret c) :=
    marked_tower_flat_refined_free_word_ENTIRE_entry_seed_removal _ _ _ _ _
  unfold markedTowerPhysicalRootColor markedTowerRefinedLiteralMappedSlotKey
    markedTowerFlatRefinedLevelRawKey markedTowerConeMappedRefinedChildWord
    markedTowerConeMappedRefinedHardShooters markedTowerConeMappedRefinedFreeWord
  rw [free,shot]
  change (match (if marks c.val then LevelSlotRootColor.mark else if children c.val then .child else .filler) with
    | .child => _
    | .mark => _
    | .filler => _) = _
  by_cases marked : marks c.val
  · have nonchild := disjoint c.val marked
    simp only [marked,nonchild,true_or,ite_true,ite_false,List.append_nil,
      marked_tower_flat_refined_free_word_ENTIRE_sorted]
  · by_cases child : children c.val
    · simp only [marked,child,false_or,ite_true,ite_false,List.append_nil,Nat.add_zero,
        marked_tower_flat_refined_free_word_ENTIRE_sorted]
      rfl
    · simp only [marked,child,or_self,ite_false,List.append_nil,Nat.add_zero]
      rfl

include spec in
/-- Every physical coordinate of the refined parent key is the complete
child-slot product and genuine assembly coordinate, for arbitrary independent
valid data. No recursive word or color grammar is supplied as a hypothesis. -/
theorem marked_tower_flat_graft_ENTIRE_refined_level_key
    (colors : LevelSlotColorSpec h marks children ret) :
    let roots := levelPartialRootListing vertices partition
    let frees := levelPartialFreeListing vertices partition
    let mapped := fun c => markedTowerRefinedLiteralMappedSlotKey
      (markedTowerPhysicalRootColor marks children c.val)
      (markedTowerFlatRefinedLevelRawKey (levelPartialFiberListing vertices partition c) (data.content c)
        (data.root c) (fun a => marks a.val) (fun a => children a.val)
          (levelPartialContentReturn partition ret c)) (data.ownEscape c)
    let plain := levelAssemblyPlainKey roots frees data.assembly (levelPartialAssemblyReturn partition ret)
    markedTowerFlatRefinedLevelRawKey vertices (levelPartialGraftRelation partition data) h marks children ret=
      (plain.1,plain.2.2,(roots.elements.flatMap (fun c => (mapped c).1)).mergeSort markedTowerLevelRawChildLE,
        (roots.elements.map (fun c => (mapped c).2.1)).sum,
        ((roots.elements.flatMap (fun c => (mapped c).2.2)) ++
          markedTowerAssemblyPhysicalRefinedWord roots frees data.assembly (levelPartialAssemblyReturn partition ret)
            ⟨data.freeEscape,spec.freeEscape⟩).mergeSort markedTowerLevelRawChildLE) := by
  dsimp only
  have mapped := fun c => marked_tower_cone_mapped_ENTIRE_refined_literal_key
    vertices partition data marks children ret colors.disjoint c
  simp only [mapped]
  have entry := level_marked_entry_key vertices partition data (fun a => marks a ∨ children a) ret spec
  have degree := congrArg Prod.fst entry
  have shot := congrArg Prod.snd entry
  dsimp only at degree shot
  unfold markedTowerFlatRefinedLevelRawKey
  rw [degree,shot,
    marked_tower_flat_graft_ENTIRE_refined_child_word vertices partition data marks children ret spec colors.childNonroot,
    marked_tower_flat_graft_ENTIRE_refined_hard_shooters vertices partition data marks children ret spec colors.markNonroot,
    marked_tower_flat_graft_ENTIRE_refined_free_word vertices partition data (fun a => marks a ∨ children a) ret spec]

end CompleteRefinedSlot

/-- The exact parent combination used after the complete mapped-slot product. -/
def markedTowerRefinedParentRawKey (entry : Nat×Bool)
    (slots : List MarkedTowerRefinedMappedSlotKey) (assemblyFree : List (Nat×Bool)) :
    MarkedTowerRefinedLevelRawKey :=
  (entry.1,entry.2,(slots.flatMap Prod.fst).mergeSort markedTowerLevelRawChildLE,
    (slots.map (fun slot => slot.2.1)).sum,
    (slots.flatMap (fun slot => slot.2.2)++assemblyFree).mergeSort markedTowerLevelRawChildLE)

noncomputable def markedTowerRefinedDecorationRawKey {V : Type u} {h : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (decoration : LevelMarkedDecoration vertices h (fun a => marks a ∨ children a) ret) :
    MarkedTowerRefinedLevelRawKey :=
  let partition := decoration.fst
  let data := decoration.snd.val
  let roots := levelPartialRootListing vertices partition
  let frees := levelPartialFreeListing vertices partition
  let plain := levelAssemblyPlainKey roots frees data.assembly (levelPartialAssemblyReturn partition ret)
  markedTowerRefinedParentRawKey (plain.1,plain.2.2)
    (roots.elements.map (fun c => markedTowerRefinedLiteralMappedSlotKey
      (markedTowerPhysicalRootColor marks children c.val)
      (markedTowerFlatRefinedLevelRawKey (levelPartialFiberListing vertices partition c) (data.content c)
        (data.root c) (fun a => marks a.val) (fun a => children a.val)
          (levelPartialContentReturn partition ret c)) (data.ownEscape c)))
    (markedTowerAssemblyPhysicalRefinedWord roots frees data.assembly (levelPartialAssemblyReturn partition ret)
      ⟨data.freeEscape,decoration.snd.property.freeEscape⟩)

/-- The original key uses hierarchy positions, rather than assuming its
inflatable positions have the desired flat grammar. -/
noncomputable def markedTowerOriginalRefinedLevelRawKey {V : Type u} {h : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) ret) : MarkedTowerRefinedLevelRawKey :=
  (bipartiteOutDegree vertices graph.val h,levelActualReturnShot graph.val ret h,
    markedTowerFlatRefinedChildWord vertices graph.val h children ret,
    markedTowerFlatRefinedHardShooters vertices graph.val h marks ret,
    markedTowerRefinedInflatableWord vertices graph.val h (fun a => marks a ∨ children a) ret)

theorem marked_tower_original_flat_ENTIRE_refined_physical_key {V : Type u} {h : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) ret) :
    markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph=
      markedTowerFlatRefinedLevelRawKey vertices graph.val h marks children ret := by
  unfold markedTowerOriginalRefinedLevelRawKey markedTowerFlatRefinedLevelRawKey
  rw [marked_tower_original_flat_ENTIRE_inflatable_word vertices graph]

theorem marked_tower_decoration_ENTIRE_refined_parent_key {V : Type u} {h : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (colors : LevelSlotColorSpec h marks children ret)
    (decoration : LevelMarkedDecoration vertices h (fun a => marks a ∨ children a) ret) :
    markedTowerOriginalRefinedLevelRawKey vertices marks children ret
        (levelMarkedDecorationGraph vertices h (fun a => marks a ∨ children a) ret decoration)=
      markedTowerRefinedDecorationRawKey vertices marks children ret decoration := by
  rw [marked_tower_original_flat_ENTIRE_refined_physical_key]
  change markedTowerFlatRefinedLevelRawKey vertices
    (levelPartialGraftRelation decoration.fst decoration.snd.val) h marks children ret=_
  have key := marked_tower_flat_graft_ENTIRE_refined_level_key vertices decoration.fst decoration.snd.val
    marks children ret decoration.snd.property colors
  simpa only [markedTowerRefinedDecorationRawKey,markedTowerRefinedParentRawKey,List.flatMap_map,List.map_map,Function.comp_def]
    using key

/-- EVERY original flat graph's entire hierarchy-defined key is obtained
from its actual recursive bodies, entry colors, portal bits and assembly. -/
theorem marked_tower_original_flat_ENTIRE_refined_parent_key {V : Type u} {h : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (colors : LevelSlotColorSpec h marks children ret)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) ret) :
    markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph=
      markedTowerRefinedDecorationRawKey vertices marks children ret (levelMarkedGraphDecoration vertices graph) := by
  have key := marked_tower_decoration_ENTIRE_refined_parent_key vertices marks children ret colors
    (levelMarkedGraphDecoration vertices graph)
  rwa [level_marked_graph_decoration_graph] at key

/-- BOTH independent graph/decoration inverses restrict to every FULL refined
key fiber, with its genuine original hierarchy-position word. -/
theorem marked_tower_original_flat_ENTIRE_refined_key_fiber_count {V : Type u} {h : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (colors : LevelSlotColorSpec h marks children ret) (wanted : MarkedTowerRefinedLevelRawKey) :
    selectionSize (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements
      (fun graph => markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph=wanted)=
    selectionSize (levelMarkedDecorationListing vertices h (fun a => marks a ∨ children a) ret).elements
      (fun decoration => markedTowerRefinedDecorationRawKey vertices marks children ret decoration=wanted) := by
  let iso : LabelIso (LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) ret)
      (LevelMarkedDecoration vertices h (fun a => marks a ∨ children a) ret) :=
    ⟨levelMarkedGraphDecoration vertices,levelMarkedDecorationGraph vertices h (fun a => marks a ∨ children a) ret,
      level_marked_graph_decoration_graph vertices,level_marked_decoration_graph_decoration vertices⟩
  apply selection_size_marked_relabel _ _ iso
  intro graph
  change (markedTowerRefinedDecorationRawKey vertices marks children ret (levelMarkedGraphDecoration vertices graph)=wanted) ↔ _
  rw [←marked_tower_original_flat_ENTIRE_refined_parent_key vertices marks children ret colors graph]

/-- The source's own-bit iterator contains the actual portal escape, including
the forced escape when all content out-neighbors are the return. -/
theorem marked_tower_decoration_ENTIRE_refined_mapped_own_bit {V : Type u} {h : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (decoration : LevelMarkedDecoration vertices h (fun a => marks a ∨ children a) ret)
    (c : LevelPartialRoot decoration.fst) :
    decoration.snd.val.ownEscape c ∈ markedTowerLevelMappedOwnBits
      (levelConeContentDegree vertices decoration.fst decoration.snd.val c,
        levelConeContentReturnShot decoration.fst decoration.snd.val ret c) := by
  apply (marked_tower_level_mapped_own_bits_ENTIRE_membership _ _).mpr
  intro zero
  apply level_marked_cone_escape_rule vertices decoration.fst decoration.snd.val
    (fun a => marks a ∨ children a) ret decoration.snd.property c
  intro edge
  have positive := (level_cone_nonreturn_out_iff_degree_positive vertices decoration.fst decoration.snd.val ret c).mp edge
  rw [←level_cone_content_degree_without_return] at positive
  rw [zero] at positive
  exact Nat.lt_irrefl _ positive


theorem marked_tower_flat_ENTIRE_refined_key_entry_color_removal {V : Type u}
    (vertices : FiniteListing V) (E : V → V → Prop) (h : V) (marks children : V → Prop) (ret : Option V) :
    markedTowerFlatRefinedLevelRawKey vertices E h (fun a => marks a ∧ a≠h) (fun a => children a ∧ a≠h) ret=
      markedTowerFlatRefinedLevelRawKey vertices E h marks children ret := by
  have child : markedTowerFlatRefinedChildWord vertices E h (fun a => children a ∧ a≠h) ret=
      markedTowerFlatRefinedChildWord vertices E h children ret := by
    unfold markedTowerFlatRefinedChildWord
    congr 2
    apply List.filter_congr
    intro a _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,and_assoc,and_self]
  have hard : markedTowerFlatRefinedHardShooters vertices E h (fun a => marks a ∧ a≠h) ret=
      markedTowerFlatRefinedHardShooters vertices E h marks ret := by
    apply congrArg (selectionSize vertices.elements)
    funext a
    exact propext ⟨fun member => ⟨member.1.1,member.1.2,member.2.2⟩,
      fun member => ⟨⟨member.1,member.2.1⟩,member.2⟩⟩
  have joined : (fun a => (marks a ∧ a≠h) ∨ (children a ∧ a≠h))=
      (fun a => (marks a ∨ children a) ∧ a≠h) := by
    funext a
    exact propext ⟨fun member => member.elim
      (fun m => ⟨Or.inl m.1,m.2⟩) (fun c => ⟨Or.inr c.1,c.2⟩),
      fun member => member.1.elim (fun m => Or.inl ⟨m,member.2⟩) (fun c => Or.inr ⟨c,member.2⟩)⟩
  unfold markedTowerFlatRefinedLevelRawKey
  rw [child,hard,joined,marked_tower_flat_refined_free_word_ENTIRE_entry_seed_removal]

/-- The recursive body is an ORIGINAL marked-flat graph with both root colors
removed, exactly as the recursive source decrements the selected entry color. -/
noncomputable def markedTowerRefinedRecursiveBody {V : Type u} {h : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (decoration : LevelMarkedDecoration vertices h (fun a => marks a ∨ children a) ret)
    (c : LevelPartialRoot decoration.fst) :
    LevelMarkedFlatGraph (LevelPartialFiber decoration.fst c) (decoration.snd.val.root c)
      (fun a => (marks a.val ∧ a≠decoration.snd.val.root c) ∨
        (children a.val ∧ a≠decoration.snd.val.root c)) (levelPartialContentReturn decoration.fst ret c) := by
  have seeds : (fun a : LevelPartialFiber decoration.fst c =>
      (marks a.val ∧ a≠decoration.snd.val.root c) ∨ (children a.val ∧ a≠decoration.snd.val.root c))=
      levelPartialContentSeeds decoration.fst decoration.snd.val (fun a => marks a ∨ children a) c := by
    funext a
    exact propext ⟨fun member => member.elim
      (fun m => ⟨Or.inl m.1,m.2⟩) (fun ch => ⟨Or.inr ch.1,ch.2⟩),
      fun member => member.1.elim (fun m => Or.inl ⟨m,member.2⟩) (fun ch => Or.inr ⟨ch,member.2⟩)⟩
  exact ⟨decoration.snd.val.content c,seeds ▸
    level_marked_recursive_content_spec vertices decoration.fst decoration.snd.val
      (fun a => marks a ∨ children a) ret decoration.snd.property c⟩

theorem marked_tower_refined_recursive_body_ENTIRE_original_key {V : Type u} {h : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (decoration : LevelMarkedDecoration vertices h (fun a => marks a ∨ children a) ret)
    (c : LevelPartialRoot decoration.fst) :
    markedTowerOriginalRefinedLevelRawKey (levelPartialFiberListing vertices decoration.fst c)
      (fun a => marks a.val ∧ a≠decoration.snd.val.root c)
      (fun a => children a.val ∧ a≠decoration.snd.val.root c) (levelPartialContentReturn decoration.fst ret c)
        (markedTowerRefinedRecursiveBody vertices marks children ret decoration c)=
      markedTowerFlatRefinedLevelRawKey (levelPartialFiberListing vertices decoration.fst c)
        (decoration.snd.val.content c) (decoration.snd.val.root c) (fun a => marks a.val)
        (fun a => children a.val) (levelPartialContentReturn decoration.fst ret c) := by
  rw [marked_tower_original_flat_ENTIRE_refined_physical_key]
  change markedTowerFlatRefinedLevelRawKey _ (decoration.snd.val.content c) _ _ _ _=_
  exact marked_tower_flat_ENTIRE_refined_key_entry_color_removal _ _ _ _ _ _

/-- The original entire key is the source's actual three-color mapping of
GENUINE recursively smaller original bodies, joined to the physical assembly. -/
theorem marked_tower_original_flat_ENTIRE_refined_recursive_key {V : Type u} {h : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (colors : LevelSlotColorSpec h marks children ret)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) ret) :
    let decoration := levelMarkedGraphDecoration vertices graph
    let partition := decoration.fst
    let data := decoration.snd.val
    let roots := levelPartialRootListing vertices partition
    let frees := levelPartialFreeListing vertices partition
    let plain := levelAssemblyPlainKey roots frees data.assembly (levelPartialAssemblyReturn partition ret)
    markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph=
      markedTowerRefinedParentRawKey (plain.1,plain.2.2)
        (roots.elements.map (fun c => markedTowerRefinedLiteralMappedSlotKey
          (markedTowerPhysicalRootColor marks children c.val)
          (markedTowerOriginalRefinedLevelRawKey (levelPartialFiberListing vertices partition c)
            (fun a => marks a.val ∧ a≠data.root c) (fun a => children a.val ∧ a≠data.root c)
            (levelPartialContentReturn partition ret c)
            (markedTowerRefinedRecursiveBody vertices marks children ret decoration c)) (data.ownEscape c)))
        (markedTowerAssemblyPhysicalRefinedWord roots frees data.assembly (levelPartialAssemblyReturn partition ret)
          ⟨data.freeEscape,decoration.snd.property.freeEscape⟩) := by
  dsimp only
  simp only [marked_tower_refined_recursive_body_ENTIRE_original_key]
  exact marked_tower_original_flat_ENTIRE_refined_parent_key vertices marks children ret colors graph


theorem marked_tower_physical_root_color_ENTIRE_flags {V : Type u}
    (marks children : V → Prop) (disjoint : ∀ a,marks a → ¬children a) (a : V) :
    levelSlotRootMarkFlag (markedTowerPhysicalRootColor marks children a)=decide (marks a) ∧
      levelSlotRootChildFlag (markedTowerPhysicalRootColor marks children a)=decide (children a) := by
  by_cases marked : marks a
  · have nonchild := disjoint a marked
    simp [markedTowerPhysicalRootColor,marked,nonchild,levelSlotRootMarkFlag,levelSlotRootChildFlag]
  · by_cases child : children a <;>
      simp [markedTowerPhysicalRootColor,marked,child,levelSlotRootMarkFlag,levelSlotRootChildFlag]

/-- Every recovered recursive source input has the ORIGINAL graph domain,
the literal s-1 and decremented color budgets, and strict physical size descent. -/
theorem marked_tower_original_flat_ENTIRE_refined_recursive_inputs {V : Type u} {h : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (colors : LevelSlotColorSpec h marks children ret)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) ret)
    (c : LevelPartialRoot (levelMarkedGraphDecoration vertices graph).fst) :
    let decoration := levelMarkedGraphDecoration vertices graph
    let fiber := levelPartialFiberListing vertices decoration.fst c
    let root := decoration.snd.val.root c
    let m := fun a : LevelPartialFiber decoration.fst c => marks a.val ∧ a≠root
    let ch := fun a : LevelPartialFiber decoration.fst c => children a.val ∧ a≠root
    let rootColor := markedTowerPhysicalRootColor marks children c.val
    LevelSlotColorSpec root m ch (levelPartialContentReturn decoration.fst ret c) ∧
      fiber.elements.length-1<vertices.elements.length-1 ∧
      selectionSize fiber.elements m=
        selectionSize fiber.elements (fun a => marks a.val)-bitValue (levelSlotRootMarkFlag rootColor) ∧
      selectionSize fiber.elements ch=
        selectionSize fiber.elements (fun a => children a.val)-bitValue (levelSlotRootChildFlag rootColor) ∧
      decoration.snd.val.ownEscape c ∈ markedTowerLevelMappedOwnBits
        ((markedTowerOriginalRefinedLevelRawKey fiber m ch (levelPartialContentReturn decoration.fst ret c)
          (markedTowerRefinedRecursiveBody vertices marks children ret decoration c)).1,
          (markedTowerOriginalRefinedLevelRawKey fiber m ch (levelPartialContentReturn decoration.fst ret c)
            (markedTowerRefinedRecursiveBody vertices marks children ret decoration c)).2.1) := by
  dsimp only
  let decoration := levelMarkedGraphDecoration vertices graph
  let body := markedTowerRefinedRecursiveBody vertices marks children ret decoration c
  have flags := marked_tower_physical_root_color_ENTIRE_flags marks children colors.disjoint c.val
  refine ⟨?_,level_recursive_local_key_strict_decrease vertices decoration.fst c,?_,?_,?_⟩
  · refine ⟨fun _ marked => marked.2,fun _ child => child.2,
      fun a marked child => colors.disjoint a.val marked.1 child.1,?_⟩
    intro a returned
    have proper := body.property.properReturn a returned
    have original := colors.properReturn a.val
      ((level_partial_content_return_some_iff decoration.fst ret c a).mp returned)
    exact ⟨Ne.symm proper.1,fun marked => original.2.1 marked.1,fun child => original.2.2 child.1⟩
  · rw [flags.1]
    exact (level_marked_recursive_color_budget vertices decoration.fst decoration.snd.val
      (fun a => marks a ∨ children a) ret decoration.snd.property marks c).symm
  · rw [flags.2]
    exact (level_marked_recursive_color_budget vertices decoration.fst decoration.snd.val
      (fun a => marks a ∨ children a) ret decoration.snd.property children c).symm
  · have actual := marked_tower_decoration_ENTIRE_refined_mapped_own_bit vertices marks children ret decoration c
    have shot : levelActualReturnShot (decoration.snd.val.content c)
        (levelPartialContentReturn decoration.fst ret c) (decoration.snd.val.root c)=
        levelConeContentReturnShot decoration.fst decoration.snd.val ret c := by
      unfold levelActualReturnShot levelConeContentReturnShot
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact exists_congr (fun a => and_congr
        (level_partial_content_return_some_iff decoration.fst ret c a) Iff.rfl)
    change decoration.snd.val.ownEscape c ∈ markedTowerLevelMappedOwnBits
      (bipartiteOutDegree _ (decoration.snd.val.content c) _,
        levelActualReturnShot (decoration.snd.val.content c) _ _)
    rw [shot]
    exact actual

end ReducibleFlow.Formal


/-! Full refined mapped-slot convolution over genuine recursive original graph populations. -/

namespace ReducibleFlow.Formal
open Classical
universe u

/-- Literal _ffd_mapped_slot traversal of the complete child dictionary. -/
def markedTowerRefinedMappedSlotRun (color : LevelSlotRootColor)
    (sub : FiniteWeightedTable MarkedTowerRefinedLevelRawKey) :
    FiniteWeightedTable MarkedTowerRefinedMappedSlotKey :=
  weightedTableCoalesce (weightedTableBind sub (fun key =>
    (markedTowerLevelMappedOwnBits (key.1,key.2.1)).map
      (fun bit => (markedTowerRefinedLiteralMappedSlotKey color key bit,1))))

theorem marked_tower_refined_mapped_slot_ENTIRE_observation (color : LevelSlotRootColor)
    (sub : FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (observe : MarkedTowerRefinedMappedSlotKey → Int) :
    weightedTableObservation (markedTowerRefinedMappedSlotRun color sub) observe=
      weightedTableObservation sub (fun key =>
        ((markedTowerLevelMappedOwnBits (key.1,key.2.1)).map
          (fun bit => observe (markedTowerRefinedLiteralMappedSlotKey color key bit))).sum) := by
  rw [markedTowerRefinedMappedSlotRun,weighted_table_coalesce_observation,weighted_table_bind_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]

/-- Full original graph census, grouped by the hierarchy-defined refined key.
This stock supplies physical coefficients; the recursive source dictionary
must still be joined to these coefficients. -/
noncomputable def markedTowerRefinedOriginalKeyStock {V : Type u} {h : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V) :
    FiniteWeightedTable MarkedTowerRefinedLevelRawKey :=
  weightedTableCoalesce ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
    (fun graph => (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph,1)))

theorem marked_tower_refined_original_stock_ENTIRE_observation {V : Type u} {h : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (observe : MarkedTowerRefinedLevelRawKey → Int) :
    weightedTableObservation (markedTowerRefinedOriginalKeyStock (h:=h) vertices marks children ret) observe=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
        (fun graph => observe (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph))).sum := by
  rw [markedTowerRefinedOriginalKeyStock,weighted_table_coalesce_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]

theorem marked_tower_refined_original_stock_ENTIRE_full_fiber {V : Type u} {h : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (markedTowerRefinedOriginalKeyStock (h:=h) vertices marks children ret) wanted=
      (finiteCardinality ⟨subtypeListing
        (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret)
        (fun graph => markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph=wanted)⟩ : Int) := by
  exact (marked_tower_refined_original_stock_ENTIRE_observation vertices marks children ret _).trans
    ((weighted_subtype_sum_integer _ _ (fun _ => (1 : Int))).symm.trans
      (finite_listing_ones_integer _))

noncomputable def markedTowerRefinedPhysicalMappedProjection {V : Type u}
    (vertices : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
    (color : LevelSlotRootColor) (choice : MarkedTowerLevelPhysicalMappedChoice vertices h marks children ret) :
    MarkedTowerRefinedMappedSlotKey :=
  markedTowerRefinedLiteralMappedSlotKey color
    (markedTowerOriginalRefinedLevelRawKey vertices marks children ret choice.1) choice.2.val

theorem marked_tower_refined_mapped_slot_ENTIRE_original_physical_observation {V : Type u} {h : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (color : LevelSlotRootColor) (observe : MarkedTowerRefinedMappedSlotKey → Int) :
    weightedTableObservation (markedTowerRefinedMappedSlotRun color
      (markedTowerRefinedOriginalKeyStock (h:=h) vertices marks children ret)) observe=
      ((markedTowerLevelPhysicalMappedChoiceListing vertices h marks children ret).elements.map
        (fun choice => observe (markedTowerRefinedPhysicalMappedProjection vertices h marks children ret color choice))).sum := by
  rw [marked_tower_refined_mapped_slot_ENTIRE_observation,
    marked_tower_refined_original_stock_ENTIRE_observation,
    markedTowerLevelPhysicalMappedChoiceListing,weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  have entry := level_actual_finite_refined_entry vertices h children ret graph.val graph.property.loopless
  change levelFiniteRefinedEntry (levelActualReducedReturnInputKey vertices h children ret graph)=
    (bipartiteOutDegree vertices graph.val h,levelActualReturnShot graph.val ret h) at entry
  have bits := marked_tower_level_mapped_own_bits_ENTIRE_choice_sum
    (levelFiniteRefinedEntry (levelActualReducedReturnInputKey vertices h children ret graph))
    (fun bit => observe (markedTowerRefinedLiteralMappedSlotKey color
      (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph) bit))
  rw [entry] at bits
  exact bits.symm

/-- The actual refined slot product sorts BOTH complete words and sums hard shots. -/
def markedTowerRefinedSlotProductKey (first second : MarkedTowerRefinedMappedSlotKey) :
    MarkedTowerRefinedMappedSlotKey :=
  ((first.1++second.1).mergeSort markedTowerLevelRawChildLE,first.2.1+second.2.1,
    (first.2.2++second.2.2).mergeSort markedTowerLevelRawChildLE)

def markedTowerRefinedSlotProductStep
    (stock slot : FiniteWeightedTable MarkedTowerRefinedMappedSlotKey) :
    FiniteWeightedTable MarkedTowerRefinedMappedSlotKey :=
  weightedTableCoalesce (weightedTableBind stock (fun first =>
    slot.map (fun second => (markedTowerRefinedSlotProductKey first second.1,second.2))))

def markedTowerRefinedSlotProductRun (stock : FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)
    (slots : List (FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)) :
    FiniteWeightedTable MarkedTowerRefinedMappedSlotKey :=
  slots.foldl markedTowerRefinedSlotProductStep stock

def markedTowerRefinedSlotProductWord {c : Nat} (seedKey : MarkedTowerRefinedMappedSlotKey)
    (word : Fin c → MarkedTowerRefinedMappedSlotKey) : MarkedTowerRefinedMappedSlotKey :=
  (List.ofFn word).foldl markedTowerRefinedSlotProductKey seedKey

def markedTowerRefinedSlotProduct {c : Nat}
    (tables : Fin c → FiniteWeightedTable MarkedTowerRefinedMappedSlotKey) :
    FiniteWeightedTable MarkedTowerRefinedMappedSlotKey :=
  markedTowerRefinedSlotProductRun [(([],0,[]),1)] (List.ofFn tables)

theorem marked_tower_refined_slot_product_step_ENTIRE_observation
    (stock slot : FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)
    (observe : MarkedTowerRefinedMappedSlotKey → Int) :
    weightedTableObservation (markedTowerRefinedSlotProductStep stock slot) observe=
      weightedTableObservation stock (fun first => weightedTableObservation slot
        (fun second => observe (markedTowerRefinedSlotProductKey first second))) := by
  rw [markedTowerRefinedSlotProductStep,weighted_table_coalesce_observation,weighted_table_bind_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def]

theorem marked_tower_refined_slot_product_run_ENTIRE_choice_observation
    (c : Nat) (B : Fin c → Type u) (choices : ∀ i,FiniteListing (B i))
    (project : ∀ i,B i → MarkedTowerRefinedMappedSlotKey)
    (tables : Fin c → FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)
    (complete : ∀ i observe,weightedTableObservation (tables i) observe=
      ((choices i).elements.map (fun a => observe (project i a))).sum)
    (stock : FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)
    (observe : MarkedTowerRefinedMappedSlotKey → Int) :
    weightedTableObservation (markedTowerRefinedSlotProductRun stock (List.ofFn tables)) observe=
      weightedTableObservation stock (fun seedKey =>
        ((generalPiListing (finListing c) choices).elements.map (fun word =>
          observe (markedTowerRefinedSlotProductWord seedKey (fun i => project i (word i))))).sum) := by
  induction c generalizing stock with
  | zero =>
    have one : finiteCardinality ⟨generalPiListing (finListing 0) choices⟩=1 := by
      rw [cardinality_pi_general (finListing 0) (fun i => ⟨choices i⟩)]
      rfl
    change weightedTableObservation stock observe=_
    apply weighted_table_observation_congr
    intro seedKey
    simp only [markedTowerRefinedSlotProductWord,List.ofFn_zero,List.foldl_nil]
    rw [finite_listing_constant_integer,one]
    simp
  | succ c ih =>
    rw [List.ofFn_succ]
    change weightedTableObservation (markedTowerRefinedSlotProductRun
      (markedTowerRefinedSlotProductStep stock (tables 0)) (List.ofFn (fun i => tables i.succ))) observe=_
    rw [ih (fun i => B i.succ) (fun i => choices i.succ) (fun i => project i.succ)
      (fun i => tables i.succ) (fun i => complete i.succ)]
    rw [marked_tower_refined_slot_product_step_ENTIRE_observation]
    apply weighted_table_observation_congr
    intro seedKey
    rw [complete 0,marked_tower_level_mapped_product_ENTIRE_head_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro first _
    apply congrArg List.sum
    apply List.map_congr_left
    intro rest _
    congr 1
    simp only [markedTowerRefinedSlotProductWord,List.ofFn_succ,List.foldl_cons,Fin.cases_zero,Fin.cases_succ]

theorem marked_tower_refined_slot_product_ENTIRE_choice_observation
    {c : Nat} (B : Fin c → Type u) (choices : ∀ i,FiniteListing (B i))
    (project : ∀ i,B i → MarkedTowerRefinedMappedSlotKey)
    (tables : Fin c → FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)
    (complete : ∀ i observe,weightedTableObservation (tables i) observe=
      ((choices i).elements.map (fun a => observe (project i a))).sum)
    (observe : MarkedTowerRefinedMappedSlotKey → Int) :
    weightedTableObservation (markedTowerRefinedSlotProduct tables) observe=
      ((generalPiListing (finListing c) choices).elements.map (fun word =>
        observe (markedTowerRefinedSlotProductWord ([],0,[]) (fun i => project i (word i))))).sum := by
  exact (marked_tower_refined_slot_product_run_ENTIRE_choice_observation c B choices project tables complete
    [(([],0,[]),1)] observe).trans (by simp [weightedTableObservation])

/-- The full refined cartesian dictionary counts independently chosen original
returned child graphs and legal root escape bits, with no position grammar premise. -/
theorem marked_tower_refined_slot_product_ENTIRE_original_physical_observation
    {c : Nat} (V : Fin c → Type u) (vertices : ∀ i,FiniteListing (V i))
    (h : ∀ i,V i) (marks children : ∀ i,V i → Prop) (ret : ∀ i,Option (V i))
    (color : Fin c → LevelSlotRootColor) (observe : MarkedTowerRefinedMappedSlotKey → Int) :
    weightedTableObservation (markedTowerRefinedSlotProduct (fun i =>
      markedTowerRefinedMappedSlotRun (color i)
        (markedTowerRefinedOriginalKeyStock (h:=h i) (vertices i) (marks i) (children i) (ret i)))) observe=
      ((generalPiListing (finListing c) (fun i =>
        markedTowerLevelPhysicalMappedChoiceListing (vertices i) (h i) (marks i) (children i) (ret i))).elements.map
          (fun word => observe (markedTowerRefinedSlotProductWord ([],0,[]) (fun i =>
            markedTowerRefinedPhysicalMappedProjection (vertices i) (h i) (marks i) (children i) (ret i)
              (color i) (word i))))).sum := by
  exact marked_tower_refined_slot_product_ENTIRE_choice_observation _ _ _ _
    (fun i => marked_tower_refined_mapped_slot_ENTIRE_original_physical_observation
      (vertices i) (marks i) (children i) (ret i) (color i)) observe


theorem marked_tower_refined_word_sort_ENTIRE_idempotent (word : List (Nat×Bool)) :
    (word.mergeSort markedTowerLevelRawChildLE).mergeSort markedTowerLevelRawChildLE=
      word.mergeSort markedTowerLevelRawChildLE := by
  apply (marked_tower_source_child_sort_ENTIRE_permutation _ _).mpr
  exact List.mergeSort_perm _ _

theorem marked_tower_refined_word_sort_ENTIRE_append (first second : List (Nat×Bool)) :
    ((first.mergeSort markedTowerLevelRawChildLE)++second).mergeSort markedTowerLevelRawChildLE=
      (first++second).mergeSort markedTowerLevelRawChildLE := by
  apply (marked_tower_source_child_sort_ENTIRE_permutation _ _).mpr
  exact (List.mergeSort_perm first markedTowerLevelRawChildLE).append_right second

/-- Complete word coordinates of EVERY prefix of the literal product loop. -/
theorem marked_tower_refined_slot_product_ENTIRE_fold_coordinates
    (slots : List MarkedTowerRefinedMappedSlotKey) (seed : MarkedTowerRefinedMappedSlotKey)
    (childSorted : seed.1.mergeSort markedTowerLevelRawChildLE=seed.1)
    (freeSorted : seed.2.2.mergeSort markedTowerLevelRawChildLE=seed.2.2) :
    slots.foldl markedTowerRefinedSlotProductKey seed=
      ((seed.1++slots.flatMap Prod.fst).mergeSort markedTowerLevelRawChildLE,
        seed.2.1+(slots.map (fun slot => slot.2.1)).sum,
        (seed.2.2++slots.flatMap (fun slot => slot.2.2)).mergeSort markedTowerLevelRawChildLE) := by
  induction slots generalizing seed with
  | nil => simp only [List.foldl_nil,List.flatMap_nil,List.map_nil,List.sum_nil,List.append_nil,Nat.add_zero,
      childSorted,freeSorted]
  | cons first rest ih =>
    rw [List.foldl_cons,ih (markedTowerRefinedSlotProductKey seed first)
      (marked_tower_refined_word_sort_ENTIRE_idempotent _)
      (marked_tower_refined_word_sort_ENTIRE_idempotent _)]
    simp only [markedTowerRefinedSlotProductKey,List.flatMap_cons,List.map_cons,List.sum_cons,
      marked_tower_refined_word_sort_ENTIRE_append,List.append_assoc,Nat.add_assoc]

/-- The source finishes a slot-product key by adjoining the actual assembly ms. -/
def markedTowerRefinedFinishParentKey (entry : Nat×Bool)
    (assemblyFree : List (Nat×Bool)) (slots : MarkedTowerRefinedMappedSlotKey) : MarkedTowerRefinedLevelRawKey :=
  (entry.1,entry.2,slots.1,slots.2.1,
    (slots.2.2++assemblyFree).mergeSort markedTowerLevelRawChildLE)

theorem marked_tower_refined_slot_product_ENTIRE_parent_coordinates
    (entry : Nat×Bool) (assemblyFree : List (Nat×Bool))
    (slots : List MarkedTowerRefinedMappedSlotKey) :
    markedTowerRefinedFinishParentKey entry assemblyFree
      (slots.foldl markedTowerRefinedSlotProductKey ([],0,[]))=
      markedTowerRefinedParentRawKey entry slots assemblyFree := by
  rw [marked_tower_refined_slot_product_ENTIRE_fold_coordinates slots ([],0,[]) (by simp) (by simp)]
  simp only [markedTowerRefinedFinishParentKey,markedTowerRefinedParentRawKey,List.nil_append,Nat.zero_add,
    marked_tower_refined_word_sort_ENTIRE_append]

/-- The complete physical slot product, including every duplicate output key. -/
theorem marked_tower_refined_slot_product_ENTIRE_original_physical_coefficient
    {c : Nat} (V : Fin c → Type u) (vertices : ∀ i,FiniteListing (V i))
    (h : ∀ i,V i) (marks children : ∀ i,V i → Prop) (ret : ∀ i,Option (V i))
    (color : Fin c → LevelSlotRootColor) (wanted : MarkedTowerRefinedMappedSlotKey) :
    weightedTableLookup (markedTowerRefinedSlotProduct (fun i =>
      markedTowerRefinedMappedSlotRun (color i)
        (markedTowerRefinedOriginalKeyStock (h:=h i) (vertices i) (marks i) (children i) (ret i)))) wanted=
      (finiteCardinality ⟨subtypeListing
        (generalPiListing (finListing c) (fun i =>
          markedTowerLevelPhysicalMappedChoiceListing (vertices i) (h i) (marks i) (children i) (ret i)))
        (fun word => markedTowerRefinedSlotProductWord ([],0,[]) (fun i =>
          markedTowerRefinedPhysicalMappedProjection (vertices i) (h i) (marks i) (children i) (ret i)
            (color i) (word i))=wanted)⟩ : Int) := by
  exact (marked_tower_refined_slot_product_ENTIRE_original_physical_observation
    V vertices h marks children ret color _).trans
      ((weighted_subtype_sum_integer _ _ (fun _ => (1 : Int))).symm.trans
        (finite_listing_ones_integer _))

noncomputable def markedTowerRefinedParentSlotRun (entry : Nat×Bool) (assemblyFree : List (Nat×Bool))
    (slots : FiniteWeightedTable MarkedTowerRefinedMappedSlotKey) : FiniteWeightedTable MarkedTowerRefinedLevelRawKey :=
  weightedTableCoalesce (weightedTablePushforward (markedTowerRefinedFinishParentKey entry assemblyFree) slots)

theorem marked_tower_refined_parent_slot_ENTIRE_observation (entry : Nat×Bool)
    (assemblyFree : List (Nat×Bool)) (slots : FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)
    (observe : MarkedTowerRefinedLevelRawKey → Int) :
    weightedTableObservation (markedTowerRefinedParentSlotRun entry assemblyFree slots) observe=
      weightedTableObservation slots (fun key => observe (markedTowerRefinedFinishParentKey entry assemblyFree key)) := by
  rw [markedTowerRefinedParentSlotRun,weighted_table_coalesce_observation,weighted_table_pushforward_observation]

/-- The genuine final parent update counts EVERY full (d,rd,tgs,qh,fm) fiber
of all independent original child graphs and allowed root escapes. -/
theorem marked_tower_refined_parent_slots_ENTIRE_original_physical_coefficient
    {c : Nat} (V : Fin c → Type u) (vertices : ∀ i,FiniteListing (V i))
    (h : ∀ i,V i) (marks children : ∀ i,V i → Prop) (ret : ∀ i,Option (V i))
    (color : Fin c → LevelSlotRootColor) (entry : Nat×Bool) (assemblyFree : List (Nat×Bool))
    (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (markedTowerRefinedParentSlotRun entry assemblyFree
      (markedTowerRefinedSlotProduct (fun i => markedTowerRefinedMappedSlotRun (color i)
        (markedTowerRefinedOriginalKeyStock (h:=h i) (vertices i) (marks i) (children i) (ret i))))) wanted=
      (finiteCardinality ⟨subtypeListing
        (generalPiListing (finListing c) (fun i =>
          markedTowerLevelPhysicalMappedChoiceListing (vertices i) (h i) (marks i) (children i) (ret i)))
        (fun word => markedTowerRefinedParentRawKey entry
          (List.ofFn (fun i => markedTowerRefinedPhysicalMappedProjection (vertices i) (h i)
            (marks i) (children i) (ret i) (color i) (word i))) assemblyFree=wanted)⟩ : Int) := by
  unfold weightedTableLookup
  rw [marked_tower_refined_parent_slot_ENTIRE_observation,
    marked_tower_refined_slot_product_ENTIRE_original_physical_observation]
  simp only [markedTowerRefinedSlotProductWord,marked_tower_refined_slot_product_ENTIRE_parent_coordinates]
  have counted := (weighted_subtype_sum_integer
    (generalPiListing (finListing c) (fun i =>
      markedTowerLevelPhysicalMappedChoiceListing (vertices i) (h i) (marks i) (children i) (ret i)))
    (fun word => markedTowerRefinedParentRawKey entry
      (List.ofFn (fun i => markedTowerRefinedPhysicalMappedProjection (vertices i) (h i)
        (marks i) (children i) (ret i) (color i) (word i))) assemblyFree=wanted)
    (fun _ => (1 : Int))).symm.trans (finite_listing_ones_integer _)
  apply Eq.trans _ counted
  apply congrArg List.sum
  apply List.map_congr_left
  intro word _
  by_cases same : markedTowerRefinedParentRawKey entry
      (List.ofFn (fun i => markedTowerRefinedPhysicalMappedProjection (vertices i) (h i)
        (marks i) (children i) (ret i) (color i) (word i))) assemblyFree=wanted <;> simp [same]


/-- The actual source product fold and finish recover EVERY original full key. -/
theorem marked_tower_original_flat_ENTIRE_refined_literal_product_key {V : Type u} {h : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (colors : LevelSlotColorSpec h marks children ret)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) ret) :
    let decoration := levelMarkedGraphDecoration vertices graph
    let partition := decoration.fst
    let data := decoration.snd.val
    let roots := levelPartialRootListing vertices partition
    let frees := levelPartialFreeListing vertices partition
    let plain := levelAssemblyPlainKey roots frees data.assembly (levelPartialAssemblyReturn partition ret)
    let slots := roots.elements.map (fun c => markedTowerRefinedLiteralMappedSlotKey
      (markedTowerPhysicalRootColor marks children c.val)
      (markedTowerOriginalRefinedLevelRawKey (levelPartialFiberListing vertices partition c)
        (fun a => marks a.val ∧ a≠data.root c) (fun a => children a.val ∧ a≠data.root c)
        (levelPartialContentReturn partition ret c)
        (markedTowerRefinedRecursiveBody vertices marks children ret decoration c)) (data.ownEscape c))
    markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph=
      markedTowerRefinedFinishParentKey (plain.1,plain.2.2)
        (markedTowerAssemblyPhysicalRefinedWord roots frees data.assembly (levelPartialAssemblyReturn partition ret)
          ⟨data.freeEscape,decoration.snd.property.freeEscape⟩)
        (slots.foldl markedTowerRefinedSlotProductKey ([],0,[])) := by
  dsimp only
  rw [marked_tower_refined_slot_product_ENTIRE_parent_coordinates]
  exact marked_tower_original_flat_ENTIRE_refined_recursive_key vertices marks children ret colors graph


/-- The recursive induction interface needs EVERY child coefficient, including
zero coefficients outside its support. It assumes no parent output grammar. -/
theorem marked_tower_refined_slot_product_ENTIRE_recursive_input_observation
    {c : Nat} (V : Fin c → Type u) (vertices : ∀ i,FiniteListing (V i))
    (h : ∀ i,V i) (marks children : ∀ i,V i → Prop) (ret : ∀ i,Option (V i))
    (color : Fin c → LevelSlotRootColor)
    (sub : Fin c → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (recursive : ∀ i key,weightedTableLookup (sub i) key=
      weightedTableLookup (markedTowerRefinedOriginalKeyStock (h:=h i)
        (vertices i) (marks i) (children i) (ret i)) key)
    (observe : MarkedTowerRefinedMappedSlotKey → Int) :
    weightedTableObservation (markedTowerRefinedSlotProduct (fun i =>
      markedTowerRefinedMappedSlotRun (color i) (sub i))) observe=
      ((generalPiListing (finListing c) (fun i =>
        markedTowerLevelPhysicalMappedChoiceListing (vertices i) (h i) (marks i) (children i) (ret i))).elements.map
          (fun word => observe (markedTowerRefinedSlotProductWord ([],0,[]) (fun i =>
            markedTowerRefinedPhysicalMappedProjection (vertices i) (h i) (marks i) (children i) (ret i)
              (color i) (word i))))).sum := by
  apply marked_tower_refined_slot_product_ENTIRE_choice_observation
    (fun i => MarkedTowerLevelPhysicalMappedChoice (vertices i) (h i) (marks i) (children i) (ret i))
    (fun i => markedTowerLevelPhysicalMappedChoiceListing (vertices i) (h i) (marks i) (children i) (ret i))
    (fun i => markedTowerRefinedPhysicalMappedProjection (vertices i) (h i) (marks i) (children i) (ret i) (color i))
  intro i test
  have same : weightedTableObservation (markedTowerRefinedMappedSlotRun (color i) (sub i)) test=
      weightedTableObservation (markedTowerRefinedMappedSlotRun (color i)
        (markedTowerRefinedOriginalKeyStock (h:=h i) (vertices i) (marks i) (children i) (ret i))) test := by
    rw [marked_tower_refined_mapped_slot_ENTIRE_observation,
      marked_tower_refined_mapped_slot_ENTIRE_observation]
    exact weighted_table_lookup_observation_ext _ _ (recursive i) _
  exact same.trans (marked_tower_refined_mapped_slot_ENTIRE_original_physical_observation
    (vertices i) (marks i) (children i) (ret i) (color i) test)

/-- All-key recursive child correctness is preserved by the literal mapped
loops, sorted cartesian convolution and final parent update, at every full key. -/
theorem marked_tower_refined_parent_slots_ENTIRE_recursive_input_coefficient
    {c : Nat} (V : Fin c → Type u) (vertices : ∀ i,FiniteListing (V i))
    (h : ∀ i,V i) (marks children : ∀ i,V i → Prop) (ret : ∀ i,Option (V i))
    (color : Fin c → LevelSlotRootColor)
    (sub : Fin c → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (recursive : ∀ i key,weightedTableLookup (sub i) key=
      weightedTableLookup (markedTowerRefinedOriginalKeyStock (h:=h i)
        (vertices i) (marks i) (children i) (ret i)) key)
    (entry : Nat×Bool) (assemblyFree : List (Nat×Bool))
    (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (markedTowerRefinedParentSlotRun entry assemblyFree
      (markedTowerRefinedSlotProduct (fun i => markedTowerRefinedMappedSlotRun (color i) (sub i)))) wanted=
      (finiteCardinality ⟨subtypeListing
        (generalPiListing (finListing c) (fun i =>
          markedTowerLevelPhysicalMappedChoiceListing (vertices i) (h i) (marks i) (children i) (ret i)))
        (fun word => markedTowerRefinedParentRawKey entry
          (List.ofFn (fun i => markedTowerRefinedPhysicalMappedProjection (vertices i) (h i)
            (marks i) (children i) (ret i) (color i) (word i))) assemblyFree=wanted)⟩ : Int) := by
  have same : weightedTableLookup (markedTowerRefinedParentSlotRun entry assemblyFree
      (markedTowerRefinedSlotProduct (fun i => markedTowerRefinedMappedSlotRun (color i) (sub i)))) wanted=
    weightedTableLookup (markedTowerRefinedParentSlotRun entry assemblyFree
      (markedTowerRefinedSlotProduct (fun i => markedTowerRefinedMappedSlotRun (color i)
        (markedTowerRefinedOriginalKeyStock (h:=h i) (vertices i) (marks i) (children i) (ret i))))) wanted := by
    unfold weightedTableLookup
    rw [marked_tower_refined_parent_slot_ENTIRE_observation,
      marked_tower_refined_parent_slot_ENTIRE_observation,
      marked_tower_refined_slot_product_ENTIRE_recursive_input_observation V vertices h marks children ret color sub recursive,
      marked_tower_refined_slot_product_ENTIRE_original_physical_observation]
  exact same.trans (marked_tower_refined_parent_slots_ENTIRE_original_physical_coefficient
    V vertices h marks children ret color entry assemblyFree wanted)


/-- The canonical child of an ORIGINAL parent is an element of the very
independent graph/escape population counted by the literal slot convolution. -/
noncomputable def markedTowerRefinedOriginalRecoveredChoice {V : Type u} {h : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (colors : LevelSlotColorSpec h marks children ret)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) ret)
    (c : LevelPartialRoot (levelMarkedGraphDecoration vertices graph).fst) :
    let decoration := levelMarkedGraphDecoration vertices graph
    MarkedTowerLevelPhysicalMappedChoice (levelPartialFiberListing vertices decoration.fst c)
      (decoration.snd.val.root c) (fun a => marks a.val ∧ a≠decoration.snd.val.root c)
      (fun a => children a.val ∧ a≠decoration.snd.val.root c) (levelPartialContentReturn decoration.fst ret c) := by
  let decoration := levelMarkedGraphDecoration vertices graph
  let body := markedTowerRefinedRecursiveBody vertices marks children ret decoration c
  refine ⟨body,decoration.snd.val.ownEscape c,?_⟩
  have legal := (marked_tower_original_flat_ENTIRE_refined_recursive_inputs
    vertices marks children ret colors graph c).2.2.2.2
  have entry := level_actual_finite_refined_entry (levelPartialFiberListing vertices decoration.fst c)
    (decoration.snd.val.root c) (fun a => children a.val ∧ a≠decoration.snd.val.root c)
    (levelPartialContentReturn decoration.fst ret c) body.val body.property.loopless
  change decoration.snd.val.ownEscape c ∈ markedTowerLevelMappedOwnBits
    (bipartiteOutDegree _ body.val _,levelActualReturnShot body.val _ _) at legal
  rw [←entry] at legal
  exact (marked_tower_level_mapped_own_bits_ENTIRE_membership _ _).mp legal

/-- No hypothetical grammar supplies the slot inputs: every original parent
recovers its key by the literal product of its actual physical mapped choices. -/
theorem marked_tower_original_flat_ENTIRE_refined_physical_choice_product_key {V : Type u} {h : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (colors : LevelSlotColorSpec h marks children ret)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) ret) :
    let decoration := levelMarkedGraphDecoration vertices graph
    let partition := decoration.fst
    let data := decoration.snd.val
    let roots := levelPartialRootListing vertices partition
    let frees := levelPartialFreeListing vertices partition
    let plain := levelAssemblyPlainKey roots frees data.assembly (levelPartialAssemblyReturn partition ret)
    let slots := roots.elements.map (fun c => markedTowerRefinedPhysicalMappedProjection
      (levelPartialFiberListing vertices partition c) (data.root c)
      (fun a => marks a.val ∧ a≠data.root c) (fun a => children a.val ∧ a≠data.root c)
      (levelPartialContentReturn partition ret c) (markedTowerPhysicalRootColor marks children c.val)
      (markedTowerRefinedOriginalRecoveredChoice vertices marks children ret colors graph c))
    markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph=
      markedTowerRefinedFinishParentKey (plain.1,plain.2.2)
        (markedTowerAssemblyPhysicalRefinedWord roots frees data.assembly (levelPartialAssemblyReturn partition ret)
          ⟨data.freeEscape,decoration.snd.property.freeEscape⟩)
        (slots.foldl markedTowerRefinedSlotProductKey ([],0,[])) := by
  exact marked_tower_original_flat_ENTIRE_refined_literal_product_key vertices marks children ret colors graph

end ReducibleFlow.Formal


/-! Finite native refined assembly dictionaries, cache projections and complete physical child convolution. -/

namespace ReducibleFlow.Formal
open Classical
universe u

/-- Lossless decompression of numerical population classes, including repeats. -/
def markedTowerRefinedExpandClasses (classes : LayerRefinedProductionClasses) : List (Nat×Bool) :=
  classes.flatMap (fun entry => List.replicate entry.2 entry.1)

theorem marked_tower_refined_expand_ENTIRE_histogram
    (classes : LayerRefinedProductionClasses) (tag : Nat×Bool) :
    (markedTowerRefinedExpandClasses classes).count tag=layerRefinedProductionClassHistogram classes tag := by
  induction classes with
  | nil => rfl
  | cons entry classes ih =>
    simp only [markedTowerRefinedExpandClasses,List.flatMap_cons,List.count_append]
    change (List.replicate entry.2 entry.1).count tag+
      (markedTowerRefinedExpandClasses classes).count tag=_
    rw [ih]
    change _=(if entry.1=tag then entry.2 else 0)+layerRefinedProductionClassHistogram classes tag
    by_cases same : entry.1=tag
    · subst tag
      simp
    · simp only [List.count_replicate,beq_iff_eq,same,ite_false]

/-- The memo output includes the single virtual return; _ffd_asm omits it. -/
def markedTowerRefinedPhysicalOutputWord (present : Bool) (classes : LayerRefinedProductionClasses) :
    List (Nat×Bool) :=
  ((if present then (markedTowerRefinedExpandClasses classes).erase (1,false)
    else markedTowerRefinedExpandClasses classes)).mergeSort markedTowerLevelRawChildLE

theorem marked_tower_refined_output_ENTIRE_physical_word
    (physical : Nat) (present : Bool) (classes : LayerRefinedProductionClasses) (word : List (Nat×Bool))
    (sorted : word.mergeSort markedTowerLevelRawChildLE=word)
    (same : layerRefinedProductionClassHistogram classes=
      layerRefinedProductionClassHistogram (layerRefinedProductionFullTerminalClasses
        (layerRefinedProductionRootCache (Fin 0) physical present) (markedTowerRefinedWordClasses word))) :
    markedTowerRefinedPhysicalOutputWord present classes=word := by
  rw [layer_refined_production_full_terminal_histogram] at same
  unfold markedTowerRefinedPhysicalOutputWord
  rw [←sorted]
  apply (marked_tower_source_child_sort_ENTIRE_permutation _ _).mpr
  apply List.perm_iff_count.mpr
  intro tag
  have count := congrFun same tag
  rw [marked_tower_refined_word_ENTIRE_histogram] at count
  cases present with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    rw [marked_tower_refined_expand_ENTIRE_histogram,count]
    simp [layerRefinedCanonicalReturn,layerRefinedProductionRootCache,levelReturnHistogram]
  | true =>
    simp only [ite_true,List.count_erase,marked_tower_refined_expand_ENTIRE_histogram,count]
    simp only [layerRefinedCanonicalReturn,layerRefinedProductionRootCache,levelReturnHistogram]
    by_cases hit : tag=(1,false)
    · simp [hit]
    · simp [hit,Ne.symm hit]

/-- Actual guarded memo output, before choosing any histogram query. -/
def markedTowerRefinedMaskedOutputTable {c : Nat} (focus : Fin c → Option (Fin c))
    (allowed up : Fin c → Bool) (physical : Nat) (present : Bool) :
    FiniteWeightedTable LayerRefinedProductionOutputKey :=
  if layerRefinedProductionPortalCheck (finListing c) focus allowed=true then
    if layerRefinedProductionExitCheck (finListing c) focus up=true then
      layerRefinedProductionPrunedMemoRootTable (finListing c) focus physical present
    else []
  else []

def markedTowerRefinedAllocatedShapeOutputTable {c : Nat} (code : LayerFocusShapeCode)
    (tag : Fin c → Bool×Bool) (allowed up : Fin c → Bool) (physical : Nat) (present : Bool) :
    FiniteWeightedTable LayerRefinedProductionOutputKey :=
  match layerFocusShapeCheckedRepresentative code (finListing c) tag with
  | none => []
  | some representative => weightedTableScale (layerFocusShapeNativeLabelMultiplicity code : Int)
      (markedTowerRefinedMaskedOutputTable representative.val.val allowed up physical present)

def markedTowerRefinedAllocatedPortalOutputTable {c : Nat} (code : LayerFocusShapeCode)
    (allowed up : Fin c → Bool) (physical : Nat) (present : Bool) :
    FiniteWeightedTable LayerRefinedProductionOutputKey :=
  let inside := layerFocusShapeInsideTargetCount code
  let outside := layerFocusShapeOutsideTargetCount code
  if nativePortalAllocationCheck (finListing c) allowed up inside outside=true then
    weightedTableScale (layerRefinedProductionPortalMultiplicity (finListing c) allowed up inside outside : Int)
      (markedTowerRefinedAllocatedShapeOutputTable code
        (nativePortalTargetTag (finListing c) allowed up inside outside) allowed up physical present)
  else []

/-- Finite support is emitted by the genuine generated shapes, native checked
representatives, binomial/automorphism weights and pruned memo evaluator. -/
def markedTowerRefinedGeneratedOutputTable {c : Nat} (allowed up : Fin c → Bool)
    (physical : Nat) (present : Bool) : FiniteWeightedTable LayerRefinedProductionOutputKey :=
  (layerFocusShapeCodes (c+1)).flatMap (fun code =>
    markedTowerRefinedAllocatedPortalOutputTable code allowed up physical present)

theorem marked_tower_refined_masked_output_ENTIRE_query {c : Nat}
    (focus : Fin c → Option (Fin c)) (allowed up : Fin c → Bool) (physical : Nat) (present : Bool)
    (key : Nat×Nat×Bool) (classes : LayerRefinedProductionClasses) :
    weightedTableObservation (markedTowerRefinedMaskedOutputTable focus allowed up physical present)
      (layerRefinedProductionEncodedOutputTest key (layerRefinedProductionFullTerminalClasses
        (layerRefinedProductionRootCache (Fin c) physical present) classes))=
    layerRefinedProductionMaskedRootQuery (finListing c) focus allowed up physical present key
      (classes) := by
  unfold markedTowerRefinedMaskedOutputTable layerRefinedProductionMaskedRootQuery
  split
  · split
    · rfl
    · rfl
  · rfl

theorem marked_tower_refined_shape_output_ENTIRE_query {c : Nat} (code : LayerFocusShapeCode)
    (tag : Fin c → Bool×Bool) (allowed up : Fin c → Bool) (physical : Nat) (present : Bool)
    (key : Nat×Nat×Bool) (classes : LayerRefinedProductionClasses) :
    weightedTableObservation (markedTowerRefinedAllocatedShapeOutputTable code tag allowed up physical present)
      (layerRefinedProductionEncodedOutputTest key (layerRefinedProductionFullTerminalClasses
        (layerRefinedProductionRootCache (Fin c) physical present) classes))=
    layerRefinedProductionAllocatedShapeMass code (finListing c) tag allowed up physical present key classes := by
  unfold markedTowerRefinedAllocatedShapeOutputTable layerRefinedProductionAllocatedShapeMass
  cases layerFocusShapeCheckedRepresentative code (finListing c) tag with
  | none => rfl
  | some representative =>
    rw [weighted_table_scale_observation]
    rw [marked_tower_refined_masked_output_ENTIRE_query]

theorem marked_tower_refined_portal_output_ENTIRE_query {c : Nat} (code : LayerFocusShapeCode)
    (allowed up : Fin c → Bool) (physical : Nat) (present : Bool)
    (key : Nat×Nat×Bool) (classes : LayerRefinedProductionClasses) :
    weightedTableObservation (markedTowerRefinedAllocatedPortalOutputTable code allowed up physical present)
      (layerRefinedProductionEncodedOutputTest key (layerRefinedProductionFullTerminalClasses
        (layerRefinedProductionRootCache (Fin c) physical present) classes))=
    layerRefinedProductionAllocatedPortalMass code (finListing c) allowed up
      (layerFocusShapeInsideTargetCount code) (layerFocusShapeOutsideTargetCount code)
      physical present key classes := by
  unfold markedTowerRefinedAllocatedPortalOutputTable layerRefinedProductionAllocatedPortalMass
  dsimp only
  split
  · rw [weighted_table_scale_observation,marked_tower_refined_shape_output_ENTIRE_query]
  · rfl

theorem marked_tower_refined_generated_output_ENTIRE_query {c : Nat}
    (allowed up : Fin c → Bool) (physical : Nat) (present : Bool)
    (key : Nat×Nat×Bool) (classes : LayerRefinedProductionClasses) :
    weightedTableObservation (markedTowerRefinedGeneratedOutputTable allowed up physical present)
      (layerRefinedProductionEncodedOutputTest key (layerRefinedProductionFullTerminalClasses
        (layerRefinedProductionRootCache (Fin c) physical present) classes))=
    layerRefinedProductionGeneratedOrbitQuery (finListing c) allowed up physical present key classes := by
  unfold markedTowerRefinedGeneratedOutputTable weightedTableObservation
  rw [flat_map_weight_sum_integer]
  unfold layerRefinedProductionGeneratedOrbitQuery
  rw [fin_listing_length]
  apply congrArg List.sum
  apply List.map_congr_left
  intro code _
  exact marked_tower_refined_portal_output_ENTIRE_query code allowed up physical present key classes


def markedTowerRefinedAssemblyOutputRawKey {c : Nat} (present : Bool) (up : Fin c → Bool)
    (output : LayerRefinedProductionOutputKey) : MarkedTowerRefinedAssemblyRawKey :=
  (output.1.1,markedTowerLevelLiteralPackedMask (List.ofFn up),output.1.2.1,output.1.2.2,
    markedTowerRefinedPhysicalOutputWord present output.2)

/-- Finite candidates come only from the actual memo output dictionaries.
No graph census or unproved degree/word bound supplies this support. -/
noncomputable def markedTowerRefinedAssemblyNativeRawCandidates (c f allowed : Nat) (present : Bool) :
    List MarkedTowerRefinedAssemblyRawKey :=
  uniqueTermKeys ((computablePiListing (finListing c) (fun _ => boolListing) (fun _ => false)).elements.flatMap
    (fun up => (markedTowerRefinedGeneratedOutputTable (fun i => allowed.testBit i.val) up
      (f-bitValue present) present).map (fun row => markedTowerRefinedAssemblyOutputRawKey present up row.1)))

theorem marked_tower_refined_assembly_native_raw_ENTIRE_support
    (c f allowed : Nat) (present : Bool) (wanted : MarkedTowerRefinedAssemblyRawKey)
    (outside : wanted ∉ markedTowerRefinedAssemblyNativeRawCandidates c f allowed present) :
    markedTowerRefinedAssemblyDPRawQuery c f allowed present wanted=0 := by
  unfold markedTowerRefinedAssemblyDPRawQuery
  refine Eq.trans ?_ (sum_map_zero_integer
    (computablePiListing (finListing c) (fun _ => boolListing) (fun _ => false)).elements)
  apply congrArg List.sum
  apply List.map_congr_left
  intro up _
  by_cases mask : markedTowerLevelLiteralPackedMask (List.ofFn up)=wanted.2.1
  · rw [ite_eq_left mask,Int.mul_one]
    unfold markedTowerRefinedAssemblyDPWordQuery
    by_cases sorted : wanted.2.2.2.2.mergeSort markedTowerLevelRawChildLE=wanted.2.2.2.2
    · rw [ite_eq_left sorted,←marked_tower_refined_generated_output_ENTIRE_query]
      unfold weightedTableObservation
      refine Eq.trans ?_ (sum_map_zero_integer (markedTowerRefinedGeneratedOutputTable
        (fun i : Fin c => allowed.testBit i.val) up (f-bitValue present) present))
      apply congrArg List.sum
      apply List.map_congr_left
      intro row member
      by_cases plain : row.1.1=(wanted.1,wanted.2.2.1,wanted.2.2.2.1)
      · by_cases full : layerRefinedProductionHistogramEqual row.1.2
          (layerRefinedProductionFullTerminalClasses (layerRefinedProductionRootCache (Fin c)
            (f-bitValue present) present) (markedTowerRefinedWordClasses wanted.2.2.2.2))=true
        · have decoded := marked_tower_refined_output_ENTIRE_physical_word (f-bitValue present) present
            row.1.2 wanted.2.2.2.2 sorted ((layer_refined_production_histogram_equal_iff _ _).mp full)
          have raw : markedTowerRefinedAssemblyOutputRawKey present up row.1=wanted := by
            unfold markedTowerRefinedAssemblyOutputRawKey
            simp only [Prod.ext_iff] at plain ⊢
            exact ⟨plain.1,mask,plain.2.1,plain.2.2,decoded⟩
          exfalso
          apply outside
          apply (mem_unique_term_keys _).mpr
          apply List.mem_flatMap.mpr
          refine ⟨up,(computablePiListing (finListing c) (fun _ => boolListing) (fun _ => false)).complete up,?_⟩
          exact List.mem_map.mpr ⟨row,member,raw⟩
        · simp only [layerRefinedProductionEncodedOutputTest,plain,full,ite_true,Bool.false_eq_true,ite_false,Int.mul_zero]
      · simp only [layerRefinedProductionEncodedOutputTest,plain,ite_false,Int.mul_zero]
    · exact ite_eq_right sorted
  · simp only [mask,ite_false,Int.mul_zero]

/-- A finite query materialization is exact at EVERY key once the emitted
support is proved. Coefficients may be signed and may vanish. -/
theorem marked_tower_refined_dictionary_ENTIRE_supported_lookup {K : Type u} [DecidableEq K]
    (keys : List K) (nodup : keys.Nodup) (query : K → Int)
    (outside : ∀ key,key ∉ keys → query key=0) (wanted : K) :
    weightedTableLookup (keys.map (fun key => (key,query key))) wanted=query wanted := by
  unfold weightedTableLookup weightedTableObservation
  rw [List.map_map]
  have each : ∀ key,query key*(if key=wanted then (1 : Int) else 0)=
      if key=wanted then query wanted else 0 := by
    intro key
    by_cases same : key=wanted <;> simp [same]
  simp only [Function.comp_def,each]
  by_cases member : wanted ∈ keys
  · exact sum_map_single_integer nodup wanted member (query wanted)
  · rw [outside wanted member]
    simpa only [ite_self] using sum_map_zero_integer keys

/-- Native finite dictionary: memo-emitted support, actual optimized query
weights, then exact dictionary compaction. Physical assemblies are its specification. -/
noncomputable def markedTowerRefinedAssemblyNativeRawTable (c f allowed : Nat) (present : Bool) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey :=
  weightedTableCompact ((markedTowerRefinedAssemblyNativeRawCandidates c f allowed present).map
    (fun key => (key,markedTowerRefinedAssemblyDPRawQuery c f allowed present key)))

theorem marked_tower_refined_assembly_native_raw_ENTIRE_lookup
    (c f allowed : Nat) (present : Bool) (wanted : MarkedTowerRefinedAssemblyRawKey) :
    weightedTableLookup (markedTowerRefinedAssemblyNativeRawTable c f allowed present) wanted=
      markedTowerRefinedAssemblyDPRawQuery c f allowed present wanted := by
  rw [markedTowerRefinedAssemblyNativeRawTable,weighted_table_compact_lookup]
  exact marked_tower_refined_dictionary_ENTIRE_supported_lookup _ (unique_term_keys_nodup _) _
    (marked_tower_refined_assembly_native_raw_ENTIRE_support c f allowed present) wanted

/-- Complete raw dictionary coefficients count all genuine physical assemblies
and free-escape choices, retaining the exit mask and EVERY repeated ms pair. -/
theorem marked_tower_refined_assembly_native_raw_ENTIRE_original_coefficient
    (c f allowed : Nat) (ret : Option (Fin f)) (wanted : MarkedTowerRefinedAssemblyRawKey) :
    weightedTableLookup (markedTowerRefinedAssemblyNativeRawTable c f allowed ret.isSome) wanted=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
          (fun escape => if markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape=wanted
            then (1 : Int) else 0)).sum)).sum :=
  (marked_tower_refined_assembly_native_raw_ENTIRE_lookup c f allowed ret.isSome wanted).trans
    (marked_tower_refined_assembly_ENTIRE_raw_coefficient c f allowed ret wanted)

/-- Independent physical specification; the native construction above never
uses this graph/escape population as its evaluator or support. -/
noncomputable def markedTowerRefinedAssemblyPhysicalTable (c f allowed : Nat) (ret : Option (Fin f)) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey :=
  (levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.flatMap
    (fun assembly => (levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
      (fun escape => (markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape,1)))

theorem marked_tower_refined_assembly_physical_ENTIRE_observation
    (c f allowed : Nat) (ret : Option (Fin f)) (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    weightedTableObservation (markedTowerRefinedAssemblyPhysicalTable c f allowed ret) observe=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
          (fun escape => observe (markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape))).sum)).sum := by
  classical
  rw [markedTowerRefinedAssemblyPhysicalTable,marked_tower_source_table_ENTIRE_flatMap_observation]
  simp only [weightedTableObservation,List.map_map,Function.comp_def,Int.one_mul]

theorem marked_tower_refined_assembly_native_raw_ENTIRE_original_observation
    (c f allowed : Nat) (ret : Option (Fin f)) (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    weightedTableObservation (markedTowerRefinedAssemblyNativeRawTable c f allowed ret.isSome) observe=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
          (fun escape => observe (markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape))).sum)).sum := by
  classical
  refine (weighted_table_lookup_observation_ext _ (markedTowerRefinedAssemblyPhysicalTable c f allowed ret)
    (fun wanted => ?_) observe).trans
      (marked_tower_refined_assembly_physical_ENTIRE_observation c f allowed ret observe)
  rw [marked_tower_refined_assembly_native_raw_ENTIRE_original_coefficient]
  rw [weightedTableLookup,marked_tower_refined_assembly_physical_ENTIRE_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro assembly _
  apply congrArg List.sum
  apply List.map_congr_left
  intro escape _
  by_cases same : markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape=wanted <;>
    simp only [same,ite_true,ite_false]

/-- Literal parent-side filters, retaining the full raw key until the update. -/
noncomputable def markedTowerRefinedAssemblyPostFilter (forced : Nat) (present : Bool)
    (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey :=
  weightedTableCompact (weightedTableBind table (fun key =>
    if markedTowerRefinedAssemblyRawAccepted forced present key then [(key,1)] else []))

theorem marked_tower_refined_assembly_post_filter_ENTIRE_observation
    (forced : Nat) (present : Bool) (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
    (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    weightedTableObservation (markedTowerRefinedAssemblyPostFilter forced present table) observe=
      weightedTableObservation table (fun key =>
        if markedTowerRefinedAssemblyRawAccepted forced present key then observe key else 0) := by
  classical
  rw [markedTowerRefinedAssemblyPostFilter,weighted_table_compact_observation,weighted_table_bind_observation]
  apply weighted_table_observation_congr
  intro key
  split <;> simp [weightedTableObservation]

theorem marked_tower_refined_assembly_native_filtered_ENTIRE_lookup
    (c f allowed forced : Nat) (present : Bool) (wanted : MarkedTowerRefinedAssemblyRawKey) :
    weightedTableLookup (markedTowerRefinedAssemblyPostFilter forced present
      (markedTowerRefinedAssemblyNativeRawTable c f allowed present)) wanted=
      markedTowerRefinedAssemblyFilteredRawQuery c f allowed forced present wanted := by
  classical
  unfold weightedTableLookup
  rw [marked_tower_refined_assembly_post_filter_ENTIRE_observation]
  refine Eq.trans (b := weightedTableObservation (markedTowerRefinedAssemblyNativeRawTable c f allowed present)
    (fun key => if markedTowerRefinedAssemblyRawAccepted forced present wanted then (if key=wanted then 1 else 0) else 0)) ?_ ?_
  · apply weighted_table_observation_congr
    intro key
    by_cases same : key=wanted
    · subst key
      split <;> simp only [ite_true]
    · simp only [same,ite_false,ite_self]
  · by_cases accepted : markedTowerRefinedAssemblyRawAccepted forced present wanted
    · simp only [accepted,ite_true,markedTowerRefinedAssemblyFilteredRawQuery]
      refine Eq.trans ?_ (marked_tower_refined_assembly_native_raw_ENTIRE_lookup c f allowed present wanted)
      unfold weightedTableLookup
      apply weighted_table_observation_congr
      intro key
      by_cases same : key=wanted <;> simp only [same,ite_true,ite_false]
    · simp only [accepted,ite_false,markedTowerRefinedAssemblyFilteredRawQuery]
      unfold weightedTableObservation
      simp only [Int.mul_zero]
      exact sum_map_zero_integer _

theorem marked_tower_refined_assembly_native_filtered_ENTIRE_original_observation
    (c f allowed : Nat) (ret : Option (Fin f)) (forced : Fin c → Bool)
    (observe : MarkedTowerRefinedAssemblyRawKey → Int) :
    weightedTableObservation (markedTowerRefinedAssemblyPostFilter
      (markedTowerLevelLiteralPackedMask (List.ofFn forced)) ret.isSome
      (markedTowerRefinedAssemblyNativeRawTable c f allowed ret.isSome)) observe=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) ret).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val ret).elements.map
          (fun escape => if (∀ i,forced i=true → assembly.val.focus i=none)
            then observe (markedTowerAssemblyPhysicalRefinedRawKey assembly.val ret escape) else 0)).sum)).sum := by
  classical
  rw [marked_tower_refined_assembly_post_filter_ENTIRE_observation,
    marked_tower_refined_assembly_native_raw_ENTIRE_original_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro assembly _
  apply congrArg List.sum
  apply List.map_congr_left
  intro escape _
  rw [propext (marked_tower_assembly_refined_raw_ENTIRE_physical_guard assembly.val ret escape forced)]
  split <;> simp_all

/-- The exact final key update of the _ffd_levelG assembly/slot double loop. -/
def markedTowerRefinedAssemblyParentKey (present : Bool) (key : MarkedTowerRefinedAssemblyRawKey)
    (slots : MarkedTowerRefinedMappedSlotKey) : MarkedTowerRefinedLevelRawKey :=
  markedTowerRefinedFinishParentKey (key.1,if present then key.2.2.2.1 else false) key.2.2.2.2 slots

noncomputable def markedTowerRefinedAssemblySlotRun (forced : Nat) (present : Bool)
    (assembly : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
    (slots : FiniteWeightedTable MarkedTowerRefinedMappedSlotKey) :
    FiniteWeightedTable MarkedTowerRefinedLevelRawKey :=
  weightedTableCompact (weightedTableBind (markedTowerRefinedAssemblyPostFilter forced present assembly)
    (fun key => weightedTablePushforward (markedTowerRefinedAssemblyParentKey present key) slots))

theorem marked_tower_refined_assembly_slots_ENTIRE_observation
    (forced : Nat) (present : Bool) (assembly : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
    (slots : FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)
    (observe : MarkedTowerRefinedLevelRawKey → Int) :
    weightedTableObservation (markedTowerRefinedAssemblySlotRun forced present assembly slots) observe=
      weightedTableObservation (markedTowerRefinedAssemblyPostFilter forced present assembly)
        (fun key => weightedTableObservation slots (fun slot => observe (markedTowerRefinedAssemblyParentKey present key slot))) := by
  classical
  rw [markedTowerRefinedAssemblySlotRun,weighted_table_compact_observation,weighted_table_bind_observation]
  simp only [weighted_table_pushforward_observation]

theorem marked_tower_refined_assembly_parent_ENTIRE_physical_coordinates {c f : Nat}
    (data : LevelAssemblyData (Fin c) (Fin f)) (ret : Option (Fin f))
    (escape : LevelFreeEscapeBits (finListing c) (finListing f) data ret)
    (slots : List MarkedTowerRefinedMappedSlotKey) :
    markedTowerRefinedAssemblyParentKey ret.isSome (markedTowerAssemblyPhysicalRefinedRawKey data ret escape)
      (slots.foldl markedTowerRefinedSlotProductKey ([],0,[]))=
      markedTowerRefinedParentRawKey
        ((levelAssemblyPlainKey (finListing c) (finListing f) data ret).1,
          (levelAssemblyPlainKey (finListing c) (finListing f) data ret).2.2)
        slots (markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing f) data ret escape) := by
  classical
  unfold markedTowerRefinedAssemblyParentKey markedTowerAssemblyPhysicalRefinedRawKey
  have flag : (if ret.isSome then (levelAssemblyPlainKey (finListing c) (finListing f) data ret).2.2 else false)=
      (levelAssemblyPlainKey (finListing c) (finListing f) data ret).2.2 := by
    cases ret <;> rfl
  change markedTowerRefinedFinishParentKey (_,if ret.isSome then _ else false) _ _=_
  rw [flag,marked_tower_refined_slot_product_ENTIRE_parent_coordinates]

/-- The native refined assembly engine, BOTH filters, the entire recursive
child dictionary product and final update count every independent physical
assembly/escape/child-graph choice at EVERY full key. Label allocations,
descriptor symmetries and J! division are subsequent, separate operations. -/
theorem marked_tower_refined_assembly_slots_ENTIRE_recursive_input_coefficient
    {c f : Nat} (allowed : Nat) (assemblyRet : Option (Fin f)) (forced : Fin c → Bool)
    (V : Fin c → Type u) (vertices : ∀ i,FiniteListing (V i))
    (h : ∀ i,V i) (marks children : ∀ i,V i → Prop) (ret : ∀ i,Option (V i))
    (color : Fin c → LevelSlotRootColor)
    (sub : Fin c → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (recursive : ∀ i key,weightedTableLookup (sub i) key=
      weightedTableLookup (markedTowerRefinedOriginalKeyStock (h:=h i)
        (vertices i) (marks i) (children i) (ret i)) key)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (markedTowerRefinedAssemblySlotRun
      (markedTowerLevelLiteralPackedMask (List.ofFn forced)) assemblyRet.isSome
      (markedTowerRefinedAssemblyNativeRawTable c f allowed assemblyRet.isSome)
      (markedTowerRefinedSlotProduct (fun i => markedTowerRefinedMappedSlotRun (color i) (sub i)))) wanted=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) assemblyRet).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val assemblyRet).elements.map
          (fun escape => if (∀ i,forced i=true → assembly.val.focus i=none) then
            ((generalPiListing (finListing c) (fun i => markedTowerLevelPhysicalMappedChoiceListing
              (vertices i) (h i) (marks i) (children i) (ret i))).elements.map (fun word =>
                if markedTowerRefinedParentRawKey
                  ((levelAssemblyPlainKey (finListing c) (finListing f) assembly.val assemblyRet).1,
                    (levelAssemblyPlainKey (finListing c) (finListing f) assembly.val assemblyRet).2.2)
                  (List.ofFn (fun i => markedTowerRefinedPhysicalMappedProjection (vertices i) (h i)
                    (marks i) (children i) (ret i) (color i) (word i)))
                  (markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing f) assembly.val assemblyRet escape)=wanted
                then (1 : Int) else 0)).sum else 0)).sum)).sum := by
  classical
  unfold weightedTableLookup
  rw [marked_tower_refined_assembly_slots_ENTIRE_observation,
    marked_tower_refined_assembly_native_filtered_ENTIRE_original_observation]
  apply congrArg List.sum
  apply List.map_congr_left
  intro assembly _
  apply congrArg List.sum
  apply List.map_congr_left
  intro escape _
  split
  · rw [marked_tower_refined_slot_product_ENTIRE_recursive_input_observation
      V vertices h marks children ret color sub recursive]
    apply congrArg List.sum
    apply List.map_congr_left
    intro word _
    rw [markedTowerRefinedSlotProductWord,
      marked_tower_refined_assembly_parent_ENTIRE_physical_coordinates]
    split <;> simp_all
  · rfl

/-- The dasm and refined dptree dictionary projections are disjoint. External
archive lookup is a separate input below, never assumed correct from a hit. -/
structure MarkedTowerRefinedAssemblyCache where
  dasm : List (MarkedTowerAssemblyCacheKey × FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
  dptree : List (MarkedTowerAssemblyCacheKey × FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)

def MarkedTowerRefinedAssemblyTableCorrect (key : MarkedTowerAssemblyCacheKey)
    (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey) : Prop :=
  ∀ observe,weightedTableObservation table observe=
    weightedTableObservation (markedTowerRefinedAssemblyNativeRawTable key.1 key.2.1 key.2.2.1 key.2.2.2) observe

def MarkedTowerRefinedAssemblyCacheModels (cache : MarkedTowerRefinedAssemblyCache) : Prop :=
  MarkedTowerSourceMemoModels MarkedTowerRefinedAssemblyTableCorrect cache.dasm ∧
    MarkedTowerSourceMemoModels MarkedTowerRefinedAssemblyTableCorrect cache.dptree

noncomputable def markedTowerRefinedAssemblyDPCached (key : MarkedTowerAssemblyCacheKey)
    (cache : MarkedTowerRefinedAssemblyCache) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey × MarkedTowerRefinedAssemblyCache :=
  match markedTowerSourceMemoFind key cache.dptree with
  | some table => (table,cache)
  | none =>
    let table := markedTowerRefinedAssemblyNativeRawTable key.1 key.2.1 key.2.2.1 key.2.2.2
    (table,{cache with dptree := markedTowerSourceMemoStore key table cache.dptree})

theorem marked_tower_refined_assembly_dp_cached_ENTIRE_dictionary
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedAssemblyCache)
    (models : MarkedTowerRefinedAssemblyCacheModels cache) :
    MarkedTowerRefinedAssemblyTableCorrect key (markedTowerRefinedAssemblyDPCached key cache).1 ∧
      MarkedTowerRefinedAssemblyCacheModels (markedTowerRefinedAssemblyDPCached key cache).2 := by
  cases found : markedTowerSourceMemoFind key cache.dptree with
  | some table =>
    simp only [markedTowerRefinedAssemblyDPCached,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ models.2 table found,models⟩
  | none =>
    have correct : MarkedTowerRefinedAssemblyTableCorrect key
        (markedTowerRefinedAssemblyNativeRawTable key.1 key.2.1 key.2.2.1 key.2.2.2) := fun _ => rfl
    simp only [markedTowerRefinedAssemblyDPCached,found]
    exact ⟨correct,models.1,marked_tower_source_memo_ENTIRE_store _ _ _ _ models.2 correct⟩

/-- Literal _ffd_asm lookup, external-hit branch and zero-filtered DP miss.
This projects the two mathematical dictionary namespaces; external file decoding
and its own I/O cache require their separate representation certificate. -/
noncomputable def markedTowerRefinedAssemblyRawCached
    (disk : MarkedTowerAssemblyCacheKey → Option (FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey))
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedAssemblyCache) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey × MarkedTowerRefinedAssemblyCache :=
  match markedTowerSourceMemoFind key cache.dasm with
  | some table => (table,cache)
  | none =>
    match disk key with
    | some table => (table,{cache with dasm := markedTowerSourceMemoStore key table cache.dasm})
    | none =>
      let run := markedTowerRefinedAssemblyDPCached key cache
      let table := weightedTableRemoveZeros run.1
      (table,{run.2 with dasm := markedTowerSourceMemoStore key table run.2.dasm})

theorem marked_tower_refined_assembly_raw_cached_ENTIRE_dictionary
    (disk : MarkedTowerAssemblyCacheKey → Option (FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey))
    (diskCorrect : ∀ key table,disk key=some table → MarkedTowerRefinedAssemblyTableCorrect key table)
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedAssemblyCache)
    (models : MarkedTowerRefinedAssemblyCacheModels cache) :
    MarkedTowerRefinedAssemblyTableCorrect key (markedTowerRefinedAssemblyRawCached disk key cache).1 ∧
      MarkedTowerRefinedAssemblyCacheModels (markedTowerRefinedAssemblyRawCached disk key cache).2 := by
  cases found : markedTowerSourceMemoFind key cache.dasm with
  | some table =>
    simp only [markedTowerRefinedAssemblyRawCached,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ models.1 table found,models⟩
  | none =>
    cases external : disk key with
    | some table =>
      have correct := diskCorrect key table external
      simp only [markedTowerRefinedAssemblyRawCached,found,external]
      exact ⟨correct,marked_tower_source_memo_ENTIRE_store _ _ _ _ models.1 correct,models.2⟩
    | none =>
      have dp := marked_tower_refined_assembly_dp_cached_ENTIRE_dictionary key cache models
      have filtered : MarkedTowerRefinedAssemblyTableCorrect key
          (weightedTableRemoveZeros (markedTowerRefinedAssemblyDPCached key cache).1) := by
        intro observe
        rw [weighted_table_remove_zeros_observation]
        exact dp.1 observe
      simp only [markedTowerRefinedAssemblyRawCached,found,external]
      exact ⟨filtered,marked_tower_source_memo_ENTIRE_store _ _ _ _ dp.2.1 filtered,dp.2.2⟩

def markedTowerRefinedAssemblyColdCache : MarkedTowerRefinedAssemblyCache := ⟨[],[]⟩

theorem marked_tower_refined_assembly_ENTIRE_cold_models :
    MarkedTowerRefinedAssemblyCacheModels markedTowerRefinedAssemblyColdCache :=
  ⟨marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _⟩

/-- With no external archived table the complete native dictionary is derived
without a loaded-table premise, at every raw key and every numeric budget. -/
theorem marked_tower_refined_assembly_raw_cached_ENTIRE_cold_dictionary
    (key : MarkedTowerAssemblyCacheKey) :
    MarkedTowerRefinedAssemblyTableCorrect key
        (markedTowerRefinedAssemblyRawCached (fun _ => none) key markedTowerRefinedAssemblyColdCache).1 ∧
      MarkedTowerRefinedAssemblyCacheModels
        (markedTowerRefinedAssemblyRawCached (fun _ => none) key markedTowerRefinedAssemblyColdCache).2 :=
  marked_tower_refined_assembly_raw_cached_ENTIRE_dictionary (fun _ => none)
    (by intro _ _ impossible; cases impossible) key _ marked_tower_refined_assembly_ENTIRE_cold_models

theorem marked_tower_refined_assembly_raw_cached_ENTIRE_hit
    (disk : MarkedTowerAssemblyCacheKey → Option (FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey))
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedAssemblyCache)
    (table : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
    (found : markedTowerSourceMemoFind key cache.dasm=some table) :
    markedTowerRefinedAssemblyRawCached disk key cache=(table,cache) := by
  simp only [markedTowerRefinedAssemblyRawCached,found]

theorem marked_tower_refined_assembly_raw_cached_ENTIRE_parent_present
    (disk : MarkedTowerAssemblyCacheKey → Option (FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey))
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedAssemblyCache) :
    markedTowerSourceMemoFind key (markedTowerRefinedAssemblyRawCached disk key cache).2.dasm=
      some (markedTowerRefinedAssemblyRawCached disk key cache).1 := by
  cases found : markedTowerSourceMemoFind key cache.dasm with
  | some table => simp only [markedTowerRefinedAssemblyRawCached,found]
  | none =>
    cases external : disk key <;>
      simp only [markedTowerRefinedAssemblyRawCached,found,external] <;>
      exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_refined_assembly_raw_cached_ENTIRE_repeat
    (disk : MarkedTowerAssemblyCacheKey → Option (FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey))
    (key : MarkedTowerAssemblyCacheKey) (cache : MarkedTowerRefinedAssemblyCache) :
    let first := markedTowerRefinedAssemblyRawCached disk key cache
    markedTowerRefinedAssemblyRawCached disk key first.2=(first.1,first.2) :=
  marked_tower_refined_assembly_raw_cached_ENTIRE_hit _ _ _ _
    (marked_tower_refined_assembly_raw_cached_ENTIRE_parent_present disk key cache)

/-- Actual cached raw rows preserve the entire parent double loop, not only
individual assembly coefficients. Arbitrary signed/duplicate stored rows are
permitted when their complete mathematical dictionary has been certified. -/
theorem marked_tower_refined_assembly_raw_cached_ENTIRE_parent_observation
    (disk : MarkedTowerAssemblyCacheKey → Option (FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey))
    (diskCorrect : ∀ key table,disk key=some table → MarkedTowerRefinedAssemblyTableCorrect key table)
    (c f allowed forced : Nat) (present : Bool) (cache : MarkedTowerRefinedAssemblyCache)
    (models : MarkedTowerRefinedAssemblyCacheModels cache)
    (slots : FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)
    (observe : MarkedTowerRefinedLevelRawKey → Int) :
    weightedTableObservation (markedTowerRefinedAssemblySlotRun forced present
      (markedTowerRefinedAssemblyRawCached disk (c,f,allowed,present) cache).1 slots) observe=
      weightedTableObservation (markedTowerRefinedAssemblySlotRun forced present
        (markedTowerRefinedAssemblyNativeRawTable c f allowed present) slots) observe := by
  rw [marked_tower_refined_assembly_slots_ENTIRE_observation,
    marked_tower_refined_assembly_slots_ENTIRE_observation,
    marked_tower_refined_assembly_post_filter_ENTIRE_observation,
    marked_tower_refined_assembly_post_filter_ENTIRE_observation]
  exact (marked_tower_refined_assembly_raw_cached_ENTIRE_dictionary disk diskCorrect
    (c,f,allowed,present) cache models).1 _

/-- Every full original physical fiber through the actual cold dasm/dptree
miss path, both production filters and the genuine recursive child product. -/
theorem marked_tower_refined_assembly_slots_ENTIRE_cold_cached_recursive_coefficient
    {c f : Nat} (allowed : Nat) (assemblyRet : Option (Fin f)) (forced : Fin c → Bool)
    (V : Fin c → Type u) (vertices : ∀ i,FiniteListing (V i))
    (h : ∀ i,V i) (marks children : ∀ i,V i → Prop) (ret : ∀ i,Option (V i))
    (color : Fin c → LevelSlotRootColor)
    (sub : Fin c → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (recursive : ∀ i key,weightedTableLookup (sub i) key=
      weightedTableLookup (markedTowerRefinedOriginalKeyStock (h:=h i)
        (vertices i) (marks i) (children i) (ret i)) key)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (markedTowerRefinedAssemblySlotRun
      (markedTowerLevelLiteralPackedMask (List.ofFn forced)) assemblyRet.isSome
      (markedTowerRefinedAssemblyRawCached (fun _ => none)
        (c,f,allowed,assemblyRet.isSome) markedTowerRefinedAssemblyColdCache).1
      (markedTowerRefinedSlotProduct (fun i => markedTowerRefinedMappedSlotRun (color i) (sub i)))) wanted=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) assemblyRet).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val assemblyRet).elements.map
          (fun escape => if (∀ i,forced i=true → assembly.val.focus i=none) then
            ((generalPiListing (finListing c) (fun i => markedTowerLevelPhysicalMappedChoiceListing
              (vertices i) (h i) (marks i) (children i) (ret i))).elements.map (fun word =>
                if markedTowerRefinedParentRawKey
                  ((levelAssemblyPlainKey (finListing c) (finListing f) assembly.val assemblyRet).1,
                    (levelAssemblyPlainKey (finListing c) (finListing f) assembly.val assemblyRet).2.2)
                  (List.ofFn (fun i => markedTowerRefinedPhysicalMappedProjection (vertices i) (h i)
                    (marks i) (children i) (ret i) (color i) (word i)))
                  (markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing f) assembly.val assemblyRet escape)=wanted
                then (1 : Int) else 0)).sum else 0)).sum)).sum := by
  refine Eq.trans ?_ (marked_tower_refined_assembly_slots_ENTIRE_recursive_input_coefficient
    allowed assemblyRet forced V vertices h marks children ret color sub recursive wanted)
  unfold weightedTableLookup
  exact marked_tower_refined_assembly_raw_cached_ENTIRE_parent_observation (fun _ => none)
    (by intro _ _ impossible; cases impossible) c f allowed
    (markedTowerLevelLiteralPackedMask (List.ofFn forced)) assemblyRet.isSome
    markedTowerRefinedAssemblyColdCache marked_tower_refined_assembly_ENTIRE_cold_models _ _

end ReducibleFlow.Formal


/-! Complete refined physical-label/descriptor census and canonical child induction. -/

namespace ReducibleFlow.Formal
open Classical
universe u w

/-- Complete selected degree/shot words survive arbitrary physical graph labels. -/
theorem marked_tower_refined_selected_word_ENTIRE_graph_iso
    {V : Type u} {W : Type w} {E : V → V → Prop} {F : W → W → Prop}
    (source : FiniteListing V) (target : FiniteListing W) (iso : GraphIso E F)
    (ret : Option V) (selected : V → Prop) (nextSelected : W → Prop)
    (pins : ∀ a,nextSelected (iso.forward a) ↔ selected a) :
    ((target.elements.filter (fun a => decide (nextSelected a))).map
      (fun a => (levelActualNonReturnDegree target F (ret.map iso.forward) a,
        levelActualReturnShot F (ret.map iso.forward) a))).mergeSort markedTowerLevelRawChildLE=
    ((source.elements.filter (fun a => decide (selected a))).map
      (fun a => (levelActualNonReturnDegree source E ret a,
        levelActualReturnShot E ret a))).mergeSort markedTowerLevelRawChildLE := by
  classical
  apply (marked_tower_source_child_sort_ENTIRE_permutation _ _).mpr
  apply List.perm_iff_count.mpr
  intro tag
  rw [marked_tower_refined_word_ENTIRE_filtered_count,marked_tower_refined_word_ENTIRE_filtered_count]
  symm
  apply selection_size_marked_relabel source target
    (⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩ : LabelIso V W)
  intro a
  simp only [decide_eq_true_eq,pins,level_actual_nonreturn_degree_iso source target iso ret a,
    level_actual_return_shot_iso iso ret a]

/-- All five refined coordinates are physical invariants, including repeated free pairs. -/
theorem marked_tower_flat_refined_key_ENTIRE_graph_iso
    {V : Type u} {W : Type w} {E : V → V → Prop} {F : W → W → Prop}
    (source : FiniteListing V) (target : FiniteListing W) (iso : GraphIso E F)
    (h : V) (marks children : V → Prop) (ret : Option V)
    (nextMarks nextChildren : W → Prop)
    (markPins : ∀ a,nextMarks (iso.forward a) ↔ marks a)
    (childPins : ∀ a,nextChildren (iso.forward a) ↔ children a) :
    markedTowerFlatRefinedLevelRawKey target F (iso.forward h) nextMarks nextChildren (ret.map iso.forward)=
      markedTowerFlatRefinedLevelRawKey source E h marks children ret := by
  let labels : LabelIso V W := ⟨iso.forward,iso.backward,iso.left_inverse,iso.right_inverse⟩
  have root (a : V) : iso.forward a≠iso.forward h ↔ a≠h :=
    not_congr ⟨label_iso_injective labels,congrArg iso.forward⟩
  have returned (a : V) : ret.map iso.forward≠some (iso.forward a) ↔ ret≠some a := by
    change ret.map labels.forward≠some (labels.forward a) ↔ ret≠some a
    exact not_congr (by rw [label_iso_option_some labels,labels.left_inverse])
  have child : markedTowerFlatRefinedChildWord target F (iso.forward h) nextChildren (ret.map iso.forward)=
      markedTowerFlatRefinedChildWord source E h children ret := by
    apply marked_tower_level_raw_child_words_ENTIRE_equal
    · exact List.pairwise_mergeSort marked_tower_level_raw_child_order_ENTIRE_transitive marked_tower_level_raw_child_order_ENTIRE_total _
    · exact List.pairwise_mergeSort marked_tower_level_raw_child_order_ENTIRE_transitive marked_tower_level_raw_child_order_ENTIRE_total _
    · intro tag
      rw [marked_tower_flat_refined_child_word_ENTIRE_count,marked_tower_flat_refined_child_word_ENTIRE_count]
      symm
      apply selection_size_marked_relabel source target labels
      intro a
      change (nextChildren (iso.forward a) ∧ iso.forward a≠iso.forward h ∧
        (levelActualNonReturnDegree target F (ret.map iso.forward) (iso.forward a),
          levelActualReturnShot F (ret.map iso.forward) (iso.forward a))=tag) ↔ _
      rw [childPins,root,level_actual_nonreturn_degree_iso source target iso ret a,level_actual_return_shot_iso iso ret a]
  have free : markedTowerFlatRefinedFreeWord target F (iso.forward h)
        (fun a => nextMarks a ∨ nextChildren a) (ret.map iso.forward)=
      markedTowerFlatRefinedFreeWord source E h (fun a => marks a ∨ children a) ret := by
    apply marked_tower_level_raw_child_words_ENTIRE_equal
    · exact List.pairwise_mergeSort marked_tower_level_raw_child_order_ENTIRE_transitive marked_tower_level_raw_child_order_ENTIRE_total _
    · exact List.pairwise_mergeSort marked_tower_level_raw_child_order_ENTIRE_transitive marked_tower_level_raw_child_order_ENTIRE_total _
    · intro tag
      rw [marked_tower_flat_refined_free_word_ENTIRE_count,marked_tower_flat_refined_free_word_ENTIRE_count]
      symm
      apply selection_size_marked_relabel source target labels
      intro a
      change (ret.map iso.forward≠some (iso.forward a) ∧ iso.forward a≠iso.forward h ∧
        ¬(nextMarks (iso.forward a) ∨ nextChildren (iso.forward a)) ∧
        (levelActualNonReturnDegree target F (ret.map iso.forward) (iso.forward a),
          levelActualReturnShot F (ret.map iso.forward) (iso.forward a))=tag) ↔ _
      rw [returned,root,markPins,childPins,level_actual_nonreturn_degree_iso source target iso ret a,level_actual_return_shot_iso iso ret a]
  have hard : markedTowerFlatRefinedHardShooters target F (iso.forward h) nextMarks (ret.map iso.forward)=
      markedTowerFlatRefinedHardShooters source E h marks ret := by
    symm
    apply selection_size_marked_relabel source target labels
    intro a
    change (nextMarks (iso.forward a) ∧ iso.forward a≠iso.forward h ∧
      levelActualReturnShot F (ret.map iso.forward) (iso.forward a)=true) ↔ _
    rw [markPins,root,level_actual_return_shot_iso iso ret a]
  unfold markedTowerFlatRefinedLevelRawKey
  rw [level_actual_full_degree_iso source target iso h,level_actual_return_shot_iso iso ret h,child,hard,free]

section OriginalRefinedRelabel
variable {V : Type u} {W : Type w}
    (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
    (h : V) (j : W) (marks children : V → Prop) (nextMarks nextChildren : W → Prop)
    (ret : Option V) (nextReturn : Option W)
    (roots : labels.forward h=j)
    (markPins : ∀ a,nextMarks (labels.forward a) ↔ marks a)
    (childPins : ∀ a,nextChildren (labels.forward a) ↔ children a)
    (returns : ret.map labels.forward=nextReturn)

/-- The genuine original-family forward map preserves the hierarchy-defined full key. -/
theorem marked_tower_original_refined_key_ENTIRE_relabel
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) ret) :
    markedTowerOriginalRefinedLevelRawKey target nextMarks nextChildren nextReturn
      (levelMarkedFlatGraphRelabel source target labels h j (fun a => marks a ∨ children a)
        (fun a => nextMarks a ∨ nextChildren a) ret nextReturn roots
        (fun a => or_congr (markPins a) (childPins a)) returns graph)=
      markedTowerOriginalRefinedLevelRawKey source marks children ret graph := by
  rw [marked_tower_original_flat_ENTIRE_refined_physical_key,
    marked_tower_original_flat_ENTIRE_refined_physical_key]
  have key := marked_tower_flat_refined_key_ENTIRE_graph_iso source target
    (transportedRelationIso labels graph.val) h marks children ret nextMarks nextChildren markPins childPins
  change markedTowerFlatRefinedLevelRawKey target (transportedRelation labels graph.val)
    (labels.forward h) nextMarks nextChildren (ret.map labels.forward)=_ at key
  rw [roots,returns] at key
  exact key

include labels roots markPins childPins returns in
/-- BOTH independent original graph maps identify every complete refined coefficient. -/
theorem marked_tower_refined_original_stock_ENTIRE_relabel_observation
    (observe : MarkedTowerRefinedLevelRawKey → Int) :
    weightedTableObservation (markedTowerRefinedOriginalKeyStock (h:=h) source marks children ret) observe=
      weightedTableObservation (markedTowerRefinedOriginalKeyStock (h:=j) target nextMarks nextChildren nextReturn) observe := by
  rw [marked_tower_refined_original_stock_ENTIRE_observation,
    marked_tower_refined_original_stock_ENTIRE_observation]
  apply weighted_sum_relabel_integer _ _
    (levelMarkedFlatGraphRelabelLabels source target labels h j (fun a => marks a ∨ children a)
      (fun a => nextMarks a ∨ nextChildren a) ret nextReturn roots
      (fun a => or_congr (markPins a) (childPins a)) returns)
  intro graph
  exact congrArg observe (marked_tower_original_refined_key_ENTIRE_relabel source target labels
    h j marks children nextMarks nextChildren ret nextReturn roots markPins childPins returns graph).symm

end OriginalRefinedRelabel

section RefinedAllocationFibers
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (first second : LevelSignatureAllocationStratum listing h marks children ret c signatures)

local notation "source" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) first.val
local notation "target" => LabelIso.backward (levelCompleteIndexedAllocationLabels colors) second.val
local notation "labels" => levelAllocationStratumLabelIso listing colors signatures first second

/-- The actual simultaneous allocation graft transport retains the entire refined key. -/
theorem marked_tower_allocation_graft_ENTIRE_refined_physical_key
    (data : LevelConeGraftData (LevelPartialRoot (source).val.partition) (LevelPartialFree (source).val.partition)
      (LevelPartialFiber (source).val.partition)) :
    markedTowerFlatRefinedLevelRawKey listing
      (levelPartialGraftRelation (target).val.partition (levelAllocationGraftDataTransport listing colors signatures first second data))
      h marks children ret=
    markedTowerFlatRefinedLevelRawKey listing (levelPartialGraftRelation (source).val.partition data) h marks children ret := by
  have key := marked_tower_flat_refined_key_ENTIRE_graph_iso listing listing
    (levelAllocationGraftGraphIso listing colors signatures first second data) h marks children ret marks children
    (fun a => (level_allocation_labels_global_mark colors first.val second.val labels a).symm)
    (fun a => (level_allocation_labels_global_child colors first.val second.val labels a).symm)
  change markedTowerFlatRefinedLevelRawKey listing _ ((labels).val.forward h) marks children (ret.map (labels).val.forward)=_ at key
  rw [level_allocation_labels_fix_entry first.val second.val labels,
    level_allocation_return_fixed listing colors signatures first second] at key
  exact key

end RefinedAllocationFibers

/-- Selection at the original hierarchy-defined five-component key. -/
def markedTowerRefinedOriginalSelection {V : Type u} {h : V}
    (listing : FiniteListing V) (marks children : V → Prop) (ret : Option V)
    (wanted : MarkedTowerRefinedLevelRawKey)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) ret) : Prop :=
  markedTowerOriginalRefinedLevelRawKey listing marks children ret graph=wanted

section CompleteRefinedAllocationCount
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (first second : LevelSignatureAllocationStratum listing h marks children ret c signatures)
    (wanted : MarkedTowerRefinedLevelRawKey)
local notation "selected" => markedTowerRefinedOriginalSelection (h:=h) listing marks children ret wanted
local notation "validLabels" => levelAllocationValidGraftLabels listing colors signatures first second

/-- Both allocation maps restrict to the full refined fiber, with no alphabet premise. -/
noncomputable def markedTowerRefinedAllocationFiberLabels :
    LabelIso (LevelMarkedAllocationDecorationFiber listing h marks children ret c selected colors first.val)
      (LevelMarkedAllocationDecorationFiber listing h marks children ret c selected colors second.val) := by
  have preserved (a b : LevelSignatureAllocationStratum listing h marks children ret c signatures)
      (data : {data : LevelConeGraftData
        (LevelPartialRoot (LabelIso.backward (levelCompleteIndexedAllocationLabels colors) a.val).val.partition)
        (LevelPartialFree (LabelIso.backward (levelCompleteIndexedAllocationLabels colors) a.val).val.partition)
        (LevelPartialFiber (LabelIso.backward (levelCompleteIndexedAllocationLabels colors) a.val).val.partition) //
          LevelMarkedDecorationSpec listing
            (LabelIso.backward (levelCompleteIndexedAllocationLabels colors) a.val).val.partition data
            (fun v => marks v ∨ children v) ret}) :
      selected (levelMarkedDecorationGraph listing h (fun v => marks v ∨ children v) ret
        ⟨(LabelIso.backward (levelCompleteIndexedAllocationLabels colors) b.val).val.partition,
          (levelAllocationValidGraftLabels listing colors signatures a b).forward data⟩) ↔
      selected (levelMarkedDecorationGraph listing h (fun v => marks v ∨ children v) ret
        ⟨(LabelIso.backward (levelCompleteIndexedAllocationLabels colors) a.val).val.partition,data⟩) := by
    unfold markedTowerRefinedOriginalSelection
    rw [marked_tower_original_flat_ENTIRE_refined_physical_key,
      marked_tower_original_flat_ENTIRE_refined_physical_key]
    change (markedTowerFlatRefinedLevelRawKey listing
      (levelPartialGraftRelation (LabelIso.backward (levelCompleteIndexedAllocationLabels colors) b.val).val.partition
        (levelAllocationGraftDataTransport listing colors signatures a b data.val)) h marks children ret=wanted) ↔
      (markedTowerFlatRefinedLevelRawKey listing
        (levelPartialGraftRelation (LabelIso.backward (levelCompleteIndexedAllocationLabels colors) a.val).val.partition data.val)
        h marks children ret=wanted)
    rw [marked_tower_allocation_graft_ENTIRE_refined_physical_key listing colors signatures a b data.val]
  exact ⟨(fun data => ⟨(validLabels).forward data.val,(preserved first second data.val).mpr data.property⟩),
    (fun data => ⟨(validLabels).backward data.val,(preserved second first data.val).mpr data.property⟩),
    (fun data => Subtype.ext ((validLabels).left_inverse data.val)),
    (fun data => Subtype.ext ((validLabels).right_inverse data.val))⟩

theorem marked_tower_refined_allocation_ENTIRE_fiber_count :
    finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors first.val⟩=
    finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors second.val⟩ := by
  let iso := markedTowerRefinedAllocationFiberLabels listing colors signatures first second wanted
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

end CompleteRefinedAllocationCount

section RefinedDescriptorPhysicalCount
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (wanted : MarkedTowerRefinedLevelRawKey)
local notation "selected" => markedTowerRefinedOriginalSelection (h:=h) listing marks children ret wanted

/-- An original independent physical fiber; this is not a recursive evaluator. -/
noncomputable def markedTowerRefinedSignaturePhysicalWeight (signatures : Fin c → LevelSlotSignature) : Nat :=
  match (levelSignatureAllocationStratumListing listing colors c signatures).elements with
  | [] => 0
  | allocation :: _ =>
      finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation.val⟩

/-- Every actual physical allocation has the same full refined fiber count.
Empty strata retain the genuine zero label factor. -/
theorem marked_tower_refined_signature_ENTIRE_physical_label_factor
    (signatures : Fin c → LevelSlotSignature) :
    ((levelSignatureAllocationStratumListing listing colors c signatures).elements.map (fun allocation =>
      finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation.val⟩)).sum=
    levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (List.ofFn signatures)*
      markedTowerRefinedSignaturePhysicalWeight listing colors wanted signatures := by
  let allocations := levelSignatureAllocationStratumListing listing colors c signatures
  let weight := fun allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures =>
    finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation.val⟩
  have count : allocations.elements.length=
      levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (List.ofFn signatures) :=
    (cardinality_from_listing ⟨allocations⟩ allocations).symm.trans
      (level_signature_allocation_stratum_count listing colors c signatures)
  change (allocations.elements.map weight).sum=_*(match allocations.elements with | [] => 0 | allocation :: _ => weight allocation)
  cases listed : allocations.elements with
  | nil =>
    simp only [listed,List.length_nil] at count
    rw [←count]
    rfl
  | cons representative rest =>
    have maps : allocations.elements.map weight=allocations.elements.map (fun _ => weight representative) :=
      List.map_congr_left (fun allocation _ =>
        marked_tower_refined_allocation_ENTIRE_fiber_count listing colors signatures allocation representative wanted)
    have constant := congrArg List.sum maps
    rw [sum_map_constant,count] at constant
    simpa only [listed] using constant

/-- Whole independent physical decoration stock at one ordered descriptor word. -/
noncomputable def markedTowerRefinedDescriptorPhysicalWeight
    (word : LevelSlotSignatureWord (listing.elements.length-1) c) : Nat :=
  finiteCardinality ⟨levelMarkedSignatureWordDecorationsListing listing h marks children ret c selected colors word⟩

theorem marked_tower_refined_descriptor_ENTIRE_physical_label_factor
    (word : LevelSlotSignatureWord (listing.elements.length-1) c) :
    markedTowerRefinedDescriptorPhysicalWeight listing colors wanted word=
      levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList word)*
      markedTowerRefinedSignaturePhysicalWeight listing colors wanted (fun i => (word.val i).val) := by
  exact (cardinality_sigma (levelSignatureAllocationStratumListing listing colors c (fun i => (word.val i).val))
    (fun allocation => ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation.val⟩)
    ⟨levelMarkedSignatureWordDecorationsListing listing h marks children ret c selected colors word⟩).trans
      (marked_tower_refined_signature_ENTIRE_physical_label_factor listing colors wanted _)

/-- No exchangeability assumption: both physical reindexing maps preserve the full fiber. -/
theorem marked_tower_refined_descriptor_ENTIRE_physical_sorted_class
    (first second : LevelSlotSignatureWord (listing.elements.length-1) c)
    (same : markedTowerLevelSortedDescriptors first=markedTowerLevelSortedDescriptors second) :
    markedTowerRefinedDescriptorPhysicalWeight listing colors wanted first=
      markedTowerRefinedDescriptorPhysicalWeight listing colors wanted second := by
  let base := markedTowerLevelSameSortedLabels first second same
  have recovered : markedTowerLevelSignatureWordReindex base.val second=first := by
    apply Subtype.ext
    funext i
    exact base.property i
  have invariant := marked_tower_level_word_reindex_ENTIRE_selected_count listing colors selected base.val second
  rw [recovered] at invariant
  exact invariant.symm

/-- The literal Counter multiplicity weights the genuine full-key physical fibers. -/
noncomputable def markedTowerRefinedSortedPhysicalNumerator : Nat :=
  ((markedTowerLevelSortedWordsListing (listing.elements.length-1) c).elements.map (fun sorted =>
    (Factorial c / markedTowerLevelDescriptorCounterFactor sorted.val)*
      markedTowerRefinedDescriptorPhysicalWeight listing colors wanted sorted.val)).sum

/-- Repeated descriptors and every distinct ordering are counted before J! division. -/
theorem marked_tower_refined_sorted_ENTIRE_physical_numerator :
    markedTowerRefinedSortedPhysicalNumerator (c:=c) listing colors wanted=
      ((levelSlotSignatureWordListing (listing.elements.length-1) c).elements.map
        (markedTowerRefinedDescriptorPhysicalWeight listing colors wanted)).sum := by
  let classSum := ((markedTowerLevelSortedDescriptorListing (listing.elements.length-1) c).elements.map
    (fun descriptor =>
      (Factorial c / markedTowerLevelDescriptorMultiplicityFactor (markedTowerLevelSortedDescriptorRepresentative descriptor))*
      markedTowerRefinedDescriptorPhysicalWeight listing colors wanted (markedTowerLevelSortedDescriptorRepresentative descriptor))).sum
  have allWords : classSum=((levelSlotSignatureWordListing (listing.elements.length-1) c).elements.map
      (markedTowerRefinedDescriptorPhysicalWeight listing colors wanted)).sum := by
    have grouped := finite_tag_image_weighted_sum (levelSlotSignatureWordListing (listing.elements.length-1) c)
      markedTowerLevelSortedDescriptors (markedTowerRefinedDescriptorPhysicalWeight listing colors wanted)
      (marked_tower_refined_descriptor_ENTIRE_physical_sorted_class listing colors wanted)
    simp only [marked_tower_level_sorted_descriptor_ENTIRE_fiber_count] at grouped
    exact grouped.symm
  refine Eq.trans ?_ allWords
  symm
  apply weighted_sum_relabel _ _ (markedTowerLevelDescriptorClassSortedLabels (listing.elements.length-1) c)
  intro descriptor
  simp only [←marked_tower_level_descriptor_ENTIRE_Counter_factor]
  change (Factorial c / markedTowerLevelDescriptorMultiplicityFactor (markedTowerLevelSortedDescriptorRepresentative descriptor))*
      markedTowerRefinedDescriptorPhysicalWeight listing colors wanted (markedTowerLevelSortedDescriptorRepresentative descriptor)=
    (Factorial c / markedTowerLevelDescriptorMultiplicityFactor (markedTowerLevelSortedWord (markedTowerLevelSortedDescriptorRepresentative descriptor)))*
      markedTowerRefinedDescriptorPhysicalWeight listing colors wanted (markedTowerLevelSortedWord (markedTowerLevelSortedDescriptorRepresentative descriptor))
  have same := (marked_tower_level_sorted_word_ENTIRE_tag (markedTowerLevelSortedDescriptorRepresentative descriptor)).symm
  rw [marked_tower_level_descriptor_repeat_factor_ENTIRE_sorted_class _ _ same,
    marked_tower_refined_descriptor_ENTIRE_physical_sorted_class listing colors wanted _ _ same]

/-- Complete independent allocation fibers, actual descriptor multiplicities and
J! count every ORIGINAL graph at the hierarchy-defined full refined key. -/
theorem marked_tower_refined_sorted_ENTIRE_original_graph_scaled :
    markedTowerRefinedSortedPhysicalNumerator (c:=c) listing colors wanted=
      finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun a => marks a ∨ children a) ret c selected⟩*Factorial c := by
  rw [marked_tower_refined_sorted_ENTIRE_physical_numerator]
  have original := level_marked_graph_signature_sum_scaled listing h marks children ret c selected colors
  have each (word : LevelSlotSignatureWord (listing.elements.length-1) c) :
      markedTowerRefinedDescriptorPhysicalWeight listing colors wanted word=
        ((levelSignatureAllocationStratumListing listing colors c (fun i => (word.val i).val)).elements.map
          (fun allocation => finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c selected colors allocation.val⟩)).sum :=
    cardinality_sigma _ _ ⟨levelMarkedSignatureWordDecorationsListing listing h marks children ret c selected colors word⟩
  exact (congrArg List.sum (List.map_congr_left (fun word _ => each word))).trans original.symm

/-- Exact aggregate division, with zero remainder, for EVERY original full-key fiber. -/
theorem marked_tower_refined_sorted_ENTIRE_original_graph_divmod :
    markedTowerRefinedSortedPhysicalNumerator (c:=c) listing colors wanted / Factorial c=
      finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun a => marks a ∨ children a) ret c selected⟩ ∧
    markedTowerRefinedSortedPhysicalNumerator (c:=c) listing colors wanted % Factorial c=0 := by
  rw [marked_tower_refined_sorted_ENTIRE_original_graph_scaled]
  exact ⟨Nat.mul_div_cancel _ (factorial_positive c),Nat.mul_mod_left _ _⟩

/-- The sorted physical numerator uses the proved literal color/entry label
factor, retaining empty signature strata and all five refined coordinates. -/
theorem marked_tower_refined_sorted_ENTIRE_label_and_descriptor_factors :
    markedTowerRefinedSortedPhysicalNumerator (c:=c) listing colors wanted=
      ((markedTowerLevelSortedWordsListing (listing.elements.length-1) c).elements.map (fun sorted =>
        (Factorial c / markedTowerLevelDescriptorCounterFactor sorted.val)*
          (levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
            (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (levelSlotSignatureWordList sorted.val)*
          markedTowerRefinedSignaturePhysicalWeight listing colors wanted (fun i => (sorted.val.val i).val)))).sum := by
  unfold markedTowerRefinedSortedPhysicalNumerator
  simp only [marked_tower_refined_descriptor_ENTIRE_physical_label_factor listing colors wanted]

end RefinedDescriptorPhysicalCount

/-- Sum every derived physical cone stratum once at each full original key. -/
noncomputable def markedTowerRefinedPhysicalCompleteCoefficient {V : Type u} {h : V}
    (listing : FiniteListing V) {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) (wanted : MarkedTowerRefinedLevelRawKey) : Nat :=
  ((finListing (listing.elements.length-1+1)).elements.map (fun c =>
    markedTowerRefinedSortedPhysicalNumerator (c:=c.val) listing colors wanted / Factorial c.val)).sum

theorem marked_tower_refined_physical_ENTIRE_complete_original_coefficient
    {V : Type u} {h : V} (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    (markedTowerRefinedPhysicalCompleteCoefficient listing colors wanted : Int)=
      weightedTableLookup (markedTowerRefinedOriginalKeyStock (h:=h) listing marks children ret) wanted := by
  rw [marked_tower_refined_original_stock_ENTIRE_full_fiber]
  apply congrArg Int.ofNat
  unfold markedTowerRefinedPhysicalCompleteCoefficient
  have each (c : Fin (listing.elements.length-1+1)) :=
    (marked_tower_refined_sorted_ENTIRE_original_graph_divmod (c:=c.val) listing colors wanted).1
  have complete := level_marked_graph_complete_cone_sum listing h (fun a => marks a ∨ children a) ret
    (markedTowerRefinedOriginalSelection (h:=h) listing marks children ret wanted)
  exact (congrArg List.sum (List.map_congr_left (fun c _ => each c))).trans complete.symm

/-- Canonical colored physical graph coefficients, used only as the induction
specification for the genuine recursive evaluator. -/
noncomputable def markedTowerRefinedNumericOriginalStock (bound mu chi : Nat) (present : Bool) :
    FiniteWeightedTable MarkedTowerRefinedLevelRawKey :=
  markedTowerRefinedOriginalKeyStock
    (h:=levelNumericInputEntry bound mu chi present) (levelNumericInputListing bound mu chi present)
    LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn bound mu chi present)

/-- Both canonical-input label maps preserve every full refined coefficient;
no bound on free words, alphabet premise or supplied allocation is used. -/
theorem marked_tower_refined_numeric_original_ENTIRE_physical_observation
    {V : Type u} {h : V} (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (observe : MarkedTowerRefinedLevelRawKey → Int) :
    weightedTableObservation (markedTowerRefinedOriginalKeyStock (h:=h) listing marks children ret) observe=
      weightedTableObservation (markedTowerRefinedNumericOriginalStock (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome) observe := by
  exact marked_tower_refined_original_stock_ENTIRE_relabel_observation listing
    (levelNumericInputListing _ _ _ _) (levelMarkedCanonicalInputLabels listing colors).val h
    (levelNumericInputEntry _ _ _ _) marks children LevelNumericInputMark LevelNumericInputChild
    ret (levelNumericInputReturn _ _ _ _) (level_marked_canonical_input_entry listing colors)
    (level_marked_canonical_input_marks listing colors) (level_marked_canonical_input_children listing colors)
    (level_marked_canonical_input_return listing colors) observe

/-- An actual recursive child table certified on canonical input labels has
its exact coefficient on EVERY independently allocated original physical cell. -/
theorem marked_tower_refined_child_induction_ENTIRE_physical_coefficient
    {V : Type u} {h : V} (listing : FiniteListing V)
    {marks children : V → Prop} {ret : Option V} (colors : LevelSlotColorSpec h marks children ret)
    (sub : FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (recursive : ∀ key,weightedTableLookup sub key=
      weightedTableLookup (markedTowerRefinedNumericOriginalStock (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome) key)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup sub wanted=
      weightedTableLookup (markedTowerRefinedOriginalKeyStock (h:=h) listing marks children ret) wanted :=
  (recursive wanted).trans
    (marked_tower_refined_numeric_original_ENTIRE_physical_observation listing colors _).symm


section RefinedAllocatedRecursiveConvolution
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)
local notation "partition" => LevelIndexedPartialPartition.partition (Subtype.val (levelRecursiveAllocationIndexed colors (Subtype.val allocation)))
local notation "roots" => levelRecursiveAllocationRoot colors allocation.val
local notation "cells" => (fun i => levelPartialFiberListing listing partition (roots i))
local notation "entries" => (fun i => levelPartialFiberRoot partition (roots i))
local notation "properMarks" => (fun i vertex => marks (Subtype.val vertex) ∧ vertex ≠ entries i)
local notation "properChildren" => (fun i vertex => children (Subtype.val vertex) ∧ vertex ≠ entries i)
local notation "returns" => (fun i => levelPartialContentReturn partition ret (roots i))

/-- The literal signature child query has EVERY coefficient of the actual
independent returned cell, with entry colors removed and its physical return. -/
theorem marked_tower_refined_allocated_child_ENTIRE_recursive_coefficient
    (sub : Fin c → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (recursive : ∀ i key,weightedTableLookup (sub i) key=
      weightedTableLookup (markedTowerRefinedNumericOriginalStock ((signatures i).size-1)
        (levelSlotRecursiveMarkBudget (signatures i)) (levelSlotRecursiveChildBudget (signatures i))
        (signatures i).absorbed) key)
    (i : Fin c) (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (sub i) wanted=
      weightedTableLookup (markedTowerRefinedOriginalKeyStock (h:=entries i)
        (cells i) (properMarks i) (properChildren i) (returns i)) wanted := by
  apply marked_tower_refined_child_induction_ENTIRE_physical_coefficient (cells i)
    (level_recursive_allocation_input_colors colors allocation.val i) (sub i) _ wanted
  intro key
  have coordinates :
      ((cells i).elements.length-1,selectionSize (cells i).elements (properMarks i),
        selectionSize (cells i).elements (properChildren i),(returns i).isSome)=
      ((signatures i).size-1,levelSlotRecursiveMarkBudget (signatures i),
        levelSlotRecursiveChildBudget (signatures i),(signatures i).absorbed) :=
    Prod.ext (congrArg (fun size => size-1) (level_recursive_signature_fiber_size listing colors signatures allocation i))
      (Prod.ext (level_recursive_signature_actual_mark_budget listing colors signatures allocation i)
        (Prod.ext (level_recursive_signature_actual_child_budget listing colors signatures allocation i)
          (level_recursive_signature_return_flag listing colors signatures allocation i)))
  have query := congrArg (fun coordinates : Nat × Nat × Nat × Bool =>
    weightedTableLookup (markedTowerRefinedNumericOriginalStock coordinates.1 coordinates.2.1
      coordinates.2.2.1 coordinates.2.2.2) key) coordinates
  exact (recursive i key).trans query.symm

/-- Refined projection of each genuinely independent allocated returned graph
and its legal portal bit, retaining every repeated free and child pair. -/
noncomputable def markedTowerRefinedAllocatedMappedProjection (i : Fin c)
    (choice : MarkedTowerLevelAllocatedMappedChoice listing colors allocation.val i) :
    MarkedTowerRefinedMappedSlotKey :=
  markedTowerRefinedPhysicalMappedProjection (cells i) (entries i)
    (properMarks i) (properChildren i) (returns i) (signatures i).rootColor choice

/-- All canonical child induction hypotheses feed the ENTIRE refined cartesian
slot convolution on EACH independent physical parent allocation. -/
theorem marked_tower_refined_allocated_slots_ENTIRE_recursive_observation
    (sub : Fin c → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (recursive : ∀ i key,weightedTableLookup (sub i) key=
      weightedTableLookup (markedTowerRefinedNumericOriginalStock ((signatures i).size-1)
        (levelSlotRecursiveMarkBudget (signatures i)) (levelSlotRecursiveChildBudget (signatures i))
        (signatures i).absorbed) key)
    (observe : MarkedTowerRefinedMappedSlotKey → Int) :
    weightedTableObservation (markedTowerRefinedSlotProduct (fun i =>
      markedTowerRefinedMappedSlotRun (signatures i).rootColor (sub i))) observe=
      ((generalPiListing (finListing c) (fun i =>
        markedTowerLevelAllocatedMappedChoiceListing listing colors allocation.val i)).elements.map
          (fun word => observe (markedTowerRefinedSlotProductWord ([],0,[]) (fun i =>
            markedTowerRefinedAllocatedMappedProjection listing colors signatures allocation i (word i))))).sum :=
  marked_tower_refined_slot_product_ENTIRE_recursive_input_observation _ cells entries
    properMarks properChildren returns (fun i => (signatures i).rootColor) sub
    (marked_tower_refined_allocated_child_ENTIRE_recursive_coefficient listing colors signatures allocation sub recursive) observe

/-- The actual cold assembly cache and both production guards join the
signature-indexed recursive queries to ALL physical child graphs/portal bits,
assembly choices and free escapes on EVERY independent parent allocation. -/
theorem marked_tower_refined_allocated_cold_assembly_ENTIRE_recursive_coefficient
    (sub : Fin c → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (recursive : ∀ i key,weightedTableLookup (sub i) key=
      weightedTableLookup (markedTowerRefinedNumericOriginalStock ((signatures i).size-1)
        (levelSlotRecursiveMarkBudget (signatures i)) (levelSlotRecursiveChildBudget (signatures i))
        (signatures i).absorbed) key)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    let allowed := (markedTowerLevelLiteralMaskPair (List.ofFn signatures)).1
    let f := levelRecursiveAllocationFreeCount listing colors allocation.val
    let assemblyRet := levelRecursiveAllocationAssemblyReturn listing colors allocation.val
    weightedTableLookup (markedTowerRefinedAssemblySlotRun
      (markedTowerLevelLiteralPackedMask (List.ofFn (fun i => (signatures i).absorbed))) assemblyRet.isSome
      (markedTowerRefinedAssemblyRawCached (fun _ => none)
        (c,f,allowed,assemblyRet.isSome) markedTowerRefinedAssemblyColdCache).1
      (markedTowerRefinedSlotProduct (fun i => markedTowerRefinedMappedSlotRun (signatures i).rootColor (sub i)))) wanted=
      ((levelAssemblyListing (finListing c) (finListing f) (fun i => allowed.testBit i.val=true) assemblyRet).elements.map
        (fun assembly => ((levelFreeEscapeBitsListing (finListing c) (finListing f) assembly.val assemblyRet).elements.map
          (fun escape => if (∀ i,(signatures i).absorbed=true → assembly.val.focus i=none) then
            ((generalPiListing (finListing c) (fun i =>
              markedTowerLevelAllocatedMappedChoiceListing listing colors allocation.val i)).elements.map (fun word =>
                if markedTowerRefinedParentRawKey
                  ((levelAssemblyPlainKey (finListing c) (finListing f) assembly.val assemblyRet).1,
                    (levelAssemblyPlainKey (finListing c) (finListing f) assembly.val assemblyRet).2.2)
                  (List.ofFn (fun i => markedTowerRefinedAllocatedMappedProjection listing colors signatures allocation i (word i)))
                  (markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing f) assembly.val assemblyRet escape)=wanted
                then (1 : Int) else 0)).sum else 0)).sum)).sum :=
  marked_tower_refined_assembly_slots_ENTIRE_cold_cached_recursive_coefficient
    (markedTowerLevelLiteralMaskPair (List.ofFn signatures)).1
    (levelRecursiveAllocationAssemblyReturn listing colors allocation.val) (fun i => (signatures i).absorbed)
    _ cells entries properMarks properChildren returns (fun i => (signatures i).rootColor) sub
    (marked_tower_refined_allocated_child_ENTIRE_recursive_coefficient listing colors signatures allocation sub recursive) wanted


/-- BOTH actual original full-key allocation/component maps retain every
assembly, original child graph, legal portal bit and independent free escape. -/
noncomputable def markedTowerRefinedAllocationComponentLabels (wanted : MarkedTowerRefinedLevelRawKey) :
    LabelIso (LevelMarkedAllocationDecorationFiber listing h marks children ret c
      (markedTowerRefinedOriginalSelection (h:=h) listing marks children ret wanted) colors allocation.val)
      {components : LevelPartialRecursiveComponents listing partition (fun v => marks v ∨ children v) ret //
        markedTowerFlatRefinedLevelRawKey listing
          (levelPartialGraftRelation partition
            (levelPartialRecursiveComponentsData listing partition (fun v => marks v ∨ children v) ret components))
          h marks children ret=wanted} := by
  let iso := levelPartialRecursiveComponentLabels listing partition (fun v => marks v ∨ children v) ret
    (fun v selected => selected.elim (colors.markNonroot v) (colors.childNonroot v))
    (fun r returned => ⟨(colors.properReturn r returned).1.symm,
      fun selected => selected.elim (colors.properReturn r returned).2.1 (colors.properReturn r returned).2.2⟩)
    (levelRecursiveAllocationIndexed colors allocation.val).property.2
  refine markedSubtypeLabels iso _ _ ?_
  intro data
  unfold markedTowerRefinedOriginalSelection
  rw [marked_tower_original_flat_ENTIRE_refined_physical_key]
  have recovered := congrArg Subtype.val (iso.left_inverse data)
  change levelPartialRecursiveComponentsData listing partition (fun v => marks v ∨ children v) ret
    (iso.forward data)=data.val at recovered
  rw [recovered]
  rfl

/-- The complete refined allocation factor counts its GENUINE independent
recursive components, including every free-escape word, at the same key. -/
theorem marked_tower_refined_allocation_ENTIRE_original_component_count
    (wanted : MarkedTowerRefinedLevelRawKey) :
    finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c
      (markedTowerRefinedOriginalSelection (h:=h) listing marks children ret wanted) colors allocation.val⟩=
      finiteCardinality ⟨levelPartialRecursiveSelectedListing listing partition
        (fun v => marks v ∨ children v) ret
        (fun E => markedTowerFlatRefinedLevelRawKey listing E h marks children ret=wanted)⟩ := by
  let iso := markedTowerRefinedAllocationComponentLabels listing colors signatures allocation wanted
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

/-- The original full-key fiber sums ALL independent original assemblies,
returned children and BOTH legal escape populations; no bit is fixed to true. -/
theorem marked_tower_refined_allocation_ENTIRE_original_recursive_sum
    (wanted : MarkedTowerRefinedLevelRawKey) :
    finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c
      (markedTowerRefinedOriginalSelection (h:=h) listing marks children ret wanted) colors allocation.val⟩=
      ((levelPartialRecursiveAssemblyListing listing partition (fun v => marks v ∨ children v) ret).elements.map
        (fun assembly => ((levelPartialRecursiveContentsListing listing partition
          (fun v => marks v ∨ children v) ret).elements.map (fun contents =>
            finiteCardinality ⟨levelPartialRecursiveSelectedBitsListing listing partition
              (fun v => marks v ∨ children v) ret
              (fun E => markedTowerFlatRefinedLevelRawKey listing E h marks children ret=wanted)
              assembly contents⟩)).sum)).sum :=
  (marked_tower_refined_allocation_ENTIRE_original_component_count listing colors signatures allocation wanted).trans
    (level_partial_recursive_selected_sum listing partition (fun v => marks v ∨ children v) ret
      (fun E => markedTowerFlatRefinedLevelRawKey listing E h marks children ret=wanted))

end RefinedAllocatedRecursiveConvolution
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u v w z

/-- Both independent free-escape transports preserve the actual zero-degree
forcing rule and physical return under arbitrary cone/free labels. -/
noncomputable def markedTowerAssemblyFreeEscapeLabels
    {C : Type u} {D : Type v} {F : Type w} {G : Type z}
    (sourceCones : FiniteListing C) (targetCones : FiniteListing D)
    (sourceFrees : FiniteListing F) (targetFrees : FiniteListing G)
    (cones : LabelIso C D) (frees : LabelIso F G) (data : LevelAssemblyData C F) (ret : Option F) :
    LabelIso (LevelFreeEscapeBits sourceCones sourceFrees data ret)
      (LevelFreeEscapeBits targetCones targetFrees (transportAllLevelAssemblyData cones frees data)
        (ret.map frees.forward)) where
  forward := fun escape => ⟨fun f => escape.val (frees.backward f),
    level_all_transport_free_escape_rule sourceCones targetCones sourceFrees targetFrees cones frees data ret
      escape.val escape.property⟩
  backward := fun escape => ⟨fun f => escape.val (frees.forward f),by
    intro f zero
    apply escape.property (frees.forward f)
    rw [level_all_transport_nonreturn_degree sourceCones targetCones sourceFrees targetFrees cones frees data ret f]
    exact zero⟩
  left_inverse := fun escape => Subtype.ext (funext (fun f => congrArg escape.val (frees.left_inverse f)))
  right_inverse := fun escape => Subtype.ext (funext (fun f => congrArg escape.val (frees.right_inverse f)))

/-- Literal full degree/return pairs survive each independent escape transport. -/
theorem marked_tower_assembly_escape_ENTIRE_refined_pair_transport
    {C : Type u} {D : Type v} {F : Type w} {G : Type z}
    (sourceCones : FiniteListing C) (targetCones : FiniteListing D)
    (sourceFrees : FiniteListing F) (targetFrees : FiniteListing G)
    (cones : LabelIso C D) (frees : LabelIso F G) (data : LevelAssemblyData C F) (ret : Option F)
    (escape : LevelFreeEscapeBits sourceCones sourceFrees data ret) (f : F) :
    levelFreeRefinedKey targetCones targetFrees (transportAllLevelAssemblyData cones frees data)
      ((markedTowerAssemblyFreeEscapeLabels sourceCones targetCones sourceFrees targetFrees cones frees data ret).forward escape).val
      (ret.map frees.forward) (frees.forward f)=
        levelFreeRefinedKey sourceCones sourceFrees data escape.val ret f := by
  unfold levelFreeRefinedKey
  rw [level_free_base_degree,level_free_base_degree,
    level_all_transport_nonreturn_degree sourceCones targetCones sourceFrees targetFrees cones frees data ret f,
    level_all_transport_return_shot cones frees data ret f]
  change (_,_) = (_,_)
  simp only [markedTowerAssemblyFreeEscapeLabels,frees.left_inverse]

/-- The ENTIRE sorted physical assembly word, including repetitions and the
single excluded virtual return, is preserved under both label populations. -/
theorem marked_tower_assembly_escape_ENTIRE_refined_word_transport
    {C : Type u} {D : Type v} {F : Type w} {G : Type z}
    (sourceCones : FiniteListing C) (targetCones : FiniteListing D)
    (sourceFrees : FiniteListing F) (targetFrees : FiniteListing G)
    (cones : LabelIso C D) (frees : LabelIso F G) (data : LevelAssemblyData C F) (ret : Option F)
    (escape : LevelFreeEscapeBits sourceCones sourceFrees data ret) :
    markedTowerAssemblyPhysicalRefinedWord targetCones targetFrees (transportAllLevelAssemblyData cones frees data)
      (ret.map frees.forward)
      ((markedTowerAssemblyFreeEscapeLabels sourceCones targetCones sourceFrees targetFrees cones frees data ret).forward escape)=
        markedTowerAssemblyPhysicalRefinedWord sourceCones sourceFrees data ret escape := by
  apply marked_tower_level_raw_child_words_ENTIRE_equal
  · exact List.pairwise_mergeSort marked_tower_level_raw_child_order_ENTIRE_transitive marked_tower_level_raw_child_order_ENTIRE_total _
  · exact List.pairwise_mergeSort marked_tower_level_raw_child_order_ENTIRE_transitive marked_tower_level_raw_child_order_ENTIRE_total _
  · intro tag
    rw [markedTowerAssemblyPhysicalRefinedWord,markedTowerAssemblyPhysicalRefinedWord,
      (List.mergeSort_perm _ _).count_eq,(List.mergeSort_perm _ _).count_eq,
      marked_tower_refined_word_ENTIRE_filtered_count,marked_tower_refined_word_ENTIRE_filtered_count]
    symm
    apply selection_size_marked_relabel sourceFrees targetFrees frees
    intro f
    simp only [decide_eq_true_eq]
    have returned : ret.map frees.forward≠some (frees.forward f) ↔ ret≠some f :=
      not_congr (by rw [label_iso_option_some frees,frees.left_inverse])
    rw [returned,marked_tower_assembly_escape_ENTIRE_refined_pair_transport]

section RefinedIndependentComponents
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (allocation : LevelColoredSlotArray h marks children ret c)
local notation "partition" => LevelIndexedPartialPartition.partition (Subtype.val (levelRecursiveAllocationIndexed colors allocation))
local notation "roots" => levelRecursiveAllocationRoot colors allocation
local notation "rootLabels" => levelIndexedPartialRootLabels (Subtype.val (levelRecursiveAllocationIndexed colors allocation))

/-- Extraction of independently supplied physical returned graphs and their
legal portal bits into the literal ordered child population. -/
noncomputable def markedTowerLevelAllocatedExtractWord
    (contents : LevelPartialRecursiveContents partition (fun v => marks v ∨ children v) ret)
    (own : LevelPartialRecursiveOwnBits partition (fun v => marks v ∨ children v) ret contents) :
    ∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation i := by
  intro i
  let graph : LevelMarkedFlatGraph (LevelPartialFiber partition (roots i)) (levelPartialFiberRoot partition (roots i))
      (fun v => (marks v.val ∧ v≠levelPartialFiberRoot partition (roots i)) ∨
        (children v.val ∧ v≠levelPartialFiberRoot partition (roots i)))
      (levelPartialContentReturn partition ret (roots i)) := ⟨(contents (roots i)).val,by
        have predicates : (fun v : LevelPartialFiber partition (roots i) =>
            (marks v.val ∧ v≠levelPartialFiberRoot partition (roots i)) ∨
              (children v.val ∧ v≠levelPartialFiberRoot partition (roots i)))=
            (fun v => (marks v.val ∨ children v.val) ∧ v≠levelPartialFiberRoot partition (roots i)) :=
          funext (fun _ => propext or_and_right.symm)
        rw [predicates]
        exact (contents (roots i)).property⟩
  refine ⟨graph,own.val (roots i),?_⟩
  intro forced
  apply (level_partial_recursive_own_rule_numeric listing partition (fun v => marks v ∨ children v) ret
    contents own.val).mp own.property (roots i)
  change (bipartiteOutDegree _ _ _)-bitValue (levelActualReturnShot _ _ _)=0 at forced ⊢
  exact forced

/-- Child graphs and portal bits are recovered simultaneously in both directions. -/
noncomputable def markedTowerLevelAllocatedChildWordLabels :
    LabelIso (Sigma fun contents : LevelPartialRecursiveContents partition (fun v => marks v ∨ children v) ret =>
      LevelPartialRecursiveOwnBits partition (fun v => marks v ∨ children v) ret contents)
      (∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation i) where
  forward := fun pair => markedTowerLevelAllocatedExtractWord listing colors allocation pair.1 pair.2
  backward := fun word => ⟨markedTowerLevelAllocatedPhysicalContents listing colors allocation word,
    markedTowerLevelAllocatedPhysicalOwn listing colors allocation word⟩
  left_inverse := by
    intro pair
    have equalOwn : ∀ {a b : LevelPartialRecursiveContents partition (fun v => marks v ∨ children v) ret}
        (same : a=b) (first : LevelPartialRecursiveOwnBits partition (fun v => marks v ∨ children v) ret a)
        (second : LevelPartialRecursiveOwnBits partition (fun v => marks v ∨ children v) ret b),
        first.val=second.val → HEq first second := by
      intro a b same
      cases same
      exact fun first second values => heq_of_eq (Subtype.ext values)
    have graphs : markedTowerLevelAllocatedPhysicalContents listing colors allocation
        (markedTowerLevelAllocatedExtractWord listing colors allocation pair.1 pair.2)=pair.1 := by
      funext root
      obtain ⟨i,rfl⟩ : ∃ i,roots i=root := ⟨(rootLabels).backward root,(rootLabels).right_inverse root⟩
      apply Subtype.ext
      exact marked_tower_level_allocated_physical_contents_ENTIRE_slot listing colors allocation _ i
    apply Sigma.ext graphs
    apply equalOwn graphs
    funext root
    obtain ⟨i,rfl⟩ : ∃ i,roots i=root := ⟨(rootLabels).backward root,(rootLabels).right_inverse root⟩
    exact marked_tower_level_allocated_physical_own_ENTIRE_slot listing colors allocation _ i
  right_inverse := by
    intro word
    funext i
    let entry := fun graph : LevelMarkedFlatGraph (LevelPartialFiber partition (roots i))
        (levelPartialFiberRoot partition (roots i))
        (fun v => (marks v.val ∧ v≠levelPartialFiberRoot partition (roots i)) ∨
          (children v.val ∧ v≠levelPartialFiberRoot partition (roots i)))
        (levelPartialContentReturn partition ret (roots i)) =>
      levelFiniteRefinedEntry (levelActualReducedReturnInputKey (levelPartialFiberListing listing partition (roots i))
        (levelPartialFiberRoot partition (roots i))
        (fun v => children v.val ∧ v≠levelPartialFiberRoot partition (roots i))
        (levelPartialContentReturn partition ret (roots i)) graph)
    have equalBits : ∀ {a b} (same : a=b)
        (first : {bit : Bool // (entry a).1-bitValue (entry a).2=0 → bit=true})
        (second : {bit : Bool // (entry b).1-bitValue (entry b).2=0 → bit=true}),
        first.val=second.val → HEq first second := by
      intro a b same
      cases same
      exact fun first second values => heq_of_eq (Subtype.ext values)
    apply Sigma.ext
      (Subtype.ext (marked_tower_level_allocated_physical_contents_ENTIRE_slot listing colors allocation word i))
    apply equalBits (Subtype.ext (marked_tower_level_allocated_physical_contents_ENTIRE_slot listing colors allocation word i))
    exact marked_tower_level_allocated_physical_own_ENTIRE_slot listing colors allocation word i

/-- Every physical assembly and every independent free escape are paired with
the whole child word; no escape coordinate is discarded or prescribed. -/
noncomputable def markedTowerLevelAllocatedWholeComponentLabels :
    LabelIso (LevelPartialRecursiveComponents listing partition (fun v => marks v ∨ children v) ret)
      (Sigma fun assembly : LevelPartialRecursiveAssembly partition (fun v => marks v ∨ children v) ret =>
        LevelFreeEscapeBits (levelPartialRootListing listing partition) (levelPartialFreeListing listing partition)
          assembly.val (levelPartialAssemblyReturn partition ret) ×
        (∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation i)) := by
  let child := markedTowerLevelAllocatedChildWordLabels listing colors allocation
  exact {
    forward := fun components => ⟨components.1,components.2.2.2,child.forward ⟨components.2.1,components.2.2.1⟩⟩
    backward := fun components => ⟨components.1,(child.backward components.2.2).1,
      (child.backward components.2.2).2,components.2.1⟩
    left_inverse := by
      rintro ⟨assembly,contents,own,escape⟩
      exact congrArg (fun pair => (⟨assembly,pair.1,pair.2,escape⟩ :
        LevelPartialRecursiveComponents listing partition (fun v => marks v ∨ children v) ret))
        (child.left_inverse ⟨contents,own⟩)
    right_inverse := by
      rintro ⟨assembly,escape,word⟩
      exact Sigma.ext rfl (heq_of_eq (congrArg (fun word => (escape,word)) (child.right_inverse word))) }

end RefinedIndependentComponents

section RefinedNumericComponents
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)
local notation "partition" => LevelIndexedPartialPartition.partition (Subtype.val (levelRecursiveAllocationIndexed colors (Subtype.val allocation)))
local notation "roots" => levelRecursiveAllocationRoot colors allocation.val
local notation "rootLabels" => levelIndexedPartialRootLabels (Subtype.val (levelRecursiveAllocationIndexed colors (Subtype.val allocation)))
local notation "rootListing" => levelPartialRootListing listing partition
local notation "freeListing" => levelPartialFreeListing listing partition
local notation "freeCount" => levelRecursiveAllocationFreeCount listing colors allocation.val
local notation "physicalReturn" => levelPartialAssemblyReturn partition ret
local notation "numericReturn" => levelRecursiveAllocationAssemblyReturn listing colors allocation.val
local notation "assemblyLabels" => levelRecursiveSignatureAssemblyLabels listing colors signatures allocation

theorem marked_tower_allocated_ENTIRE_physical_root_color (i : Fin c) :
    markedTowerPhysicalRootColor marks children (roots i).val=(signatures i).rootColor := by
  unfold markedTowerPhysicalRootColor
  rw [level_recursive_signature_root_mark listing colors signatures allocation i,
    level_recursive_signature_root_child listing colors signatures allocation i]
  cases (signatures i).rootColor <;> simp

/-- Independent physical assembly, children, portal bits and free escapes
produce the complete original component, before selection at any parent key. -/
noncomputable def markedTowerAllocatedAssemblyWordComponents
    (assembly : LevelPartialRecursiveAssembly partition (fun v => marks v ∨ children v) ret)
    (escape : LevelFreeEscapeBits rootListing freeListing assembly.val physicalReturn)
    (word : ∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation.val i) :
    LevelPartialRecursiveComponents listing partition (fun v => marks v ∨ children v) ret :=
  ⟨assembly,markedTowerLevelAllocatedPhysicalContents listing colors allocation.val word,
    markedTowerLevelAllocatedPhysicalOwn listing colors allocation.val word,escape⟩

theorem marked_tower_refined_parent_ENTIRE_slot_permutation
    (entry : Nat×Bool) (first second : List MarkedTowerRefinedMappedSlotKey) (free : List (Nat×Bool))
    (same : first.Perm second) :
    markedTowerRefinedParentRawKey entry first free=markedTowerRefinedParentRawKey entry second free := by
  unfold markedTowerRefinedParentRawKey
  have child := (marked_tower_source_child_sort_ENTIRE_permutation _ _).mpr (same.flatMap_right (fun slot => slot.1))
  have hard := permutation_sum_nat (same.map (fun slot => slot.2.1))
  have ordinary := (marked_tower_source_child_sort_ENTIRE_permutation _ _).mpr
    ((same.flatMap_right (fun slot => slot.2.2)).append_right free)
  rw [child,hard,ordinary]

/-- Actual original parent key of EVERY independent physical component. The
entire ordered native child word is derived from its physical root roster. -/
theorem marked_tower_allocated_components_ENTIRE_physical_parent_key
    (assembly : LevelPartialRecursiveAssembly partition (fun v => marks v ∨ children v) ret)
    (escape : LevelFreeEscapeBits rootListing freeListing assembly.val physicalReturn)
    (word : ∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation.val i) :
    let components := markedTowerAllocatedAssemblyWordComponents listing colors signatures allocation assembly escape word
    let data := levelPartialRecursiveComponentsData listing partition (fun v => marks v ∨ children v) ret components
    let plain := levelAssemblyPlainKey rootListing freeListing assembly.val physicalReturn
    markedTowerFlatRefinedLevelRawKey listing (levelPartialGraftRelation partition data) h marks children ret=
      markedTowerRefinedParentRawKey (plain.1,plain.2.2)
        (List.ofFn (fun i => markedTowerRefinedAllocatedMappedProjection listing colors signatures allocation i (word i)))
        (markedTowerAssemblyPhysicalRefinedWord rootListing freeListing assembly.val physicalReturn escape) := by
  dsimp only
  let components := markedTowerAllocatedAssemblyWordComponents listing colors signatures allocation assembly escape word
  let data := levelPartialRecursiveComponentsData listing partition (fun v => marks v ∨ children v) ret components
  have spec := level_partial_recursive_components_spec listing partition (fun v => marks v ∨ children v) ret
    (fun v selected => selected.elim (colors.markNonroot v) (colors.childNonroot v))
    (fun r returned => ⟨(colors.properReturn r returned).1.symm,
      fun selected => selected.elim (colors.properReturn r returned).2.1 (colors.properReturn r returned).2.2⟩)
    (levelRecursiveAllocationIndexed colors allocation.val).property.2 components
  let mapped := fun root : LevelPartialRoot partition => markedTowerRefinedLiteralMappedSlotKey
    (markedTowerPhysicalRootColor marks children root.val)
    (markedTowerFlatRefinedLevelRawKey (levelPartialFiberListing listing partition root) (data.content root)
      (data.root root) (fun a => marks a.val) (fun a => children a.val) (levelPartialContentReturn partition ret root))
    (data.ownEscape root)
  have slots (i : Fin c) : mapped (roots i)=
      markedTowerRefinedAllocatedMappedProjection listing colors signatures allocation i (word i) := by
    unfold markedTowerRefinedAllocatedMappedProjection markedTowerRefinedPhysicalMappedProjection
    rw [marked_tower_original_flat_ENTIRE_refined_physical_key,
      marked_tower_flat_ENTIRE_refined_key_entry_color_removal]
    dsimp only [mapped,data,components,markedTowerAllocatedAssemblyWordComponents,
      levelPartialRecursiveComponentsData,levelPartialRecursiveGraftData]
    rw [marked_tower_level_allocated_physical_contents_ENTIRE_slot,
      marked_tower_level_allocated_physical_own_ENTIRE_slot,
      marked_tower_allocated_ENTIRE_physical_root_color listing colors signatures allocation i]
  have ordered := (label_iso_listing_permutation (finListing c) rootListing (rootLabels)).map mapped
  have native : (finListing c).elements.map (fun i => mapped (roots i))=
      List.ofFn (fun i => markedTowerRefinedAllocatedMappedProjection listing colors signatures allocation i (word i)) := by
    simp only [slots,finListing,List.finRange,List.map_ofFn,Function.comp_def]
  rw [List.map_map] at ordered
  change ((finListing c).elements.map (fun i => mapped (roots i))).Perm _ at ordered
  rw [native] at ordered
  have key := marked_tower_flat_graft_ENTIRE_refined_level_key listing partition data marks children ret spec colors
  have asParent : markedTowerFlatRefinedLevelRawKey listing (levelPartialGraftRelation partition data) h marks children ret=
      markedTowerRefinedParentRawKey
        ((levelAssemblyPlainKey rootListing freeListing assembly.val physicalReturn).1,
          (levelAssemblyPlainKey rootListing freeListing assembly.val physicalReturn).2.2)
        ((rootListing).elements.map mapped)
        (markedTowerAssemblyPhysicalRefinedWord rootListing freeListing assembly.val physicalReturn escape) := by
    simpa only [mapped,data,components,markedTowerAllocatedAssemblyWordComponents,
      levelPartialRecursiveComponentsData,levelPartialRecursiveGraftData,markedTowerRefinedParentRawKey,
      List.flatMap_map,List.map_map,Function.comp_def] using key
  exact asParent.trans (marked_tower_refined_parent_ENTIRE_slot_permutation _ _ _ _ ordered.symm)

/-- The actual canonical numeric assembly transport carries every independent
physical escape choice, with both inverse maps. -/
noncomputable def markedTowerAllocatedAssemblyFreeEscapeLabels
    (assembly : LevelPartialRecursiveAssembly partition (fun v => marks v ∨ children v) ret) :
    LabelIso (LevelFreeEscapeBits rootListing freeListing assembly.val physicalReturn)
      (LevelFreeEscapeBits (finListing c) (finListing freeCount)
        ((assemblyLabels).forward assembly).val.val numericReturn) :=
  markedTowerAssemblyFreeEscapeLabels rootListing (finListing c) freeListing (finListing freeCount)
    (rootLabels).symm (levelRecursiveAllocationFreeLabels listing colors allocation.val) assembly.val physicalReturn

theorem marked_tower_allocated_assembly_escape_ENTIRE_refined_word
    (assembly : LevelPartialRecursiveAssembly partition (fun v => marks v ∨ children v) ret)
    (escape : LevelFreeEscapeBits rootListing freeListing assembly.val physicalReturn) :
    markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing freeCount)
      ((assemblyLabels).forward assembly).val.val numericReturn
      ((markedTowerAllocatedAssemblyFreeEscapeLabels listing colors signatures allocation assembly).forward escape)=
      markedTowerAssemblyPhysicalRefinedWord rootListing freeListing assembly.val physicalReturn escape :=
  marked_tower_assembly_escape_ENTIRE_refined_word_transport rootListing (finListing c) freeListing
    (finListing freeCount) (rootLabels).symm (levelRecursiveAllocationFreeLabels listing colors allocation.val)
    assembly.val physicalReturn escape

/-- Complete parent-key preservation at the actual numeric assembly labels. -/
theorem marked_tower_allocated_components_ENTIRE_numeric_parent_key
    (assembly : LevelPartialRecursiveAssembly partition (fun v => marks v ∨ children v) ret)
    (escape : LevelFreeEscapeBits rootListing freeListing assembly.val physicalReturn)
    (word : ∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation.val i) :
    let components := markedTowerAllocatedAssemblyWordComponents listing colors signatures allocation assembly escape word
    let data := levelPartialRecursiveComponentsData listing partition (fun v => marks v ∨ children v) ret components
    let numeric := ((assemblyLabels).forward assembly).val.val
    let plain := levelAssemblyPlainKey (finListing c) (finListing freeCount) numeric numericReturn
    markedTowerFlatRefinedLevelRawKey listing (levelPartialGraftRelation partition data) h marks children ret=
      markedTowerRefinedParentRawKey (plain.1,plain.2.2)
        (List.ofFn (fun i => markedTowerRefinedAllocatedMappedProjection listing colors signatures allocation i (word i)))
        (markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing freeCount) numeric numericReturn
          ((markedTowerAllocatedAssemblyFreeEscapeLabels listing colors signatures allocation assembly).forward escape)) := by
  dsimp only
  rw [level_recursive_signature_assembly_plain_key,
    marked_tower_allocated_assembly_escape_ENTIRE_refined_word]
  exact marked_tower_allocated_components_ENTIRE_physical_parent_key listing colors signatures allocation assembly escape word

abbrev MarkedTowerAllocatedNumericComponents :=
  Sigma fun assembly : LevelForcedExitAssembly (Fin c) (Fin freeCount)
      (fun i => (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)=true)
      numericReturn (fun i => (signatures i).absorbed=true) =>
    LevelFreeEscapeBits (finListing c) (finListing freeCount) assembly.val.val numericReturn ×
    (∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation.val i)

noncomputable def markedTowerAllocatedNumericComponentsListing :
    FiniteListing (MarkedTowerAllocatedNumericComponents listing colors signatures allocation) :=
  sigmaListing (levelForcedExitAssemblyListing (finListing c) (finListing freeCount)
    (fun i => (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)=true)
    numericReturn (fun i => (signatures i).absorbed=true))
    (fun assembly => productListing (levelFreeEscapeBitsListing (finListing c) (finListing freeCount)
      assembly.val.val numericReturn)
      (generalPiListing (finListing c) (fun i => markedTowerLevelAllocatedMappedChoiceListing listing colors allocation.val i)))

/-- BOTH original component/numeric assembly-escape-child maps. The assembly
and free-escape transports are independent of the graph's key selection. -/
noncomputable def markedTowerAllocatedNumericComponentLabels :
    LabelIso (LevelPartialRecursiveComponents listing partition (fun v => marks v ∨ children v) ret)
      (MarkedTowerAllocatedNumericComponents listing colors signatures allocation) := by
  let escapeWord := fun assembly : LevelPartialRecursiveAssembly partition (fun v => marks v ∨ children v) ret =>
    LevelFreeEscapeBits rootListing freeListing assembly.val physicalReturn ×
      (∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation.val i)
  let numericWord := fun assembly : LevelForcedExitAssembly (Fin c) (Fin freeCount)
      (fun i => (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)=true)
      numericReturn (fun i => (signatures i).absorbed=true) =>
    LevelFreeEscapeBits (finListing c) (finListing freeCount) assembly.val.val numericReturn ×
      (∀ i,MarkedTowerLevelAllocatedMappedChoice listing colors allocation.val i)
  let fibers : ∀ assembly,LabelIso (escapeWord assembly) (numericWord ((assemblyLabels).forward assembly)) :=
    fun assembly => {
      forward := fun pair => ((markedTowerAllocatedAssemblyFreeEscapeLabels listing colors signatures allocation assembly).forward pair.1,pair.2)
      backward := fun pair => ((markedTowerAllocatedAssemblyFreeEscapeLabels listing colors signatures allocation assembly).backward pair.1,pair.2)
      left_inverse := fun pair => Prod.ext
        ((markedTowerAllocatedAssemblyFreeEscapeLabels listing colors signatures allocation assembly).left_inverse pair.1) rfl
      right_inverse := fun pair => Prod.ext
        ((markedTowerAllocatedAssemblyFreeEscapeLabels listing colors signatures allocation assembly).right_inverse pair.1) rfl }
  exact (markedTowerLevelAllocatedWholeComponentLabels listing colors allocation.val).trans
    ((sigmaFiberwiseLabels escapeWord (fun assembly => numericWord ((assemblyLabels).forward assembly)) fibers).trans
      (dependentSigmaReindexLabels (assemblyLabels) numericWord))

noncomputable def markedTowerAllocatedNumericComponentKey
    (components : MarkedTowerAllocatedNumericComponents listing colors signatures allocation) : MarkedTowerRefinedLevelRawKey :=
  let plain := levelAssemblyPlainKey (finListing c) (finListing freeCount) components.1.val.val numericReturn
  markedTowerRefinedParentRawKey (plain.1,plain.2.2)
    (List.ofFn (fun i => markedTowerRefinedAllocatedMappedProjection listing colors signatures allocation i (components.2.2 i)))
    (markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing freeCount) components.1.val.val numericReturn components.2.1)

/-- Every original component, including all its legal bits and repeated key
coordinates, has the exact native numeric key under the BOTH-inverse map. -/
theorem marked_tower_allocated_numeric_components_ENTIRE_original_key
    (components : LevelPartialRecursiveComponents listing partition (fun v => marks v ∨ children v) ret) :
    markedTowerFlatRefinedLevelRawKey listing
      (levelPartialGraftRelation partition (levelPartialRecursiveComponentsData listing partition
        (fun v => marks v ∨ children v) ret components)) h marks children ret=
      markedTowerAllocatedNumericComponentKey listing colors signatures allocation
        ((markedTowerAllocatedNumericComponentLabels listing colors signatures allocation).forward components) := by
  let physical := (markedTowerLevelAllocatedWholeComponentLabels listing colors allocation.val).forward components
  have key := marked_tower_allocated_components_ENTIRE_numeric_parent_key listing colors signatures allocation
    physical.1 physical.2.1 physical.2.2
  have recovered := (markedTowerLevelAllocatedWholeComponentLabels listing colors allocation.val).left_inverse components
  change markedTowerAllocatedAssemblyWordComponents listing colors signatures allocation physical.1 physical.2.1 physical.2.2=
    components at recovered
  dsimp only at key
  rw [recovered] at key
  exact key

/-- The native numeric population and the original graph allocation fiber
have BOTH inverse maps after restricting at any entire five-component key. -/
noncomputable def markedTowerRefinedAllocationNumericLabels (wanted : MarkedTowerRefinedLevelRawKey) :
    LabelIso (LevelMarkedAllocationDecorationFiber listing h marks children ret c
      (markedTowerRefinedOriginalSelection (h:=h) listing marks children ret wanted) colors allocation.val)
      {components : MarkedTowerAllocatedNumericComponents listing colors signatures allocation //
        markedTowerAllocatedNumericComponentKey listing colors signatures allocation components=wanted} :=
  (markedTowerRefinedAllocationComponentLabels listing colors signatures allocation wanted).trans
    (markedSubtypeLabels (markedTowerAllocatedNumericComponentLabels listing colors signatures allocation) _ _
      (fun components => by rw [←marked_tower_allocated_numeric_components_ENTIRE_original_key]))

theorem marked_tower_refined_allocation_ENTIRE_numeric_component_count (wanted : MarkedTowerRefinedLevelRawKey) :
    finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c
      (markedTowerRefinedOriginalSelection (h:=h) listing marks children ret wanted) colors allocation.val⟩=
      finiteCardinality ⟨subtypeListing (markedTowerAllocatedNumericComponentsListing listing colors signatures allocation)
        (fun components => markedTowerAllocatedNumericComponentKey listing colors signatures allocation components=wanted)⟩ := by
  let iso := markedTowerRefinedAllocationNumericLabels listing colors signatures allocation wanted
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

/-- The ENTIRE original full-key fiber is exactly the numeric forced-assembly,
free-escape and independent returned-child sum. -/
theorem marked_tower_refined_allocation_ENTIRE_numeric_component_sum (wanted : MarkedTowerRefinedLevelRawKey) :
    (finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c
      (markedTowerRefinedOriginalSelection (h:=h) listing marks children ret wanted) colors allocation.val⟩ : Int)=
      ((levelForcedExitAssemblyListing (finListing c) (finListing freeCount)
        (fun i => (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)=true)
        numericReturn (fun i => (signatures i).absorbed=true)).elements.map (fun assembly =>
          ((levelFreeEscapeBitsListing (finListing c) (finListing freeCount) assembly.val.val numericReturn).elements.map
            (fun escape => ((generalPiListing (finListing c) (fun i =>
              markedTowerLevelAllocatedMappedChoiceListing listing colors allocation.val i)).elements.map (fun word =>
                if markedTowerRefinedParentRawKey
                  ((levelAssemblyPlainKey (finListing c) (finListing freeCount) assembly.val.val numericReturn).1,
                    (levelAssemblyPlainKey (finListing c) (finListing freeCount) assembly.val.val numericReturn).2.2)
                  (List.ofFn (fun i => markedTowerRefinedAllocatedMappedProjection listing colors signatures allocation i (word i)))
                  (markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing freeCount) assembly.val.val numericReturn escape)=wanted
                then (1 : Int) else 0)).sum)).sum)).sum := by
  rw [marked_tower_refined_allocation_ENTIRE_numeric_component_count listing colors signatures allocation wanted]
  let population := markedTowerAllocatedNumericComponentsListing listing colors signatures allocation
  let selected := fun components => markedTowerAllocatedNumericComponentKey listing colors signatures allocation components=wanted
  have counted := (finite_listing_ones_integer (subtypeListing population selected)).symm.trans
    (weighted_subtype_sum_integer population selected (fun _ => (1 : Int)))
  change (finiteCardinality ⟨subtypeListing population selected⟩ : Int)=_ at counted ⊢
  rw [counted]
  dsimp only [population]
  rw [markedTowerAllocatedNumericComponentsListing,weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro assembly _
  rw [weighted_product_sum_integer]
  simp only [selected,markedTowerAllocatedNumericComponentKey]
  apply congrArg List.sum
  apply List.map_congr_left
  intro escape _
  apply congrArg List.sum
  apply List.map_congr_left
  intro word _
  by_cases chosen : selected ⟨assembly,escape,word⟩ <;>
    simp only [selected,markedTowerAllocatedNumericComponentKey] at chosen <;>
    simp only [chosen,ite_true,ite_false]

/-- At EACH actual allocation, canonical recursive child correctness joins
the real cold cached assembly/slot execution to the entire original full-key
graph fiber. All portal/free escapes and both literal masks are retained. -/
theorem marked_tower_refined_allocated_cold_assembly_ENTIRE_original_coefficient
    (sub : Fin c → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (recursive : ∀ i key,weightedTableLookup (sub i) key=
      weightedTableLookup (markedTowerRefinedNumericOriginalStock ((signatures i).size-1)
        (levelSlotRecursiveMarkBudget (signatures i)) (levelSlotRecursiveChildBudget (signatures i))
        (signatures i).absorbed) key)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (markedTowerRefinedAssemblySlotRun
      (markedTowerLevelLiteralPackedMask (List.ofFn (fun i => (signatures i).absorbed))) (numericReturn).isSome
      (markedTowerRefinedAssemblyRawCached (fun _ => none)
        (c,freeCount,(markedTowerLevelLiteralMaskPair (List.ofFn signatures)).1,(numericReturn).isSome)
        markedTowerRefinedAssemblyColdCache).1
      (markedTowerRefinedSlotProduct (fun i => markedTowerRefinedMappedSlotRun (signatures i).rootColor (sub i)))) wanted=
      (finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c
        (markedTowerRefinedOriginalSelection (h:=h) listing marks children ret wanted) colors allocation.val⟩ : Int) := by
  have native := marked_tower_refined_allocated_cold_assembly_ENTIRE_recursive_coefficient
    listing colors signatures allocation sub recursive wanted
  dsimp only at native
  have masks : (fun i : Fin c => (markedTowerLevelLiteralMaskPair (List.ofFn signatures)).1.testBit i.val=true)=
      (fun i => (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)=true) := by
    funext i
    simp only [markedTowerLevelLiteralMaskPair,List.map_ofFn,Function.comp_def,
      marked_tower_level_packed_mask_ENTIRE_finite_bits]
  rw [masks] at native
  have counted := marked_tower_refined_allocation_ENTIRE_numeric_component_sum listing colors signatures allocation wanted
  let population := levelAssemblyListing (finListing c) (finListing freeCount)
    (fun i => (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)=true) numericReturn
  let forced := fun assembly : LevelAssembly (Fin c) (Fin freeCount)
      (fun i => (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)=true) numericReturn =>
    ∀ i,(signatures i).absorbed=true → assembly.val.focus i=none
  let weight := fun assembly : LevelAssembly (Fin c) (Fin freeCount)
      (fun i => (levelSlotRootMarkFlag (signatures i).rootColor || levelSlotRootChildFlag (signatures i).rootColor)=true) numericReturn =>
    ((levelFreeEscapeBitsListing (finListing c) (finListing freeCount) assembly.val numericReturn).elements.map
      (fun escape => ((generalPiListing (finListing c) (fun i =>
        markedTowerLevelAllocatedMappedChoiceListing listing colors allocation.val i)).elements.map (fun word =>
          if markedTowerRefinedParentRawKey
            ((levelAssemblyPlainKey (finListing c) (finListing freeCount) assembly.val numericReturn).1,
              (levelAssemblyPlainKey (finListing c) (finListing freeCount) assembly.val numericReturn).2.2)
            (List.ofFn (fun i => markedTowerRefinedAllocatedMappedProjection listing colors signatures allocation i (word i)))
            (markedTowerAssemblyPhysicalRefinedWord (finListing c) (finListing freeCount) assembly.val numericReturn escape)=wanted
          then (1 : Int) else 0)).sum)).sum
  change (finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c
      (markedTowerRefinedOriginalSelection (h:=h) listing marks children ret wanted) colors allocation.val⟩ : Int)=
    ((subtypeListing population forced).elements.map (fun assembly => weight assembly.val)).sum at counted
  rw [weighted_subtype_sum_integer population forced weight] at counted
  refine native.trans ?_
  rw [counted]
  apply congrArg List.sum
  apply List.map_congr_left
  intro assembly _
  dsimp only [forced,weight]
  by_cases obeys : ∀ i,(signatures i).absorbed=true → assembly.val.focus i=none
  · rw [ite_eq_left obeys]
    apply congrArg List.sum
    apply List.map_congr_left
    intro escape _
    exact ite_eq_left obeys
  · simp only [obeys,ite_false]
    generalize (levelFreeEscapeBitsListing (finListing c) (finListing freeCount) assembly.val numericReturn).elements=xs
    induction xs with
    | nil => rfl
    | cons escape xs ih => simp only [List.map_cons,List.sum_cons,Int.zero_add,ih]

end RefinedNumericComponents

/-- Literal signature dimensions and both production masks for one cold
assembly/slot execution. The recursive child dictionaries are actual inputs. -/
noncomputable def markedTowerRefinedSignatureColdRun (size : Nat) (present : Bool)
    {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (sub : Fin c → FiniteWeightedTable MarkedTowerRefinedLevelRawKey) :
    FiniteWeightedTable MarkedTowerRefinedLevelRawKey :=
  markedTowerRefinedAssemblySlotRun
    (markedTowerLevelLiteralPackedMask (List.ofFn (fun i => (signatures i).absorbed)))
    (levelSlotRecursiveResidualReturn present signatures)
    (markedTowerRefinedAssemblyRawCached (fun _ => none)
      (c,levelSlotRecursiveFreeCount size signatures,(markedTowerLevelLiteralMaskPair (List.ofFn signatures)).1,
        levelSlotRecursiveResidualReturn present signatures) markedTowerRefinedAssemblyColdCache).1
    (markedTowerRefinedSlotProduct (fun i => markedTowerRefinedMappedSlotRun (signatures i).rootColor (sub i)))

section RefinedSignatureNativeCount
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (sub : Fin c → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)

/-- Original allocation accounting DERIVES the production free/return dimensions;
no numeric population or grammar premise is supplied. -/
theorem marked_tower_refined_signature_cold_ENTIRE_allocated_original_coefficient
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures)
    (recursive : ∀ i key,weightedTableLookup (sub i) key=
      weightedTableLookup (markedTowerRefinedNumericOriginalStock ((signatures i).size-1)
        (levelSlotRecursiveMarkBudget (signatures i)) (levelSlotRecursiveChildBudget (signatures i))
        (signatures i).absorbed) key)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (markedTowerRefinedSignatureColdRun (listing.elements.length-1) ret.isSome signatures sub) wanted=
      (finiteCardinality ⟨levelMarkedAllocationDecorationFiberListing listing h marks children ret c
        (markedTowerRefinedOriginalSelection (h:=h) listing marks children ret wanted) colors allocation.val⟩ : Int) := by
  unfold markedTowerRefinedSignatureColdRun
  rw [←level_recursive_signature_free_count listing colors signatures allocation,
    ←level_recursive_signature_residual_return_flag listing colors signatures allocation]
  exact marked_tower_refined_allocated_cold_assembly_ENTIRE_original_coefficient
    listing colors signatures allocation sub recursive wanted

/-- ALL actual label allocations, including the empty stratum, join the native
signature coefficient to the exact two-color/entry physical label factor. -/
theorem marked_tower_refined_signature_cold_ENTIRE_original_label_factor
    (recursive : ∀ _allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures,
      ∀ i key,weightedTableLookup (sub i) key=
        weightedTableLookup (markedTowerRefinedNumericOriginalStock ((signatures i).size-1)
          (levelSlotRecursiveMarkBudget (signatures i)) (levelSlotRecursiveChildBudget (signatures i))
          (signatures i).absorbed) key)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (List.ofFn signatures)*
        (weightedTableLookup (markedTowerRefinedSignatureColdRun (listing.elements.length-1) ret.isSome signatures sub) wanted).toNat=
    levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (List.ofFn signatures)*
        markedTowerRefinedSignaturePhysicalWeight listing colors wanted signatures := by
  have count := (cardinality_from_listing
    ⟨levelSignatureAllocationStratumListing listing colors c signatures⟩
    (levelSignatureAllocationStratumListing listing colors c signatures)).symm.trans
      (level_signature_allocation_stratum_count listing colors c signatures)
  cases listed : (levelSignatureAllocationStratumListing listing colors c signatures).elements with
  | nil =>
    simp only [listed,List.length_nil] at count
    rw [←count,Nat.zero_mul,Nat.zero_mul]
  | cons allocation rest =>
    have coefficient := congrArg Int.toNat
      (marked_tower_refined_signature_cold_ENTIRE_allocated_original_coefficient
        listing colors signatures sub allocation (recursive allocation) wanted)
    rw [Int.toNat_natCast] at coefficient
    rw [coefficient,markedTowerRefinedSignaturePhysicalWeight,listed]

end RefinedSignatureNativeCount

section RefinedSortedNativeCount
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)

/-- The actual sorted descriptor/Counter/J! numerator now uses native cold
assembly and recursive slot dictionaries, rather than an original fiber weight. -/
noncomputable def markedTowerRefinedSortedNativeNumerator (c : Nat) (wanted : MarkedTowerRefinedLevelRawKey) : Nat :=
  ((markedTowerLevelSortedWordsListing (listing.elements.length-1) c).elements.map (fun sorted =>
    let signatures := fun i => (sorted.val.val i).val
    (Factorial c / markedTowerLevelDescriptorCounterFactor sorted.val)*
      (levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (List.ofFn signatures)*
        (weightedTableLookup (markedTowerRefinedSignatureColdRun (listing.elements.length-1)
          ret.isSome signatures (fun i => child ((signatures i).size-1)
            (levelSlotRecursiveMarkBudget (signatures i)) (levelSlotRecursiveChildBudget (signatures i)) (signatures i).absorbed)) wanted).toNat))).sum

/-- Strict physical child-size descent discharges every recursive premise at
EVERY realized descriptor. Empty label strata vanish without child assumptions. -/
theorem marked_tower_refined_sorted_native_ENTIRE_original_numerator
    (recursive : ∀ bound, bound<listing.elements.length-1 → ∀ mu chi present key,
      weightedTableLookup (child bound mu chi present) key=
        weightedTableLookup (markedTowerRefinedNumericOriginalStock bound mu chi present) key)
    (c : Nat) (wanted : MarkedTowerRefinedLevelRawKey) :
    markedTowerRefinedSortedNativeNumerator (h:=h) (marks:=marks) (children:=children) (ret:=ret) listing child c wanted=
      markedTowerRefinedSortedPhysicalNumerator (c:=c) listing colors wanted := by
  rw [marked_tower_refined_sorted_ENTIRE_label_and_descriptor_factors]
  unfold markedTowerRefinedSortedNativeNumerator
  apply congrArg List.sum
  apply List.map_congr_left
  intro sorted _
  dsimp only
  apply congrArg (fun n : Nat => (Factorial c / markedTowerLevelDescriptorCounterFactor sorted.val)*n)
  apply marked_tower_refined_signature_cold_ENTIRE_original_label_factor
  intro allocation i key
  exact recursive _ (level_recursive_signature_size_strict_decrease listing colors
    (fun i => (sorted.val.val i).val) allocation i) _ _ _ key

include colors in
/-- The entire native sorted assembly/slot numerator has exact J! division
and zero remainder at every ORIGINAL full-key cone stratum. -/
theorem marked_tower_refined_sorted_native_ENTIRE_original_graph_divmod
    (recursive : ∀ bound, bound<listing.elements.length-1 → ∀ mu chi present key,
      weightedTableLookup (child bound mu chi present) key=
        weightedTableLookup (markedTowerRefinedNumericOriginalStock bound mu chi present) key)
    (c : Nat) (wanted : MarkedTowerRefinedLevelRawKey) :
    markedTowerRefinedSortedNativeNumerator (h:=h) (marks:=marks) (children:=children) (ret:=ret) listing child c wanted / Factorial c=
      finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h (fun a => marks a ∨ children a) ret c
        (markedTowerRefinedOriginalSelection (h:=h) listing marks children ret wanted)⟩ ∧
    markedTowerRefinedSortedNativeNumerator (h:=h) (marks:=marks) (children:=children) (ret:=ret) listing child c wanted % Factorial c=0 := by
  rw [marked_tower_refined_sorted_native_ENTIRE_original_numerator listing colors child recursive]
  exact marked_tower_refined_sorted_ENTIRE_original_graph_divmod listing colors wanted

include colors in
/-- Sum ALL actual cone strata: the one-step native sorted production census
has EVERY original graph coefficient, retaining all five refined coordinates. -/
theorem marked_tower_refined_native_step_ENTIRE_original_coefficient
    (recursive : ∀ bound, bound<listing.elements.length-1 → ∀ mu chi present key,
      weightedTableLookup (child bound mu chi present) key=
        weightedTableLookup (markedTowerRefinedNumericOriginalStock bound mu chi present) key)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    (((finListing (listing.elements.length-1+1)).elements.map (fun c =>
      markedTowerRefinedSortedNativeNumerator (h:=h) (marks:=marks) (children:=children) (ret:=ret) listing child c.val wanted / Factorial c.val)).sum : Int)=
      weightedTableLookup (markedTowerRefinedOriginalKeyStock (h:=h) listing marks children ret) wanted := by
  simp only [marked_tower_refined_sorted_native_ENTIRE_original_numerator listing colors child recursive]
  exact marked_tower_refined_physical_ENTIRE_complete_original_coefficient listing colors wanted

end RefinedSortedNativeCount
end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u

/-- Validity of each actual root-removed child query follows from its physical
color populations and return; it is not an extra recursive grammar premise. -/
theorem marked_tower_refined_allocated_child_ENTIRE_numeric_guard
    {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures) (i : Fin c) :
    levelSlotRecursiveMarkBudget (signatures i)+levelSlotRecursiveChildBudget (signatures i)+
      bitValue (signatures i).absorbed ≤ (signatures i).size-1 := by
  have guard := level_marked_input_numeric_guard
    (levelPartialFiberListing listing (levelRecursiveAllocationIndexed colors allocation.val).val.partition
      (levelRecursiveAllocationRoot colors allocation.val i))
    (level_recursive_allocation_input_colors colors allocation.val i)
  rw [level_recursive_signature_actual_mark_budget listing colors signatures allocation i,
    level_recursive_signature_actual_child_budget listing colors signatures allocation i,
    level_recursive_signature_return_flag listing colors signatures allocation i,
    level_recursive_signature_fiber_size listing colors signatures allocation i] at guard
  exact guard

section SignedSignature
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (signatures : Fin c → LevelSlotSignature)
    (sub : Fin c → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)

/-- The signed tmp accumulator is the original allocation count before division.
Empty physical strata vanish even if an irrelevant child dictionary is signed. -/
theorem marked_tower_refined_signature_cold_ENTIRE_signed_label_factor
    (recursive : ∀ _allocation : LevelSignatureAllocationStratum listing h marks children ret c signatures,
      ∀ i key,weightedTableLookup (sub i) key=
        weightedTableLookup (markedTowerRefinedNumericOriginalStock ((signatures i).size-1)
          (levelSlotRecursiveMarkBudget (signatures i)) (levelSlotRecursiveChildBudget (signatures i))
          (signatures i).absorbed) key)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    (levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (List.ofFn signatures) : Int)*
        weightedTableLookup (markedTowerRefinedSignatureColdRun (listing.elements.length-1) ret.isSome signatures sub) wanted=
    (levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (List.ofFn signatures)*
        markedTowerRefinedSignaturePhysicalWeight listing colors wanted signatures : Nat) := by
  have count := (cardinality_from_listing
    ⟨levelSignatureAllocationStratumListing listing colors c signatures⟩
    (levelSignatureAllocationStratumListing listing colors c signatures)).symm.trans
      (level_signature_allocation_stratum_count listing colors c signatures)
  cases listed : (levelSignatureAllocationStratumListing listing colors c signatures).elements with
  | nil =>
    simp only [listed,List.length_nil] at count
    rw [←count,Nat.zero_mul,Int.natCast_zero,Int.zero_mul]
  | cons allocation rest =>
    rw [marked_tower_refined_signature_cold_ENTIRE_allocated_original_coefficient
      listing colors signatures sub allocation (recursive allocation) wanted,
      markedTowerRefinedSignaturePhysicalWeight,listed,Int.natCast_mul]

end SignedSignature

section LiteralWeightedEnumeration
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)

include colors in
/-- Literal remaining-state DFS, sequential wacc and Counter multiplicities
enumerate the whole sorted descriptor stock for ANY signed leaf observation. -/
theorem marked_tower_refined_literal_DFS_ENTIRE_signed_weighted_enumeration
    (c : Nat) (leaf : List LevelSlotSignature → Int) :
    ((markedTowerLevelLiteralDescriptorDFS c (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none).map (fun rows =>
        ((Factorial c / markedTowerLevelLiteralCounterFactor rows)*
          markedTowerLevelLiteralWordLabelProduct (selectionSize listing.elements marks)
            (selectionSize listing.elements children)
            (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome rows : Nat)*leaf rows)).sum=
    ((markedTowerLevelSortedWordsListing (listing.elements.length-1) c).elements.map (fun word =>
      ((Factorial c / markedTowerLevelDescriptorCounterFactor word.val)*
        levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
          (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome
          (levelSlotSignatureWordList word.val) : Nat)*leaf (levelSlotSignatureWordList word.val))).sum := by
  let xs := markedTowerLevelDescriptorDFS (listing.elements.length-1) c (listing.elements.length-1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none
  let contribution := fun rows : List LevelSlotSignature =>
    (((Factorial c / markedTowerLevelLiteralCounterFactor rows)*
      markedTowerLevelLiteralWordLabelProduct (selectionSize listing.elements marks)
        (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome rows : Nat) : Int)*leaf rows
  let weight := fun word : MarkedTowerLevelSortedWord (listing.elements.length-1) c =>
    (((Factorial c / markedTowerLevelDescriptorCounterFactor word.val)*
      levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome
        (levelSlotSignatureWordList word.val) : Nat) : Int)*leaf (levelSlotSignatureWordList word.val)
  have permutation := marked_tower_level_literal_DFS_ENTIRE_permutation c (listing.elements.length-1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children)
    (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome
    (none : Option (LevelBoundedSlotSignature (listing.elements.length-1))) (Nat.le_refl _)
    (marked_tower_level_DFS_ENTIRE_initial_populations listing colors)
  have sums := permutation_sum_integer (permutation.map contribution)
  rw [List.map_map] at sums
  change _=(xs.map (fun rows => contribution (rows.map Subtype.val))).sum at sums
  refine sums.trans ?_
  have attached := congrArg List.sum
    (List.attach_map_val (l:=xs) (f:=fun row => contribution (row.map Subtype.val)))
  rw [←attached]
  have visited : (xs.attach.map (fun rows => contribution (rows.val.map Subtype.val))).sum=
      ((markedTowerLevelOriginalDFSSortedListing listing colors c).elements.map (fun word => weight word.val)).sum := by
    change _=((xs.attach.map (markedTowerLevelDFSVisitedWord c (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome
      (marked_tower_level_DFS_ENTIRE_initial_populations listing colors))).map (fun word => weight word.val)).sum
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro rows _
    let word := markedTowerLevelDFSVisitedWord c (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome
      (marked_tower_level_DFS_ENTIRE_initial_populations listing colors) rows
    have actual : levelSlotSignatureWordList word.val.val=rows.val.map Subtype.val := by
      rw [marked_tower_level_word_ENTIRE_raw_list,marked_tower_level_DFS_visited_word_ENTIRE_list]
    have guard : levelSlotSignatureBudgetGuard (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome (levelSlotSignatureWordList word.val.val)=true := by
      rw [actual]
      exact ((marked_tower_level_descriptor_DFS_ENTIRE_membership c (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome none rows.val
        (marked_tower_level_DFS_ENTIRE_initial_populations listing colors)).mp rows.property).2.2.2.1
    change contribution (rows.val.map Subtype.val)=weight word.val
    dsimp only [contribution,weight]
    rw [←actual,marked_tower_level_literal_Counter_factor_ENTIRE_word,
      marked_tower_level_literal_label_product_ENTIRE_complete_factor _ _ _ _ word.val.val guard]
  rw [visited]
  let accepted := fun word : MarkedTowerLevelSortedWord (listing.elements.length-1) c =>
    levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome
      (levelSlotSignatureWordList word.val)≠0
  have restricted := weighted_sum_relabel_integer (markedTowerLevelOriginalDFSSortedListing listing colors c)
    (subtypeListing (markedTowerLevelSortedWordsListing (listing.elements.length-1) c) accepted)
    {forward:=id,backward:=id,left_inverse:=fun _=>rfl,right_inverse:=fun _=>rfl}
    (fun word => weight word.val) (fun word => weight word.val) (fun _=>rfl)
  rw [restricted,weighted_subtype_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro word _
  by_cases nonzero : accepted word
  · exact ite_eq_left nonzero
  · have zero : levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
        (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome
        (levelSlotSignatureWordList word.val)=0 := Classical.not_not.mp nonzero
    simp only [nonzero,ite_false,weight,zero,Nat.mul_zero,Int.natCast_zero,Int.zero_mul]

end LiteralWeightedEnumeration

/-- A literal cold parent tmp loop: descriptor DFS, sequential label product,
Counter multiplicity, actual assembly/filter/slot execution, and key coalescing.
No graph enumerator appears in this execution. -/
noncomputable def markedTowerRefinedLiteralColdTmp
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (size mu chi : Nat) (present : Bool) (c : Nat) : FiniteWeightedTable MarkedTowerRefinedLevelRawKey :=
  weightedTableCompact ((markedTowerLevelLiteralDescriptorDFS c size mu chi
    (size-mu-chi-bitValue present) present none).flatMap (fun rows =>
      let signatures := markedTowerLevelLiteralWordArray c rows
      weightedTableScale (((Factorial c / markedTowerLevelLiteralCounterFactor rows)*
        markedTowerLevelLiteralWordLabelProduct mu chi (size-mu-chi-bitValue present) present rows : Nat) : Int)
        (markedTowerRefinedSignatureColdRun size present signatures (fun i =>
          child ((signatures i).size-1) (levelSlotRecursiveMarkBudget (signatures i))
            (levelSlotRecursiveChildBudget (signatures i)) (signatures i).absorbed))))

/-- The actual cold quotient and all-cone accumulation; invalid numeric inputs
return an empty dictionary exactly at the production budget guard. -/
noncomputable def markedTowerRefinedLiteralColdMiss
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (size mu chi : Nat) (present : Bool) : FiniteWeightedTable MarkedTowerRefinedLevelRawKey :=
  if mu+chi+bitValue present≤size then
    weightedTableCompact ((finListing (size+1)).elements.flatMap (fun c =>
      markedTowerRawQuotientTable (Factorial c.val) (markedTowerRefinedLiteralColdTmp child size mu chi present c.val)))
  else []

theorem marked_tower_refined_native_ENTIRE_signed_scalar_multiplication (a b d : Nat) (z : Int)
    (counted : (b : Int)*z=(b*d : Nat)) :
    ((a*b : Nat) : Int)*z=(a*(b*d) : Nat) := by
  rw [Int.natCast_mul,Int.mul_assoc,counted,←Int.natCast_mul]

section LiteralColdPhysicalCount
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V}
    (listing : FiniteListing V) (colors : LevelSlotColorSpec h marks children ret)
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (recursive : ∀ bound, bound<listing.elements.length-1 → ∀ mu chi present,
      mu+chi+bitValue present≤bound → ∀ key,
      weightedTableLookup (child bound mu chi present) key=
        weightedTableLookup (markedTowerRefinedNumericOriginalStock bound mu chi present) key)

include colors recursive in
/-- EVERY signed tmp coefficient is the whole original physical numerator.
All recursive premises derive from genuinely smaller, valid allocated children. -/
theorem marked_tower_refined_literal_cold_tmp_ENTIRE_original_numerator
    (c : Nat) (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (markedTowerRefinedLiteralColdTmp child (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome c) wanted=
      (markedTowerRefinedSortedPhysicalNumerator (c:=c) listing colors wanted : Int) := by
  unfold markedTowerRefinedLiteralColdTmp
  rw [weighted_table_compact_lookup,marked_tower_source_table_ENTIRE_flatMap_lookup]
  simp only [weighted_table_scale_lookup]
  rw [←level_marked_input_filler_budget listing colors]
  rw [marked_tower_refined_literal_DFS_ENTIRE_signed_weighted_enumeration listing colors]
  rw [marked_tower_refined_sorted_ENTIRE_label_and_descriptor_factors,←sum_map_nat_cast]
  apply congrArg List.sum
  apply List.map_congr_left
  intro sorted _
  rw [marked_tower_level_literal_word_array_ENTIRE_word]
  let signatures := fun i => (sorted.val.val i).val
  let sub := fun i => child ((signatures i).size-1) (levelSlotRecursiveMarkBudget (signatures i))
    (levelSlotRecursiveChildBudget (signatures i)) (signatures i).absorbed
  have signed := marked_tower_refined_signature_cold_ENTIRE_signed_label_factor listing colors signatures sub
    (fun allocation i key => recursive _
      (level_recursive_signature_size_strict_decrease listing colors signatures allocation i) _ _ _
      (marked_tower_refined_allocated_child_ENTIRE_numeric_guard listing colors signatures allocation i) key) wanted
  exact marked_tower_refined_native_ENTIRE_signed_scalar_multiplication
    (Factorial c / markedTowerLevelDescriptorCounterFactor sorted.val)
    (levelCompleteSlotLabelFactor (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (selectionSize listing.elements (LevelOrdinaryFiller h marks children ret)) ret.isSome (List.ofFn signatures))
    (markedTowerRefinedSignaturePhysicalWeight listing colors wanted signatures)
    (weightedTableLookup (markedTowerRefinedSignatureColdRun (listing.elements.length-1) ret.isSome signatures sub) wanted)
    signed

include colors recursive in
/-- Each literal tmp dictionary has exact J! quotient, zero remainder, and the
whole original graph coefficient at EVERY full refined key. -/
theorem marked_tower_refined_literal_cold_stratum_ENTIRE_original_graph
    (c : Nat) (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (markedTowerRawQuotientTable (Factorial c)
      (markedTowerRefinedLiteralColdTmp child (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome c)) wanted=
      (markedTowerRefinedSortedPhysicalNumerator (c:=c) listing colors wanted / Factorial c : Nat) ∧
    (weightedTableLookup (markedTowerRefinedLiteralColdTmp child (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome c) wanted).toNat % Factorial c=0 := by
  have numerator := marked_tower_refined_literal_cold_tmp_ENTIRE_original_numerator listing colors child recursive c wanted
  have unique := marked_tower_source_table_compact_ENTIRE_unique
    ((markedTowerLevelLiteralDescriptorDFS c (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children)
      (listing.elements.length-1-selectionSize listing.elements marks-selectionSize listing.elements children-bitValue ret.isSome)
      ret.isSome none).flatMap (fun rows =>
        let signatures := markedTowerLevelLiteralWordArray c rows
        weightedTableScale (((Factorial c / markedTowerLevelLiteralCounterFactor rows)*
          markedTowerLevelLiteralWordLabelProduct (selectionSize listing.elements marks)
            (selectionSize listing.elements children)
            (listing.elements.length-1-selectionSize listing.elements marks-selectionSize listing.elements children-bitValue ret.isSome)
            ret.isSome rows : Nat) : Int)
          (markedTowerRefinedSignatureColdRun (listing.elements.length-1) ret.isSome signatures (fun i =>
            child ((signatures i).size-1) (levelSlotRecursiveMarkBudget (signatures i))
              (levelSlotRecursiveChildBudget (signatures i)) (signatures i).absorbed))))
  have quotient := marked_tower_raw_quotient_table_ENTIRE_lookup (Factorial c)
    (markedTowerRefinedLiteralColdTmp child (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome c) unique wanted
  rw [quotient,numerator,Int.toNat_natCast]
  exact ⟨rfl,(marked_tower_refined_sorted_ENTIRE_original_graph_divmod (c:=c) listing colors wanted).2⟩

include colors recursive in
/-- Literal DFS, wacc, Counter, assembly/filter/slot loops and J! accumulation
produce EVERY original parent coefficient under valid smaller-child correctness. -/
theorem marked_tower_refined_literal_cold_miss_ENTIRE_original_coefficient
    (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (markedTowerRefinedLiteralColdMiss child (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome) wanted=
      weightedTableLookup (markedTowerRefinedOriginalKeyStock (h:=h) listing marks children ret) wanted := by
  unfold markedTowerRefinedLiteralColdMiss
  rw [ite_eq_left (level_marked_input_numeric_guard listing colors),weighted_table_compact_lookup,
    marked_tower_source_table_ENTIRE_flatMap_lookup]
  simp only [(marked_tower_refined_literal_cold_stratum_ENTIRE_original_graph listing colors child recursive _ wanted).1]
  rw [sum_map_nat_cast]
  exact marked_tower_refined_physical_ENTIRE_complete_original_coefficient listing colors wanted

end LiteralColdPhysicalCount

/-- Canonical numeric inputs instantiate the physical original-graph theorem.
Only valid, strictly smaller recursive queries are required. -/
theorem marked_tower_refined_literal_cold_miss_ENTIRE_numeric_coefficient
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (size mu chi : Nat) (present : Bool) (guard : mu+chi+bitValue present≤size)
    (recursive : ∀ bound, bound<size → ∀ m x returned,m+x+bitValue returned≤bound → ∀ key,
      weightedTableLookup (child bound m x returned) key=
        weightedTableLookup (markedTowerRefinedNumericOriginalStock bound m x returned) key)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (markedTowerRefinedLiteralColdMiss child size mu chi present) wanted=
      weightedTableLookup (markedTowerRefinedNumericOriginalStock size mu chi present) wanted := by
  let listing := levelNumericInputListing size mu chi present
  let colors := levelNumericInputColorSpec size mu chi present
  have n := level_numeric_input_parent_size size mu chi present guard
  have m := level_numeric_input_mark_count size mu chi present
  have x := level_numeric_input_child_count size mu chi present
  have r := level_numeric_input_return_flag size mu chi present
  have smaller : ∀ bound,bound<listing.elements.length-1 → ∀ m x returned,
      m+x+bitValue returned≤bound → ∀ key,weightedTableLookup (child bound m x returned) key=
        weightedTableLookup (markedTowerRefinedNumericOriginalStock bound m x returned) key := by
    simpa only [listing,n] using recursive
  have physical := marked_tower_refined_literal_cold_miss_ENTIRE_original_coefficient
    listing colors child smaller wanted
  dsimp only [listing] at physical
  rw [n,m,x,r] at physical
  exact physical

/-- Finite recursion executes only the numeric cold miss and its genuine child
calls. The fuel is removed extensionally below at every order, not by a probe. -/
noncomputable def markedTowerRefinedLiteralColdRecursive :
    Nat → Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey
  | 0,_,_,_,_ => []
  | fuel+1,size,mu,chi,present =>
      markedTowerRefinedLiteralColdMiss (markedTowerRefinedLiteralColdRecursive fuel) size mu chi present

/-- Structural child-size descent proves the literal cold recursive execution
at ALL orders and EVERY full original key, without a supplied child oracle. -/
theorem marked_tower_refined_literal_cold_recursive_ENTIRE_original_coefficient
    (fuel size mu chi : Nat) (present : Bool) (enough : size<fuel)
    (guard : mu+chi+bitValue present≤size) (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (markedTowerRefinedLiteralColdRecursive fuel size mu chi present) wanted=
      weightedTableLookup (markedTowerRefinedNumericOriginalStock size mu chi present) wanted := by
  induction fuel generalizing size mu chi present wanted with
  | zero => omega
  | succ fuel ih =>
    rw [markedTowerRefinedLiteralColdRecursive]
    apply marked_tower_refined_literal_cold_miss_ENTIRE_numeric_coefficient _ size mu chi present guard
    intro bound smaller m x returned valid key
    exact ih bound m x returned (by omega) valid key

/-- All sufficient recursion depths have exactly the same complete dictionary. -/
theorem marked_tower_refined_literal_cold_recursive_ENTIRE_fuel_independence
    (first second size mu chi : Nat) (present : Bool)
    (enoughFirst : size<first) (enoughSecond : size<second)
    (guard : mu+chi+bitValue present≤size) (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (markedTowerRefinedLiteralColdRecursive first size mu chi present) wanted=
      weightedTableLookup (markedTowerRefinedLiteralColdRecursive second size mu chi present) wanted :=
  (marked_tower_refined_literal_cold_recursive_ENTIRE_original_coefficient first size mu chi present enoughFirst guard wanted).trans
    (marked_tower_refined_literal_cold_recursive_ENTIRE_original_coefficient second size mu chi present enoughSecond guard wanted).symm

noncomputable def markedTowerRefinedLiteralColdValue (size mu chi : Nat) (present : Bool) :
    FiniteWeightedTable MarkedTowerRefinedLevelRawKey :=
  markedTowerRefinedLiteralColdRecursive (size+1) size mu chi present

/-- The actual numeric cold recursive value counts the ENTIRE original
full-key graph fiber at every valid size/mark/child/physical-return input. -/
theorem marked_tower_refined_literal_cold_value_ENTIRE_original_coefficient
    (size mu chi : Nat) (present : Bool) (guard : mu+chi+bitValue present≤size)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (markedTowerRefinedLiteralColdValue size mu chi present) wanted=
      weightedTableLookup (markedTowerRefinedNumericOriginalStock size mu chi present) wanted :=
  marked_tower_refined_literal_cold_recursive_ENTIRE_original_coefficient
    (size+1) size mu chi present (Nat.lt_succ_self size) guard wanted

/-- Independently labeled original parents, not just a canonical finite label
stock, have the same ALL-order recursive value at every physical refined key. -/
theorem marked_tower_refined_literal_cold_value_ENTIRE_physical_original_coefficient
    {V : Type u} {h : V} (listing : FiniteListing V) {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (markedTowerRefinedLiteralColdValue (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome) wanted=
      weightedTableLookup (markedTowerRefinedOriginalKeyStock (h:=h) listing marks children ret) wanted :=
  marked_tower_refined_child_induction_ENTIRE_physical_coefficient listing colors
    (markedTowerRefinedLiteralColdValue (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome)
    (fun key => marked_tower_refined_literal_cold_value_ENTIRE_original_coefficient
      (listing.elements.length-1) (selectionSize listing.elements marks) (selectionSize listing.elements children)
      ret.isSome (level_marked_input_numeric_guard listing colors) key) wanted

/-- Invalid numeric inputs take the literal production empty branch at every
positive recursion depth; no malformed canonical label stock is counted. -/
theorem marked_tower_refined_literal_cold_recursive_ENTIRE_invalid
    (fuel size mu chi : Nat) (present : Bool) (invalid : ¬mu+chi+bitValue present≤size) :
    markedTowerRefinedLiteralColdRecursive fuel size mu chi present=[] := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp only [markedTowerRefinedLiteralColdRecursive,markedTowerRefinedLiteralColdMiss,invalid,ite_false]


/-- Weighted substitution with no branch rows has no output rows. -/
theorem marked_tower_refined_native_ENTIRE_bind_empty {K J : Type u}
    (table : FiniteWeightedTable K) :
    weightedTableBind table (fun _ => ([] : FiniteWeightedTable J))=[] := by
  induction table with
  | nil => rfl
  | cons entry table ih =>
    simpa only [weightedTableBind,List.flatMap_cons,weightedTableScale,List.map_nil,List.nil_append] using ih

/-- A zero mapped child annihilates the complete literal cartesian slot product. -/
theorem marked_tower_refined_slot_product_ENTIRE_empty_coordinate {c : Nat}
    (tables : Fin c → FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)
    (i : Fin c) (empty : tables i=[]) : markedTowerRefinedSlotProduct tables=[] := by
  have firstEmpty : ∀ slots,markedTowerRefinedSlotProductRun [] slots=[] := by
    intro slots
    induction slots with
    | nil => rfl
    | cons slot slots ih =>
      change markedTowerRefinedSlotProductRun (markedTowerRefinedSlotProductStep [] slot) slots=[]
      exact ih
  have rightEmpty : ∀ stock,markedTowerRefinedSlotProductStep stock []=[] := by
    intro stock
    simp only [markedTowerRefinedSlotProductStep,List.map_nil,marked_tower_refined_native_ENTIRE_bind_empty]
    rfl
  have hit : [] ∈ List.ofFn tables := by rw [←empty]; exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have annihilates : ∀ slots : List (FiniteWeightedTable MarkedTowerRefinedMappedSlotKey),
      []∈slots → ∀ stock,markedTowerRefinedSlotProductRun stock slots=[] := by
    intro slots
    induction slots with
    | nil => simp
    | cons slot slots ih =>
      intro member stock
      obtain same | member := List.mem_cons.mp member
      · subst slot
        change markedTowerRefinedSlotProductRun (markedTowerRefinedSlotProductStep stock []) slots=[]
        rw [rightEmpty]
        exact firstEmpty slots
      · exact ih member _
  exact annihilates (List.ofFn tables) hit _

/-- The actual assembly/slot double loop emits no row when a slot is empty. -/
theorem marked_tower_refined_signature_cold_ENTIRE_empty_slot
    (size : Nat) (present : Bool) {c : Nat} (signatures : Fin c → LevelSlotSignature)
    (sub : Fin c → FiniteWeightedTable MarkedTowerRefinedLevelRawKey) (i : Fin c)
    (empty : markedTowerRefinedMappedSlotRun (signatures i).rootColor (sub i)=[]) :
    markedTowerRefinedSignatureColdRun size present signatures sub=[] := by
  unfold markedTowerRefinedSignatureColdRun
  rw [marked_tower_refined_slot_product_ENTIRE_empty_coordinate _ i empty]
  simp only [markedTowerRefinedAssemblySlotRun,weightedTablePushforward,List.map_nil,
    marked_tower_refined_native_ENTIRE_bind_empty]
  rfl

noncomputable def markedTowerRefinedRecursiveMappedSlot
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (signature : LevelSlotSignature) : FiniteWeightedTable MarkedTowerRefinedMappedSlotKey :=
  markedTowerRefinedMappedSlotRun signature.rootColor
    (child (signature.size-1) (levelSlotRecursiveMarkBudget signature)
      (levelSlotRecursiveChildBudget signature) signature.absorbed)

/-- The actual mapped-child empty test occurs at the candidate prefix before
any descendants of that candidate are visited. -/
noncomputable def markedTowerRefinedPrunedColdDFS
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey) :
    Nat → Nat → Nat → Nat → Nat → Bool → Option LevelSlotSignature → List (List LevelSlotSignature)
  | 0,size,mu,chi,phi,present,_ => if mu=0 ∧ chi=0 ∧ size-bitValue present=phi then [[]] else []
  | left+1,size,mu,chi,phi,present,previous =>
      (markedTowerLevelLiteralSourceSteps size mu chi phi present previous).flatMap (fun signature =>
        if markedTowerRefinedRecursiveMappedSlot child signature=[] then [] else
        (markedTowerRefinedPrunedColdDFS child left (size-signature.size) (mu-signature.markCount)
          (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
          (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)).map (fun rest => signature::rest))

noncomputable def markedTowerRefinedColdWordGuard
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (rows : List LevelSlotSignature) : Bool :=
  rows.all (fun signature => decide (markedTowerRefinedRecursiveMappedSlot child signature≠[]))

/-- Prefix pruning retains exactly the complete words with nonempty actual
mapped child tables, preserving every traversal multiplicity. -/
theorem marked_tower_refined_pruned_cold_DFS_ENTIRE_filter
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (left size mu chi phi : Nat) (present : Bool) (previous : Option LevelSlotSignature) :
    markedTowerRefinedPrunedColdDFS child left size mu chi phi present previous=
      (markedTowerLevelLiteralDescriptorDFS left size mu chi phi present previous).filter (markedTowerRefinedColdWordGuard child) := by
  induction left generalizing size mu chi phi present previous with
  | zero =>
    simp only [markedTowerRefinedPrunedColdDFS,markedTowerLevelLiteralDescriptorDFS]
    split <;> simp [markedTowerRefinedColdWordGuard]
  | succ left ih =>
    rw [markedTowerRefinedPrunedColdDFS,markedTowerLevelLiteralDescriptorDFS,List.filter_flatMap]
    apply congrArg (fun f => (markedTowerLevelLiteralSourceSteps size mu chi phi present previous).flatMap f)
    funext signature
    by_cases empty : markedTowerRefinedRecursiveMappedSlot child signature=[]
    · simp [empty,List.filter_map,markedTowerRefinedColdWordGuard]
    · rw [ite_eq_right empty,ih,List.filter_map]
      have guard : (markedTowerRefinedColdWordGuard child ∘ fun rest => signature::rest)=markedTowerRefinedColdWordGuard child := by
        funext rest
        simp [markedTowerRefinedColdWordGuard,empty]
      rw [guard]

/-- Every COMPLETE discarded word has an empty actual refined parent table,
including all returned/free words, not just a vanishing scalar approximation. -/
theorem marked_tower_refined_cold_rejected_word_ENTIRE_empty
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (size : Nat) (present : Bool) {c : Nat} (rows : List LevelSlotSignature)
    (length : rows.length=c) (rejected : markedTowerRefinedColdWordGuard child rows≠true) :
    let signatures := markedTowerLevelLiteralWordArray c rows
    markedTowerRefinedSignatureColdRun size present signatures (fun i =>
      child ((signatures i).size-1) (levelSlotRecursiveMarkBudget (signatures i))
        (levelSlotRecursiveChildBudget (signatures i)) (signatures i).absorbed)=[] := by
  have failure : ¬∀ signature∈rows,markedTowerRefinedRecursiveMappedSlot child signature≠[] := by
    intro good
    apply rejected
    simpa only [markedTowerRefinedColdWordGuard,List.all_eq_true,decide_eq_true_eq] using good
  obtain ⟨signature,empty⟩ := not_forall.mp failure
  obtain ⟨member,empty⟩ := not_imp.mp empty
  have empty : markedTowerRefinedRecursiveMappedSlot child signature=[] := Classical.not_not.mp empty
  obtain ⟨i,bounded,same⟩ := List.mem_iff_getElem.mp member
  let slot : Fin c := ⟨i,by omega⟩
  have coordinate : markedTowerLevelLiteralWordArray c rows slot=signature := by
    simp only [markedTowerLevelLiteralWordArray,slot,List.getElem?_eq_getElem bounded,Option.getD_some,same]
  apply marked_tower_refined_signature_cold_ENTIRE_empty_slot size present
    (markedTowerLevelLiteralWordArray c rows) _ slot
  change markedTowerRefinedRecursiveMappedSlot child (markedTowerLevelLiteralWordArray c rows slot)=[]
  rw [coordinate]
  exact empty

/-- Discarding branches that are literally empty preserves the entire list,
so no signed coefficient or zero-removal convention is needed for this skip. -/
theorem marked_tower_refined_native_ENTIRE_discard_empty_branches {A B : Type u}
    (xs : List A) (keep : A → Bool) (branch : A → List B)
    (empty : ∀ a∈xs,keep a≠true → branch a=[]) :
    (xs.filter keep).flatMap branch=xs.flatMap branch := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases retained : keep a=true
    · simp only [List.filter_cons,retained,ite_true,List.flatMap_cons]
      rw [ih (fun b member => empty b (List.mem_cons_of_mem a member))]
    · have discarded := empty a List.mem_cons_self retained
      have flag : keep a=false := by cases value : keep a <;> simp_all
      simp only [List.filter_cons,flag,Bool.false_eq_true,ite_false,List.flatMap_cons,discarded,List.nil_append]
      exact ih (fun b member => empty b (List.mem_cons_of_mem a member))

/-- Literal tmp accumulation with the genuine prefix empty-child skip. -/
noncomputable def markedTowerRefinedPrunedColdTmp
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (size mu chi : Nat) (present : Bool) (c : Nat) : FiniteWeightedTable MarkedTowerRefinedLevelRawKey :=
  weightedTableCompact ((markedTowerRefinedPrunedColdDFS child c size mu chi
    (size-mu-chi-bitValue present) present none).flatMap (fun rows =>
      let signatures := markedTowerLevelLiteralWordArray c rows
      weightedTableScale (((Factorial c / markedTowerLevelLiteralCounterFactor rows)*
        markedTowerLevelLiteralWordLabelProduct mu chi (size-mu-chi-bitValue present) present rows : Nat) : Int)
        (markedTowerRefinedSignatureColdRun size present signatures (fun i =>
          child ((signatures i).size-1) (levelSlotRecursiveMarkBudget (signatures i))
            (levelSlotRecursiveChildBudget (signatures i)) (signatures i).absorbed))))

/-- The early skip preserves the ENTIRE coalesced tmp dictionary for arbitrary
child tables, including signed rows and duplicate keys. -/
theorem marked_tower_refined_pruned_cold_tmp_ENTIRE_literal
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (size mu chi : Nat) (present : Bool) (c : Nat) :
    markedTowerRefinedPrunedColdTmp child size mu chi present c=
      markedTowerRefinedLiteralColdTmp child size mu chi present c := by
  unfold markedTowerRefinedPrunedColdTmp markedTowerRefinedLiteralColdTmp
  rw [marked_tower_refined_pruned_cold_DFS_ENTIRE_filter]
  apply congrArg weightedTableCompact
  apply marked_tower_refined_native_ENTIRE_discard_empty_branches
  intro rows visited rejected
  have length := marked_tower_level_literal_DFS_ENTIRE_length _ _ _ _ _ _ _ rows visited
  dsimp only
  rw [marked_tower_refined_cold_rejected_word_ENTIRE_empty child size present rows length rejected]
  rfl

noncomputable def markedTowerRefinedPrunedColdMiss
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (size mu chi : Nat) (present : Bool) : FiniteWeightedTable MarkedTowerRefinedLevelRawKey :=
  if mu+chi+bitValue present≤size then
    weightedTableCompact ((finListing (size+1)).elements.flatMap (fun c =>
      markedTowerRawQuotientTable (Factorial c.val) (markedTowerRefinedPrunedColdTmp child size mu chi present c.val)))
  else []

/-- Literal prefix pruning preserves the complete all-cone parent execution. -/
theorem marked_tower_refined_pruned_cold_miss_ENTIRE_literal
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (size mu chi : Nat) (present : Bool) :
    markedTowerRefinedPrunedColdMiss child size mu chi present=
      markedTowerRefinedLiteralColdMiss child size mu chi present := by
  simp only [markedTowerRefinedPrunedColdMiss,markedTowerRefinedLiteralColdMiss,
    marked_tower_refined_pruned_cold_tmp_ENTIRE_literal]

/-- Recursive child calls themselves use the prefix-pruned miss. No table of
original graph objects is invoked by any execution branch. -/
noncomputable def markedTowerRefinedPrunedColdRecursive :
    Nat → Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey
  | 0,_,_,_,_ => []
  | fuel+1,size,mu,chi,present =>
      markedTowerRefinedPrunedColdMiss (markedTowerRefinedPrunedColdRecursive fuel) size mu chi present

/-- EVERY all-order full-key original graph coefficient is produced by the
actual prefix-pruned cold child recursion, not a one-step conditional census. -/
theorem marked_tower_refined_pruned_cold_recursive_ENTIRE_original_coefficient
    (fuel size mu chi : Nat) (present : Bool) (enough : size<fuel)
    (guard : mu+chi+bitValue present≤size) (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (markedTowerRefinedPrunedColdRecursive fuel size mu chi present) wanted=
      weightedTableLookup (markedTowerRefinedNumericOriginalStock size mu chi present) wanted := by
  induction fuel generalizing size mu chi present wanted with
  | zero => omega
  | succ fuel ih =>
    rw [markedTowerRefinedPrunedColdRecursive,marked_tower_refined_pruned_cold_miss_ENTIRE_literal]
    apply marked_tower_refined_literal_cold_miss_ENTIRE_numeric_coefficient _ size mu chi present guard
    intro bound smaller m x returned valid key
    exact ih bound m x returned (by omega) valid key


/-- The production cold value uses the proved sufficient structural depth. -/
noncomputable def markedTowerRefinedPrunedColdValue (size mu chi : Nat) (present : Bool) :
    FiniteWeightedTable MarkedTowerRefinedLevelRawKey :=
  markedTowerRefinedPrunedColdRecursive (size+1) size mu chi present

/-- ALL physical full-key graph fibers are counted by the prefix-pruned cold
recursive production loops, preserving the independent labels and return pin. -/
theorem marked_tower_refined_pruned_cold_value_ENTIRE_physical_graph_count
    {V : Type u} {h : V} (listing : FiniteListing V) {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (markedTowerRefinedPrunedColdValue (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome) wanted=
      (finiteCardinality ⟨subtypeListing
        (levelMarkedFlatGraphListing listing h (fun a => marks a ∨ children a) ret)
        (fun graph => markedTowerOriginalRefinedLevelRawKey listing marks children ret graph=wanted)⟩ : Int) := by
  have numeric := fun key => marked_tower_refined_pruned_cold_recursive_ENTIRE_original_coefficient
    (listing.elements.length-1+1) (listing.elements.length-1) (selectionSize listing.elements marks)
    (selectionSize listing.elements children) ret.isSome (Nat.lt_succ_self _)
    (level_marked_input_numeric_guard listing colors) key
  have physical := marked_tower_refined_child_induction_ENTIRE_physical_coefficient listing colors
    (markedTowerRefinedPrunedColdValue (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome) numeric wanted
  exact physical.trans (marked_tower_refined_original_stock_ENTIRE_full_fiber listing marks children ret wanted)

/-- Coalescing and zero filtering enforce genuine dictionary storage at every
cold recursive depth, including the invalid and zero-fuel empty branches. -/
theorem marked_tower_refined_pruned_cold_recursive_ENTIRE_storage
    (fuel size mu chi : Nat) (present : Bool) :
    ((markedTowerRefinedPrunedColdRecursive fuel size mu chi present).map Prod.fst).Nodup ∧
      ∀ entry∈markedTowerRefinedPrunedColdRecursive fuel size mu chi present,entry.2≠0 := by
  cases fuel with
  | zero => exact ⟨List.nodup_nil,by intro _ member; cases member⟩
  | succ fuel =>
    rw [markedTowerRefinedPrunedColdRecursive,markedTowerRefinedPrunedColdMiss]
    split
    · exact ⟨marked_tower_source_table_compact_ENTIRE_unique _,
        marked_tower_source_table_remove_zeros_ENTIRE_nonzero _⟩
    · exact ⟨List.nodup_nil,by intro _ member; cases member⟩

/-- Complete mathematical cache payload contract for the actual cold recursive
value: positive unique rows and EVERY original full-key coefficient. This does
not yet certify separately threaded recursive cache hits or disk decoding. -/
theorem marked_tower_refined_pruned_cold_value_ENTIRE_dictionary
    (size mu chi : Nat) (present : Bool) (guard : mu+chi+bitValue present≤size) :
    (∀ entry∈markedTowerRefinedPrunedColdValue size mu chi present,0<entry.2) ∧
    ((markedTowerRefinedPrunedColdValue size mu chi present).map Prod.fst).Nodup ∧
    (∀ key,weightedTableLookup (markedTowerRefinedPrunedColdValue size mu chi present) key=
      weightedTableLookup (markedTowerRefinedNumericOriginalStock size mu chi present) key) := by
  have storage := marked_tower_refined_pruned_cold_recursive_ENTIRE_storage (size+1) size mu chi present
  have coefficients := fun key => marked_tower_refined_pruned_cold_recursive_ENTIRE_original_coefficient
    (size+1) size mu chi present (Nat.lt_succ_self size) guard key
  refine ⟨?_,storage.1,coefficients⟩
  intro entry member
  have lookup := marked_tower_source_table_ENTIRE_entry_lookup
    (markedTowerRefinedPrunedColdValue size mu chi present) storage.1 entry member
  have nonzero := storage.2 entry member
  have counted := coefficients entry.1
  change weightedTableLookup (markedTowerRefinedPrunedColdValue size mu chi present) entry.1=
    weightedTableLookup (markedTowerRefinedOriginalKeyStock
      (h:=levelNumericInputEntry size mu chi present) (levelNumericInputListing size mu chi present)
      LevelNumericInputMark LevelNumericInputChild (levelNumericInputReturn size mu chi present)) entry.1 at counted
  rw [marked_tower_refined_original_stock_ENTIRE_full_fiber] at counted
  have nonnegative : 0≤entry.2 := by
    rw [←lookup,counted]
    exact Int.natCast_nonneg _
  omega

end ReducibleFlow.Formal

-- FR541: recursive full-key cache execution and original physical graph fibers.
namespace ReducibleFlow.Formal
open Classical
universe u v w

abbrev MarkedTowerRefinedExecutedLeaf := List LevelSlotSignature × FiniteWeightedTable MarkedTowerRefinedLevelRawKey

inductive MarkedTowerRefinedSlotTablesModel :
    List (FiniteWeightedTable MarkedTowerRefinedMappedSlotKey) →
    List (FiniteWeightedTable MarkedTowerRefinedMappedSlotKey) → Prop
  | nil : MarkedTowerRefinedSlotTablesModel [] []
  | cons {first second rest remainder}
      (head : ∀ observe,weightedTableObservation first observe=weightedTableObservation second observe)
      (tail : MarkedTowerRefinedSlotTablesModel rest remainder) :
      MarkedTowerRefinedSlotTablesModel (first::rest) (second::remainder)

theorem marked_tower_refined_slot_tables_ENTIRE_append
    {first second rest remainder : List (FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)}
    (head : MarkedTowerRefinedSlotTablesModel first second)
    (tail : MarkedTowerRefinedSlotTablesModel rest remainder) :
    MarkedTowerRefinedSlotTablesModel (first++rest) (second++remainder) := by
  induction head with
  | nil => exact tail
  | cons head _ ih => exact .cons head ih

theorem marked_tower_refined_slot_product_run_ENTIRE_dictionary_transport
    (slots reference : List (FiniteWeightedTable MarkedTowerRefinedMappedSlotKey))
    (same : MarkedTowerRefinedSlotTablesModel slots reference)
    (stock original : FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)
    (stockSame : ∀ observe,weightedTableObservation stock observe=weightedTableObservation original observe) :
    ∀ observe,weightedTableObservation (markedTowerRefinedSlotProductRun stock slots) observe=
      weightedTableObservation (markedTowerRefinedSlotProductRun original reference) observe := by
  induction same generalizing stock original with
  | nil => exact stockSame
  | @cons first second rest remainder head tail ih =>
    apply ih (markedTowerRefinedSlotProductStep stock first) (markedTowerRefinedSlotProductStep original second)
    intro observe
    rw [marked_tower_refined_slot_product_step_ENTIRE_observation,
      marked_tower_refined_slot_product_step_ENTIRE_observation]
    simp only [head]
    exact stockSame _

noncomputable def markedTowerRefinedExecutedLeafTable
    (rows : List LevelSlotSignature) (slots : List (FiniteWeightedTable MarkedTowerRefinedMappedSlotKey))
    (assembly : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey) (present : Bool) :
    FiniteWeightedTable MarkedTowerRefinedLevelRawKey :=
  markedTowerRefinedAssemblySlotRun (markedTowerLevelLiteralPackedMask (rows.map LevelSlotSignature.absorbed))
    present assembly (markedTowerRefinedSlotProductRun [(([],0,[]),1)] slots)

theorem marked_tower_refined_executed_leaf_ENTIRE_dictionary_transport
    (rows : List LevelSlotSignature)
    (slots reference : List (FiniteWeightedTable MarkedTowerRefinedMappedSlotKey))
    (same : MarkedTowerRefinedSlotTablesModel slots reference)
    (assembly original : FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey)
    (assemblySame : ∀ observe,weightedTableObservation assembly observe=weightedTableObservation original observe)
    (present : Bool) (observe : MarkedTowerRefinedLevelRawKey → Int) :
    weightedTableObservation (markedTowerRefinedExecutedLeafTable rows slots assembly present) observe=
      weightedTableObservation (markedTowerRefinedExecutedLeafTable rows reference original present) observe := by
  have products := marked_tower_refined_slot_product_run_ENTIRE_dictionary_transport slots reference same
    [(([],0,[]),1)] [(([],0,[]),1)] (fun _ => rfl)
  unfold markedTowerRefinedExecutedLeafTable
  rw [marked_tower_refined_assembly_slots_ENTIRE_observation,
    marked_tower_refined_assembly_slots_ENTIRE_observation,
    marked_tower_refined_assembly_post_filter_ENTIRE_observation,
    marked_tower_refined_assembly_post_filter_ENTIRE_observation]
  simp only [products]
  exact assemblySame _

noncomputable def markedTowerRefinedCachedDFS {Cache : Type w}
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerRefinedMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache →
      FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey × Cache) :
    Nat → Nat → Nat → Nat → Nat → Bool → Option LevelSlotSignature →
      List LevelSlotSignature → List (FiniteWeightedTable MarkedTowerRefinedMappedSlotKey) →
      Cache → List MarkedTowerRefinedExecutedLeaf × Cache
  | 0,size,mu,chi,phi,present,_,rows,slots,cache =>
      if mu=0 ∧ chi=0 ∧ size-bitValue present=phi then
        let queried := assemblyQuery rows size present cache
        ([(rows,markedTowerRefinedExecutedLeafTable rows slots queried.1 present)],queried.2)
      else ([],cache)
  | left+1,size,mu,chi,phi,present,previous,rows,slots,cache =>
      markedTowerLevelStateFlatMap (fun signature current =>
        let queried := slotQuery signature current
        if queried.1=[] then ([],queried.2) else
          markedTowerRefinedCachedDFS slotQuery assemblyQuery left (size-signature.size)
            (mu-signature.markCount) (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
            (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)
            (rows++[signature]) (slots++[queried.1]) queried.2)
        (markedTowerLevelLiteralSourceSteps size mu chi phi present previous) cache

noncomputable def markedTowerRefinedCompletePrefixLeaf
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (size : Nat) (present : Bool) (rows : List LevelSlotSignature) : MarkedTowerRefinedExecutedLeaf :=
  let returned := decide (bitValue present-(rows.map (fun sig => bitValue sig.absorbed)).sum=1)
  (rows,markedTowerRefinedExecutedLeafTable rows (rows.map (markedTowerRefinedRecursiveMappedSlot child))
    (markedTowerRefinedAssemblyNativeRawTable rows.length (size-(rows.map LevelSlotSignature.size).sum)
      (markedTowerLevelLiteralMaskPair rows).1 returned) returned)

theorem marked_tower_refined_state_flatMap_ENTIRE_measured_execution
    {A : Type u} {B : Type v} {Cache : Type w} {Observation : Type}
    (models : Cache → Prop) (visit : A → Cache → List B × Cache)
    (measure : B → Observation) (emit : A → List Observation) (xs : List A)
    (correct : ∀ a ∈ xs,∀ cache,models cache →
      (visit a cache).1.map measure=emit a ∧ models (visit a cache).2)
    (cache : Cache) (valid : models cache) :
    (markedTowerLevelStateFlatMap visit xs cache).1.map measure=xs.flatMap emit ∧
      models (markedTowerLevelStateFlatMap visit xs cache).2 := by
  induction xs generalizing cache with
  | nil => exact ⟨rfl,valid⟩
  | cons a rest ih =>
    have first := correct a List.mem_cons_self cache valid
    have later := ih (fun b member => correct b (List.mem_cons_of_mem a member)) _ first.2
    refine ⟨?_,later.2⟩
    change ((visit a cache).1++_).map measure=_
    rw [List.map_append,first.1,later.1]
    rfl

theorem marked_tower_refined_cached_DFS_ENTIRE_dictionary_execution {Cache : Type w}
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (bound : Nat) (originalReturn : Bool) (models : Cache → Prop)
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerRefinedMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache →
      FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey × Cache)
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<bound →
      ∀ cache,models cache →
        (∀ observe,weightedTableObservation (slotQuery signature cache).1 observe=
          weightedTableObservation ((markedTowerRefinedRecursiveMappedSlot child) signature) observe) ∧
        ((slotQuery signature cache).1=[] ↔ (markedTowerRefinedRecursiveMappedSlot child) signature=[]) ∧
        models (slotQuery signature cache).2)
    (assemblyCorrect : ∀ rows size present cache,models cache →
      (∀ observe,weightedTableObservation (assemblyQuery rows size present cache).1 observe=
        weightedTableObservation (markedTowerRefinedAssemblyNativeRawTable rows.length size (markedTowerLevelLiteralMaskPair rows).1 present) observe) ∧
      models (assemblyQuery rows size present cache).2)
    (measure : MarkedTowerRefinedExecutedLeaf → Int)
    (respects : ∀ rows first second,
      (∀ observe,weightedTableObservation first observe=weightedTableObservation second observe) →
      measure (rows,first)=measure (rows,second))
    (left size mu chi phi : Nat) (present : Bool) (previous : Option LevelSlotSignature)
    (chosen : List LevelSlotSignature) (slots : List (FiniteWeightedTable MarkedTowerRefinedMappedSlotKey))
    (cache : Cache) (valid : models cache)
    (sizeInvariant : size=bound-(chosen.map LevelSlotSignature.size).sum)
    (returnInvariant : bitValue present=bitValue originalReturn-(chosen.map (fun sig => bitValue sig.absorbed)).sum)
    (slotInvariant : MarkedTowerRefinedSlotTablesModel slots
      (chosen.map (markedTowerRefinedRecursiveMappedSlot child))) :
    (markedTowerRefinedCachedDFS slotQuery assemblyQuery left size mu chi phi present previous chosen slots cache).1.map measure=
      ((markedTowerRefinedPrunedColdDFS child) left size mu chi phi present previous).map
        (fun rest => measure ((markedTowerRefinedCompletePrefixLeaf child) bound originalReturn (chosen++rest))) ∧
    models (markedTowerRefinedCachedDFS slotQuery assemblyQuery left size mu chi phi present previous chosen slots cache).2 := by
  induction left generalizing size mu chi phi present previous chosen slots cache with
  | zero =>
    unfold markedTowerRefinedCachedDFS markedTowerRefinedPrunedColdDFS
    split
    · have queried := assemblyCorrect chosen size present cache valid
      have returnSame : decide (bitValue originalReturn-(chosen.map (fun sig => bitValue sig.absorbed)).sum=1)=present := by
        rw [←returnInvariant,marked_tower_level_bool_ENTIRE_recover]
      refine ⟨?_,queried.2⟩
      simp only [List.map_cons,List.map_nil,List.append_nil]
      apply congrArg (fun n : Int => [n])
      unfold markedTowerRefinedCompletePrefixLeaf
      rw [←sizeInvariant,returnSame]
      exact respects chosen _ _ (marked_tower_refined_executed_leaf_ENTIRE_dictionary_transport
        chosen slots (chosen.map (markedTowerRefinedRecursiveMappedSlot child)) slotInvariant _ _ queried.1 present)
    · exact ⟨rfl,valid⟩
  | succ left ih =>
    let steps := markedTowerLevelLiteralSourceSteps size mu chi phi present previous
    let visit := fun signature current =>
      let queried := slotQuery signature current
      if queried.1=[] then ([],queried.2) else
        markedTowerRefinedCachedDFS slotQuery assemblyQuery left (size-signature.size)
          (mu-signature.markCount) (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
          (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)
          (chosen++[signature]) (slots++[queried.1]) queried.2
    let emit := fun signature =>
      if (markedTowerRefinedRecursiveMappedSlot child) signature=[] then [] else
        ((markedTowerRefinedPrunedColdDFS child) left (size-signature.size) (mu-signature.markCount)
          (chi-signature.childCount) (phi-levelSlotSignatureFiller signature)
          (markedTowerLevelRemainingReturn present signature.absorbed) (some signature)).map
          (fun rest => measure ((markedTowerRefinedCompletePrefixLeaf child) bound originalReturn (chosen++signature::rest)))
    have visits : ∀ signature ∈ steps,∀ current,models current →
        (visit signature current).1.map measure=emit signature ∧ models (visit signature current).2 := by
      intro signature member current correct
      have step := (marked_tower_level_literal_slot_types_ENTIRE_membership size mu chi present signature).mp
        (List.mem_filter.mp member).1
      have smaller : signature.size-1<bound := by have := Nat.sub_le bound (chosen.map LevelSlotSignature.size).sum; omega
      have query := slotCorrect signature step.1 smaller current correct
      dsimp only [visit,emit]
      by_cases empty : (markedTowerRefinedRecursiveMappedSlot child) signature=[]
      · rw [ite_eq_left empty,ite_eq_left (query.2.1.mpr empty)]
        exact ⟨rfl,query.2.2⟩
      · rw [ite_eq_right empty,ite_eq_right (fun e => empty (query.2.1.mp e))]
        have nextSize : size-signature.size=bound-((chosen++[signature]).map LevelSlotSignature.size).sum := by
          simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
          omega
        have nextReturn : bitValue (markedTowerLevelRemainingReturn present signature.absorbed)=
            bitValue originalReturn-((chosen++[signature]).map (fun sig => bitValue sig.absorbed)).sum := by
          rw [marked_tower_level_remaining_return_ENTIRE_bit present signature.absorbed step.2.2.2.2.2.1]
          simp only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
          omega
        have nextSlots : MarkedTowerRefinedSlotTablesModel
            (slots++[(slotQuery signature current).1]) ((chosen++[signature]).map (markedTowerRefinedRecursiveMappedSlot child)) := by
          rw [List.map_append,List.map_cons,List.map_nil]
          exact marked_tower_refined_slot_tables_ENTIRE_append slotInvariant (.cons query.1 .nil)
        have child := ih (size-signature.size) (mu-signature.markCount) (chi-signature.childCount)
          (phi-levelSlotSignatureFiller signature) (markedTowerLevelRemainingReturn present signature.absorbed)
          (some signature) (chosen++[signature]) (slots++[(slotQuery signature current).1])
          (slotQuery signature current).2 query.2.2 nextSize nextReturn nextSlots
        simpa only [List.append_assoc,List.singleton_append] using child
    have all := marked_tower_refined_state_flatMap_ENTIRE_measured_execution models visit measure emit steps visits cache valid
    refine ⟨all.1.trans ?_,all.2⟩
    rw [markedTowerRefinedPrunedColdDFS,List.map_flatMap]
    apply congrArg (fun f => steps.flatMap f)
    funext signature
    dsimp only [emit]
    split <;> simp [List.map_map,Function.comp_def]

/-- Complete source words recover the actual residual size and return bit. -/
theorem marked_tower_refined_complete_prefix_ENTIRE_cold_word
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (size : Nat) (present : Bool) (rows : List LevelSlotSignature)
    (positive : ∀ signature ∈ rows,0<signature.size)
    (observe : MarkedTowerRefinedLevelRawKey → Int) :
    weightedTableObservation (markedTowerRefinedCompletePrefixLeaf child size present rows).2 observe=
      weightedTableObservation (markedTowerRefinedSignatureColdRun size present
        (markedTowerLevelLiteralWordArray rows.length rows) (fun i =>
          child ((markedTowerLevelLiteralWordArray rows.length rows i).size-1)
            (levelSlotRecursiveMarkBudget (markedTowerLevelLiteralWordArray rows.length rows i))
            (levelSlotRecursiveChildBudget (markedTowerLevelLiteralWordArray rows.length rows i))
            (markedTowerLevelLiteralWordArray rows.length rows i).absorbed)) observe := by
  let signatures := markedTowerLevelLiteralWordArray rows.length rows
  have listed : List.ofFn signatures=rows := marked_tower_level_literal_array_ENTIRE_list rows
  have each : ∀ i,0<(signatures i).size := by
    intro i
    exact positive _ (listed ▸ List.mem_ofFn.mpr ⟨i,rfl⟩)
  have sized := level_slot_signature_size_sum signatures each
  have free : levelSlotRecursiveFreeCount size signatures=size-(rows.map LevelSlotSignature.size).sum := by
    unfold levelSlotRecursiveFreeCount
    rw [Nat.sub_sub,←sized]
    have mapped : (finListing rows.length).elements.map (fun i => (signatures i).size)=
        rows.map LevelSlotSignature.size := by
      simpa only [finListing,List.finRange,List.map_ofFn,Function.comp_def] using
        congrArg (List.map LevelSlotSignature.size) listed
    rw [mapped]
  have returned : levelSlotRecursiveResidualReturn present signatures=
      decide (bitValue present-(rows.map (fun sig => bitValue sig.absorbed)).sum=1) := by
    unfold levelSlotRecursiveResidualReturn levelSlotRecursiveAbsorbedCount
    have mapped : (finListing rows.length).elements.map (fun i => bitValue (signatures i).absorbed)=
        rows.map (fun sig => bitValue sig.absorbed) := by
      simpa only [finListing,List.finRange,List.map_ofFn,Function.comp_def] using
        congrArg (List.map (fun sig => bitValue sig.absorbed)) listed
    rw [mapped]
  have tables : List.ofFn (fun i => markedTowerRefinedRecursiveMappedSlot child (signatures i))=
      rows.map (markedTowerRefinedRecursiveMappedSlot child) := by
    simpa only [List.map_ofFn,Function.comp_def] using
      congrArg (List.map (markedTowerRefinedRecursiveMappedSlot child)) listed
  have bits : List.ofFn (fun i => (signatures i).absorbed)=rows.map LevelSlotSignature.absorbed := by
    simpa only [List.map_ofFn,Function.comp_def] using
      congrArg (List.map LevelSlotSignature.absorbed) listed
  unfold markedTowerRefinedCompletePrefixLeaf markedTowerRefinedExecutedLeafTable
  unfold markedTowerRefinedSignatureColdRun markedTowerRefinedSlotProduct
  change _=weightedTableObservation (markedTowerRefinedAssemblySlotRun _ _ _
    (markedTowerRefinedSlotProductRun [(([],0,[]),1)]
      (List.ofFn (fun i => markedTowerRefinedRecursiveMappedSlot child (signatures i))))) observe
  rw [tables,bits,free,returned,listed]
  exact (marked_tower_refined_assembly_raw_cached_ENTIRE_parent_observation (fun _ => none)
    (by intro _ _ absent; cases absent) rows.length (size-(rows.map LevelSlotSignature.size).sum)
    (markedTowerLevelLiteralMaskPair rows).1
    (markedTowerLevelLiteralPackedMask (rows.map LevelSlotSignature.absorbed))
    (decide (bitValue present-(rows.map (fun sig => bitValue sig.absorbed)).sum=1))
    markedTowerRefinedAssemblyColdCache marked_tower_refined_assembly_ENTIRE_cold_models
    (markedTowerRefinedSlotProductRun [(([],0,[]),1)] (rows.map (markedTowerRefinedRecursiveMappedSlot child)))
    observe).symm

theorem marked_tower_refined_complete_prefix_ENTIRE_scaled_cold_lookup
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (size : Nat) (present : Bool) (rows : List LevelSlotSignature) (c coefficient : Nat)
    (length : rows.length=c) (positive : ∀ signature ∈ rows,0<signature.size)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    (coefficient : Int)*weightedTableLookup (markedTowerRefinedCompletePrefixLeaf child size present rows).2 wanted=
      (coefficient : Int)*weightedTableLookup (markedTowerRefinedSignatureColdRun size present
        (markedTowerLevelLiteralWordArray c rows) (fun i =>
          child ((markedTowerLevelLiteralWordArray c rows i).size-1)
            (levelSlotRecursiveMarkBudget (markedTowerLevelLiteralWordArray c rows i))
            (levelSlotRecursiveChildBudget (markedTowerLevelLiteralWordArray c rows i))
            (markedTowerLevelLiteralWordArray c rows i).absorbed)) wanted := by
  subst c
  unfold weightedTableLookup
  rw [marked_tower_refined_complete_prefix_ENTIRE_cold_word child size present rows positive]

noncomputable def markedTowerRefinedCachedTmp {Cache : Type w}
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerRefinedMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache →
      FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey × Cache)
    (size mu chi : Nat) (present : Bool) (c : Nat) (cache : Cache) :
    FiniteWeightedTable MarkedTowerRefinedLevelRawKey × Cache :=
  let run := markedTowerRefinedCachedDFS slotQuery assemblyQuery c size mu chi
    (size-mu-chi-bitValue present) present none [] [] cache
  (weightedTableCompact (run.1.flatMap (fun leaf => weightedTableScale
    (((Factorial c / markedTowerLevelLiteralCounterFactor leaf.1)*
      markedTowerLevelLiteralWordLabelProduct mu chi (size-mu-chi-bitValue present) present leaf.1 : Nat) : Int) leaf.2)),run.2)

section RefinedCachedExecution
variable {Cache : Type w}
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (bound : Nat) (models : Cache → Prop)
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerRefinedMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache →
      FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey × Cache)
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<bound →
      ∀ cache,models cache →
        (∀ observe,weightedTableObservation (slotQuery signature cache).1 observe=
          weightedTableObservation (markedTowerRefinedRecursiveMappedSlot child signature) observe) ∧
        ((slotQuery signature cache).1=[] ↔ markedTowerRefinedRecursiveMappedSlot child signature=[]) ∧
        models (slotQuery signature cache).2)
    (assemblyCorrect : ∀ rows size present cache,models cache →
      (∀ observe,weightedTableObservation (assemblyQuery rows size present cache).1 observe=
        weightedTableObservation (markedTowerRefinedAssemblyNativeRawTable rows.length size
          (markedTowerLevelLiteralMaskPair rows).1 present) observe) ∧
      models (assemblyQuery rows size present cache).2)
include slotCorrect assemblyCorrect in
/-- All raw keys, exact DFS order and every cache update feed the complete
signed tmp numerator; assembly rows may have signed duplicates and any order. -/
theorem marked_tower_refined_cached_tmp_ENTIRE_cold_lookup
    (mu chi : Nat) (present : Bool) (c : Nat) (cache : Cache) (valid : models cache)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (markedTowerRefinedCachedTmp slotQuery assemblyQuery bound mu chi present c cache).1 wanted=
      weightedTableLookup (markedTowerRefinedPrunedColdTmp child bound mu chi present c) wanted ∧
    models (markedTowerRefinedCachedTmp slotQuery assemblyQuery bound mu chi present c cache).2 := by
  let measure := fun leaf : MarkedTowerRefinedExecutedLeaf =>
    (((Factorial c / markedTowerLevelLiteralCounterFactor leaf.1)*
      markedTowerLevelLiteralWordLabelProduct mu chi (bound-mu-chi-bitValue present) present leaf.1 : Nat) : Int)*
      weightedTableLookup leaf.2 wanted
  have respects : ∀ rows first second,
      (∀ observe,weightedTableObservation first observe=weightedTableObservation second observe) →
      measure (rows,first)=measure (rows,second) := by
    intro rows first second same
    change _*weightedTableObservation first _=_*weightedTableObservation second _
    rw [same]
  have run := marked_tower_refined_cached_DFS_ENTIRE_dictionary_execution child bound present models
    slotQuery assemblyQuery slotCorrect assemblyCorrect measure respects c bound mu chi
    (bound-mu-chi-bitValue present) present none [] [] cache valid (by simp) (by simp) .nil
  refine ⟨?_,run.2⟩
  unfold markedTowerRefinedCachedTmp markedTowerRefinedPrunedColdTmp
  rw [weighted_table_compact_lookup,weighted_table_compact_lookup,
    marked_tower_source_table_ENTIRE_flatMap_lookup,marked_tower_source_table_ENTIRE_flatMap_lookup]
  simp only [weighted_table_scale_lookup]
  change ((markedTowerRefinedCachedDFS slotQuery assemblyQuery c bound mu chi
    (bound-mu-chi-bitValue present) present none [] [] cache).1.map measure).sum=_
  rw [run.1]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rows visited
  have literal : rows ∈ markedTowerLevelLiteralDescriptorDFS c bound mu chi
      (bound-mu-chi-bitValue present) present none := by
    rw [marked_tower_refined_pruned_cold_DFS_ENTIRE_filter] at visited
    exact (List.mem_filter.mp visited).1
  have length := marked_tower_level_literal_DFS_ENTIRE_length c bound mu chi (bound-mu-chi-bitValue present) present none rows literal
  have positive := marked_tower_level_literal_DFS_ENTIRE_positive c bound mu chi (bound-mu-chi-bitValue present) present none rows literal
  dsimp only [measure,List.nil_append]
  change (((Factorial c / markedTowerLevelLiteralCounterFactor rows)*
    markedTowerLevelLiteralWordLabelProduct mu chi (bound-mu-chi-bitValue present) present rows : Nat) : Int)*
    weightedTableLookup (markedTowerRefinedCompletePrefixLeaf child bound present rows).2 wanted=_
  exact marked_tower_refined_complete_prefix_ENTIRE_scaled_cold_lookup child bound present rows c
    ((Factorial c / markedTowerLevelLiteralCounterFactor rows)*
      markedTowerLevelLiteralWordLabelProduct mu chi (bound-mu-chi-bitValue present) present rows)
    length positive wanted

end RefinedCachedExecution
/-- Ordered cache threading preserves a complete table observation even when
individual calls return different row orders or signed duplicate entries. -/
theorem marked_tower_refined_state_flatMap_ENTIRE_observation
    {A : Type u} {K : Type v} {Cache : Type w}
    (models : Cache → Prop) (visit : A → Cache → FiniteWeightedTable K × Cache)
    (reference : A → FiniteWeightedTable K) (observe : K → Int) (xs : List A)
    (correct : ∀ a ∈ xs,∀ cache,models cache →
      weightedTableObservation (visit a cache).1 observe=weightedTableObservation (reference a) observe ∧
      models (visit a cache).2)
    (cache : Cache) (valid : models cache) :
    weightedTableObservation (markedTowerLevelStateFlatMap visit xs cache).1 observe=
      weightedTableObservation (xs.flatMap reference) observe ∧
    models (markedTowerLevelStateFlatMap visit xs cache).2 := by
  induction xs generalizing cache with
  | nil => exact ⟨rfl,valid⟩
  | cons a rest ih =>
    have first := correct a List.mem_cons_self cache valid
    have later := ih (fun b member => correct b (List.mem_cons_of_mem a member)) _ first.2
    refine ⟨?_,later.2⟩
    change weightedTableObservation ((visit a cache).1++_) observe=_
    rw [List.flatMap_cons,weighted_table_observation_append,weighted_table_observation_append,first.1,later.1]

noncomputable def markedTowerRefinedCachedStratum {Cache : Type w}
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerRefinedMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache →
      FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey × Cache)
    (size mu chi : Nat) (present : Bool) (c : Nat) (cache : Cache) :
    FiniteWeightedTable MarkedTowerRefinedLevelRawKey × Cache :=
  let run := markedTowerRefinedCachedTmp slotQuery assemblyQuery size mu chi present c cache
  (markedTowerRawQuotientTable (Factorial c) run.1,run.2)

noncomputable def markedTowerRefinedCachedMiss {Cache : Type w}
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerRefinedMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache →
      FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey × Cache)
    (size mu chi : Nat) (present : Bool) (cache : Cache) :
    FiniteWeightedTable MarkedTowerRefinedLevelRawKey × Cache :=
  if mu+chi+bitValue present≤size then
    let run := markedTowerLevelStateFlatMap (fun c : Fin (size+1) =>
      markedTowerRefinedCachedStratum slotQuery assemblyQuery size mu chi present c.val)
      (finListing (size+1)).elements cache
    (weightedTableCompact run.1,run.2)
  else ([],cache)

section RefinedCachedMissExecution
variable {Cache : Type w}
    (child : Nat → Nat → Nat → Bool → FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (size : Nat) (models : Cache → Prop)
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerRefinedMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache →
      FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey × Cache)
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<size →
      ∀ cache,models cache →
        (∀ observe,weightedTableObservation (slotQuery signature cache).1 observe=
          weightedTableObservation (markedTowerRefinedRecursiveMappedSlot child signature) observe) ∧
        ((slotQuery signature cache).1=[] ↔ markedTowerRefinedRecursiveMappedSlot child signature=[]) ∧
        models (slotQuery signature cache).2)
    (assemblyCorrect : ∀ rows size present cache,models cache →
      (∀ observe,weightedTableObservation (assemblyQuery rows size present cache).1 observe=
        weightedTableObservation (markedTowerRefinedAssemblyNativeRawTable rows.length size
          (markedTowerLevelLiteralMaskPair rows).1 present) observe) ∧
      models (assemblyQuery rows size present cache).2)
include slotCorrect assemblyCorrect in
/-- All cone strata and the actual coalesced J! quotient preserve the complete
cold result while retaining every child/assembly cache update in source order. -/
theorem marked_tower_refined_cached_miss_ENTIRE_cold_lookup
    (mu chi : Nat) (present : Bool) (cache : Cache) (valid : models cache)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    weightedTableLookup (markedTowerRefinedCachedMiss slotQuery assemblyQuery size mu chi present cache).1 wanted=
      weightedTableLookup (markedTowerRefinedPrunedColdMiss child size mu chi present) wanted ∧
    models (markedTowerRefinedCachedMiss slotQuery assemblyQuery size mu chi present cache).2 := by
  unfold markedTowerRefinedCachedMiss markedTowerRefinedPrunedColdMiss
  split
  · have strata : ∀ c : Fin (size+1),c ∈ (finListing (size+1)).elements → ∀ current,models current →
        weightedTableLookup (markedTowerRefinedCachedStratum slotQuery assemblyQuery size mu chi present c.val current).1 wanted=
          weightedTableLookup (markedTowerRawQuotientTable (Factorial c.val)
            (markedTowerRefinedPrunedColdTmp child size mu chi present c.val)) wanted ∧
        models (markedTowerRefinedCachedStratum slotQuery assemblyQuery size mu chi present c.val current).2 := by
      intro c _ current correct
      have tmp := marked_tower_refined_cached_tmp_ENTIRE_cold_lookup child size models slotQuery assemblyQuery
        slotCorrect assemblyCorrect mu chi present c.val current correct wanted
      refine ⟨?_,tmp.2⟩
      have firstUnique : ((markedTowerRefinedCachedTmp slotQuery assemblyQuery size mu chi present c.val current).1.map Prod.fst).Nodup :=
        marked_tower_source_table_compact_ENTIRE_unique _
      have secondUnique : ((markedTowerRefinedPrunedColdTmp child size mu chi present c.val).map Prod.fst).Nodup :=
        marked_tower_source_table_compact_ENTIRE_unique _
      change weightedTableLookup (markedTowerRawQuotientTable (Factorial c.val)
        (markedTowerRefinedCachedTmp slotQuery assemblyQuery size mu chi present c.val current).1) wanted=_
      rw [marked_tower_raw_quotient_table_ENTIRE_lookup _ _ firstUnique,
        marked_tower_raw_quotient_table_ENTIRE_lookup _ _ secondUnique,tmp.1]
    have run := marked_tower_refined_state_flatMap_ENTIRE_observation models
      (fun c : Fin (size+1) => markedTowerRefinedCachedStratum slotQuery assemblyQuery size mu chi present c.val)
      (fun c : Fin (size+1) => markedTowerRawQuotientTable (Factorial c.val)
        (markedTowerRefinedPrunedColdTmp child size mu chi present c.val))
      (fun key : MarkedTowerRefinedLevelRawKey => @ite Int (key=wanted) (Classical.propDecidable (key=wanted)) 1 0)
      (finListing (size+1)).elements
      (by intro c member current correct; simpa only [weightedTableLookup] using strata c member current correct) cache valid
    refine ⟨?_,run.2⟩
    rw [weighted_table_compact_lookup,weighted_table_compact_lookup]
    simpa only [weightedTableLookup] using run.1
  · exact ⟨rfl,valid⟩

end RefinedCachedMissExecution

/-- Unique nonzero rows are determined, including their entire signed weights,
by all keyed coefficients. No positivity or bounded key type is assumed. -/
theorem marked_tower_refined_table_ENTIRE_nonzero_support {K : Type u} [DecidableEq K]
    (table : FiniteWeightedTable K) (unique : (table.map Prod.fst).Nodup)
    (nonzero : ∀ entry∈table,entry.2≠0) (key : K) :
    key∈table.map Prod.fst ↔ weightedTableLookup table key≠0 := by
  constructor
  · intro member
    obtain ⟨entry,inside,same⟩ := List.mem_map.mp member
    rw [←same,marked_tower_source_table_ENTIRE_entry_lookup table unique entry inside]
    exact nonzero entry inside
  · intro different
    by_cases member : key∈table.map Prod.fst
    · exact member
    · exact False.elim (different (marked_tower_source_table_ENTIRE_absent_lookup table key member))

theorem marked_tower_refined_table_ENTIRE_normalized_permutation {K : Type u} [DecidableEq K]
    (first second : FiniteWeightedTable K)
    (firstUnique : (first.map Prod.fst).Nodup) (secondUnique : (second.map Prod.fst).Nodup)
    (firstNonzero : ∀ entry∈first,entry.2≠0) (secondNonzero : ∀ entry∈second,entry.2≠0)
    (same : ∀ key,weightedTableLookup first key=weightedTableLookup second key) : first.Perm second := by
  apply marked_tower_source_table_ENTIRE_key_lookup_permutation first second firstUnique secondUnique
  · intro key
    rw [marked_tower_refined_table_ENTIRE_nonzero_support first firstUnique firstNonzero,
      marked_tower_refined_table_ENTIRE_nonzero_support second secondUnique secondNonzero,same]
  · exact same

theorem marked_tower_refined_pruned_cold_value_ENTIRE_invalid
    (size mu chi : Nat) (present : Bool) (invalid : ¬mu+chi+bitValue present≤size) :
    markedTowerRefinedPrunedColdValue size mu chi present=[] := by
  unfold markedTowerRefinedPrunedColdValue
  rw [markedTowerRefinedPrunedColdRecursive,markedTowerRefinedPrunedColdMiss,ite_eq_right invalid]

def MarkedTowerRefinedLevelTableCorrect (key : MarkedTowerLevelRawCacheKey)
    (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey) : Prop :=
  table.Perm (markedTowerRefinedPrunedColdValue key.1 key.2.1 key.2.2.1 key.2.2.2)

def MarkedTowerRefinedMappedTableCorrect (signature : LevelSlotSignature)
    (table : FiniteWeightedTable MarkedTowerRefinedMappedSlotKey) : Prop :=
  table.Perm (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature)

structure MarkedTowerRefinedLevelCache where
  dlevelG : List (MarkedTowerLevelRawCacheKey × FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
  mapped : List (LevelSlotSignature × FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)
  assembly : MarkedTowerRefinedAssemblyCache

def MarkedTowerRefinedLevelCacheModels (cache : MarkedTowerRefinedLevelCache) : Prop :=
  MarkedTowerSourceMemoModels MarkedTowerRefinedLevelTableCorrect cache.dlevelG ∧
  MarkedTowerSourceMemoModels MarkedTowerRefinedMappedTableCorrect cache.mapped ∧
  MarkedTowerRefinedAssemblyCacheModels cache.assembly

abbrev MarkedTowerRefinedLevelCachedQuery :=
  Nat → Nat → Nat → Bool → MarkedTowerRefinedLevelCache →
    FiniteWeightedTable MarkedTowerRefinedLevelRawKey × MarkedTowerRefinedLevelCache

/-- An actual mapped-slot hit skips the recursive child call. Its miss performs
that call first, constructs all own-bit rows and stores the mapped result. -/
noncomputable def markedTowerRefinedMappedCached
    (childQuery : MarkedTowerRefinedLevelCachedQuery) (signature : LevelSlotSignature)
    (cache : MarkedTowerRefinedLevelCache) :
    FiniteWeightedTable MarkedTowerRefinedMappedSlotKey × MarkedTowerRefinedLevelCache :=
  match markedTowerSourceMemoFind signature cache.mapped with
  | some table => (table,cache)
  | none =>
    let run := childQuery (signature.size-1) (levelSlotRecursiveMarkBudget signature)
      (levelSlotRecursiveChildBudget signature) signature.absorbed cache
    let table := markedTowerRefinedMappedSlotRun signature.rootColor run.1
    (table,{run.2 with mapped := markedTowerSourceMemoStore signature table run.2.mapped})

noncomputable def markedTowerRefinedLevelAssemblyCached
    (rows : List LevelSlotSignature) (size : Nat) (present : Bool)
    (cache : MarkedTowerRefinedLevelCache) :
    FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey × MarkedTowerRefinedLevelCache :=
  let run := markedTowerRefinedAssemblyRawCached (fun _ => none)
    (rows.length,size,(markedTowerLevelLiteralMaskPair rows).1,present) cache.assembly
  (run.1,{cache with assembly := run.2})

/-- Fuel only bounds genuinely smaller child misses. Hits return the literal
stored table; the parent is inserted after the whole source miss finishes. -/
noncomputable def markedTowerRefinedLevelCachedFuel : Nat → MarkedTowerRefinedLevelCachedQuery
  | 0,size,mu,chi,present,cache =>
      ((markedTowerSourceMemoFind (size,mu,chi,present) cache.dlevelG).getD [],cache)
  | fuel+1,size,mu,chi,present,cache =>
      match markedTowerSourceMemoFind (size,mu,chi,present) cache.dlevelG with
      | some table => (table,cache)
      | none =>
        let run := markedTowerRefinedCachedMiss
          (markedTowerRefinedMappedCached (markedTowerRefinedLevelCachedFuel fuel))
          markedTowerRefinedLevelAssemblyCached size mu chi present cache
        (run.1,{run.2 with dlevelG := markedTowerSourceMemoStore (size,mu,chi,present) run.1 run.2.dlevelG})

noncomputable def markedTowerRefinedLevelCachedSource (size mu chi : Nat) (present : Bool) :
    MarkedTowerRefinedLevelCache → FiniteWeightedTable MarkedTowerRefinedLevelRawKey × MarkedTowerRefinedLevelCache :=
  markedTowerRefinedLevelCachedFuel (size+1) size mu chi present

theorem marked_tower_refined_mapped_cached_ENTIRE_dictionary
    (bound : Nat) (childQuery : MarkedTowerRefinedLevelCachedQuery)
    (childCorrect : ∀ size,size<bound → ∀ mu chi present cache,MarkedTowerRefinedLevelCacheModels cache →
      MarkedTowerRefinedLevelTableCorrect (size,mu,chi,present) (childQuery size mu chi present cache).1 ∧
      MarkedTowerRefinedLevelCacheModels (childQuery size mu chi present cache).2)
    (signature : LevelSlotSignature) (smaller : signature.size-1<bound)
    (cache : MarkedTowerRefinedLevelCache) (valid : MarkedTowerRefinedLevelCacheModels cache) :
    MarkedTowerRefinedMappedTableCorrect signature (markedTowerRefinedMappedCached childQuery signature cache).1 ∧
    MarkedTowerRefinedLevelCacheModels (markedTowerRefinedMappedCached childQuery signature cache).2 := by
  cases found : markedTowerSourceMemoFind signature cache.mapped with
  | some table =>
    simp only [markedTowerRefinedMappedCached,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid.2.1 table found,valid⟩
  | none =>
    have child := childCorrect (signature.size-1) smaller (levelSlotRecursiveMarkBudget signature)
      (levelSlotRecursiveChildBudget signature) signature.absorbed cache valid
    have correct : MarkedTowerRefinedMappedTableCorrect signature
        (markedTowerRefinedMappedSlotRun signature.rootColor
          (childQuery (signature.size-1) (levelSlotRecursiveMarkBudget signature)
            (levelSlotRecursiveChildBudget signature) signature.absorbed cache).1) :=
      marked_tower_source_table_coalesce_ENTIRE_permutation _ _ (child.1.flatMap_right _)
    simp only [markedTowerRefinedMappedCached,found]
    exact ⟨correct,child.2.1,marked_tower_source_memo_ENTIRE_store _ _ _ _ child.2.2.1 correct,child.2.2.2⟩

theorem marked_tower_refined_level_assembly_cached_ENTIRE_dictionary
    (rows : List LevelSlotSignature) (size : Nat) (present : Bool)
    (cache : MarkedTowerRefinedLevelCache) (valid : MarkedTowerRefinedLevelCacheModels cache) :
    (∀ observe,weightedTableObservation (markedTowerRefinedLevelAssemblyCached rows size present cache).1 observe=
      weightedTableObservation (markedTowerRefinedAssemblyNativeRawTable rows.length size
        (markedTowerLevelLiteralMaskPair rows).1 present) observe) ∧
    MarkedTowerRefinedLevelCacheModels (markedTowerRefinedLevelAssemblyCached rows size present cache).2 := by
  have run := marked_tower_refined_assembly_raw_cached_ENTIRE_dictionary (fun _ => none)
    (by intro _ _ absent; cases absent) (rows.length,size,(markedTowerLevelLiteralMaskPair rows).1,present)
    cache.assembly valid.2.2
  exact ⟨run.1,valid.1,valid.2.1,run.2⟩

theorem marked_tower_refined_mapped_dictionary_ENTIRE_callback
    (signature : LevelSlotSignature) (table : FiniteWeightedTable MarkedTowerRefinedMappedSlotKey)
    (correct : MarkedTowerRefinedMappedTableCorrect signature table) :
    (∀ observe,weightedTableObservation table observe=
      weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature) observe) ∧
    (table=[] ↔ markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) := by
  refine ⟨marked_tower_source_table_ENTIRE_permutation_observation _ _ correct,?_⟩
  have lengths := correct.length_eq
  constructor <;> intro empty
  · apply List.length_eq_zero_iff.mp
    rw [←lengths,empty]; rfl
  · apply List.length_eq_zero_iff.mp
    rw [lengths,empty]; rfl

/-- The all-cone stateful miss is the entire original recursive dictionary,
including invalid empty inputs, rather than a conditional one-stratum helper. -/
theorem marked_tower_refined_cached_miss_ENTIRE_original_dictionary
    {Cache : Type w} (size : Nat) (models : Cache → Prop)
    (slotQuery : LevelSlotSignature → Cache → FiniteWeightedTable MarkedTowerRefinedMappedSlotKey × Cache)
    (assemblyQuery : List LevelSlotSignature → Nat → Bool → Cache →
      FiniteWeightedTable MarkedTowerRefinedAssemblyRawKey × Cache)
    (slotCorrect : ∀ signature,0<signature.size → signature.size-1<size → ∀ cache,models cache →
      (∀ observe,weightedTableObservation (slotQuery signature cache).1 observe=
        weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature) observe) ∧
      ((slotQuery signature cache).1=[] ↔ markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧
      models (slotQuery signature cache).2)
    (assemblyCorrect : ∀ rows size present cache,models cache →
      (∀ observe,weightedTableObservation (assemblyQuery rows size present cache).1 observe=
        weightedTableObservation (markedTowerRefinedAssemblyNativeRawTable rows.length size
          (markedTowerLevelLiteralMaskPair rows).1 present) observe) ∧ models (assemblyQuery rows size present cache).2)
    (mu chi : Nat) (present : Bool) (cache : Cache) (valid : models cache) :
    MarkedTowerRefinedLevelTableCorrect (size,mu,chi,present)
      (markedTowerRefinedCachedMiss slotQuery assemblyQuery size mu chi present cache).1 ∧
    models (markedTowerRefinedCachedMiss slotQuery assemblyQuery size mu chi present cache).2 := by
  have execution := marked_tower_refined_cached_miss_ENTIRE_cold_lookup markedTowerRefinedPrunedColdValue
    size models slotQuery assemblyQuery slotCorrect assemblyCorrect mu chi present cache valid
  refine ⟨?_,(execution (0,false,[],0,[])).2⟩
  have lookup : ∀ wanted,weightedTableLookup
      (markedTowerRefinedCachedMiss slotQuery assemblyQuery size mu chi present cache).1 wanted=
      weightedTableLookup (markedTowerRefinedPrunedColdValue size mu chi present) wanted := by
    intro wanted
    rw [(execution wanted).1]
    by_cases guard : mu+chi+bitValue present≤size
    · rw [marked_tower_refined_pruned_cold_miss_ENTIRE_literal]
      have fresh := marked_tower_refined_literal_cold_miss_ENTIRE_numeric_coefficient
        markedTowerRefinedPrunedColdValue size mu chi present guard
        (by intro bound smaller m x returned valid key
            exact marked_tower_refined_pruned_cold_recursive_ENTIRE_original_coefficient
              (bound+1) bound m x returned (Nat.lt_succ_self bound) valid key) wanted
      exact fresh.trans (marked_tower_refined_pruned_cold_recursive_ENTIRE_original_coefficient
        (size+1) size mu chi present (Nat.lt_succ_self size) guard wanted).symm
    · rw [markedTowerRefinedPrunedColdMiss,ite_eq_right guard,
        marked_tower_refined_pruned_cold_value_ENTIRE_invalid size mu chi present guard]
  have stored := marked_tower_refined_pruned_cold_recursive_ENTIRE_storage (size+1) size mu chi present
  have output :
      (((markedTowerRefinedCachedMiss slotQuery assemblyQuery size mu chi present cache).1).map Prod.fst).Nodup ∧
      ∀ entry∈(markedTowerRefinedCachedMiss slotQuery assemblyQuery size mu chi present cache).1,entry.2≠0 := by
    unfold markedTowerRefinedCachedMiss
    split
    · exact ⟨marked_tower_source_table_compact_ENTIRE_unique _,
        marked_tower_source_table_remove_zeros_ENTIRE_nonzero _⟩
    · exact ⟨List.nodup_nil,by intro _ member; cases member⟩
  exact marked_tower_refined_table_ENTIRE_normalized_permutation _ _ output.1 stored.1 output.2 stored.2 lookup

/-- All orders: the actual shared-cache child recursion discharges its own
smaller dictionaries. No child, assembly or whole-graph oracle is supplied. -/
theorem marked_tower_refined_level_cached_fuel_ENTIRE_dictionary
    (fuel size mu chi : Nat) (present : Bool) (enough : size<fuel)
    (cache : MarkedTowerRefinedLevelCache) (valid : MarkedTowerRefinedLevelCacheModels cache) :
    MarkedTowerRefinedLevelTableCorrect (size,mu,chi,present)
      (markedTowerRefinedLevelCachedFuel fuel size mu chi present cache).1 ∧
    MarkedTowerRefinedLevelCacheModels (markedTowerRefinedLevelCachedFuel fuel size mu chi present cache).2 := by
  induction fuel generalizing size mu chi present cache with
  | zero => omega
  | succ fuel ih =>
    cases found : markedTowerSourceMemoFind (size,mu,chi,present) cache.dlevelG with
    | some table =>
      simp only [markedTowerRefinedLevelCachedFuel,found]
      exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid.1 table found,valid⟩
    | none =>
      have smaller : ∀ child,child<size → ∀ m x returned current,MarkedTowerRefinedLevelCacheModels current →
          MarkedTowerRefinedLevelTableCorrect (child,m,x,returned)
            (markedTowerRefinedLevelCachedFuel fuel child m x returned current).1 ∧
          MarkedTowerRefinedLevelCacheModels (markedTowerRefinedLevelCachedFuel fuel child m x returned current).2 := by
        intro child small m x returned current models
        exact ih child m x returned (by omega) current models
      have slots : ∀ signature,0<signature.size → signature.size-1<size → ∀ current,
          MarkedTowerRefinedLevelCacheModels current →
          (∀ observe,weightedTableObservation
            (markedTowerRefinedMappedCached (markedTowerRefinedLevelCachedFuel fuel) signature current).1 observe=
            weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature) observe) ∧
          ((markedTowerRefinedMappedCached (markedTowerRefinedLevelCachedFuel fuel) signature current).1=[] ↔
            markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧
          MarkedTowerRefinedLevelCacheModels
            (markedTowerRefinedMappedCached (markedTowerRefinedLevelCachedFuel fuel) signature current).2 := by
        intro signature _ small current models
        have run := marked_tower_refined_mapped_cached_ENTIRE_dictionary size
          (markedTowerRefinedLevelCachedFuel fuel) smaller signature small current models
        have callback := marked_tower_refined_mapped_dictionary_ENTIRE_callback signature _ run.1
        exact ⟨callback.1,callback.2,run.2⟩
      have miss := marked_tower_refined_cached_miss_ENTIRE_original_dictionary size MarkedTowerRefinedLevelCacheModels
        (markedTowerRefinedMappedCached (markedTowerRefinedLevelCachedFuel fuel)) markedTowerRefinedLevelAssemblyCached
        slots marked_tower_refined_level_assembly_cached_ENTIRE_dictionary mu chi present cache valid
      simp only [markedTowerRefinedLevelCachedFuel,found]
      exact ⟨miss.1,marked_tower_source_memo_ENTIRE_store _ _ _ _ miss.2.1 miss.1,miss.2.2⟩

theorem marked_tower_refined_level_cached_source_ENTIRE_dictionary
    (size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedLevelCache)
    (valid : MarkedTowerRefinedLevelCacheModels cache) :
    MarkedTowerRefinedLevelTableCorrect (size,mu,chi,present)
      (markedTowerRefinedLevelCachedSource size mu chi present cache).1 ∧
    MarkedTowerRefinedLevelCacheModels (markedTowerRefinedLevelCachedSource size mu chi present cache).2 :=
  marked_tower_refined_level_cached_fuel_ENTIRE_dictionary (size+1) size mu chi present
    (Nat.lt_succ_self size) cache valid

/-- Literal hits bypass every recursive and assembly call at any fuel. -/
theorem marked_tower_refined_level_cached_fuel_ENTIRE_hit
    (fuel size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedLevelCache)
    (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey)
    (found : markedTowerSourceMemoFind (size,mu,chi,present) cache.dlevelG=some table) :
    markedTowerRefinedLevelCachedFuel fuel size mu chi present cache=(table,cache) := by
  cases fuel <;> simp only [markedTowerRefinedLevelCachedFuel,found,Option.getD_some]

theorem marked_tower_refined_level_cached_source_ENTIRE_miss
    (size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedLevelCache)
    (absent : markedTowerSourceMemoFind (size,mu,chi,present) cache.dlevelG=none) :
    markedTowerRefinedLevelCachedSource size mu chi present cache=
      let run := markedTowerRefinedCachedMiss
        (markedTowerRefinedMappedCached (markedTowerRefinedLevelCachedFuel size))
        markedTowerRefinedLevelAssemblyCached size mu chi present cache
      (run.1,{run.2 with dlevelG := markedTowerSourceMemoStore (size,mu,chi,present) run.1 run.2.dlevelG}) := by
  simp only [markedTowerRefinedLevelCachedSource,markedTowerRefinedLevelCachedFuel,absent]

theorem marked_tower_refined_level_cached_source_ENTIRE_parent_present
    (size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedLevelCache) :
    markedTowerSourceMemoFind (size,mu,chi,present)
      (markedTowerRefinedLevelCachedSource size mu chi present cache).2.dlevelG=
      some (markedTowerRefinedLevelCachedSource size mu chi present cache).1 := by
  cases found : markedTowerSourceMemoFind (size,mu,chi,present) cache.dlevelG with
  | some table =>
    rw [show markedTowerRefinedLevelCachedSource size mu chi present cache=(table,cache) from
      marked_tower_refined_level_cached_fuel_ENTIRE_hit (size+1) size mu chi present cache table found]
    exact found
  | none =>
    rw [marked_tower_refined_level_cached_source_ENTIRE_miss size mu chi present cache found]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_refined_level_cached_source_ENTIRE_repeat
    (size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedLevelCache) :
    let first := markedTowerRefinedLevelCachedSource size mu chi present cache
    markedTowerRefinedLevelCachedSource size mu chi present first.2=(first.1,first.2) :=
  marked_tower_refined_level_cached_fuel_ENTIRE_hit (size+1) size mu chi present _ _
    (marked_tower_refined_level_cached_source_ENTIRE_parent_present size mu chi present cache)

/-- Invalid misses store the literal empty table without any child, mapped-slot
or assembly call, retaining all other namespaces exactly. -/
theorem marked_tower_refined_level_cached_source_ENTIRE_invalid_miss
    (size mu chi : Nat) (present : Bool) (cache : MarkedTowerRefinedLevelCache)
    (absent : markedTowerSourceMemoFind (size,mu,chi,present) cache.dlevelG=none)
    (invalid : ¬mu+chi+bitValue present≤size) :
    markedTowerRefinedLevelCachedSource size mu chi present cache=
      ([],{cache with dlevelG := markedTowerSourceMemoStore (size,mu,chi,present) [] cache.dlevelG}) := by
  rw [marked_tower_refined_level_cached_source_ENTIRE_miss size mu chi present cache absent]
  simp only [markedTowerRefinedCachedMiss,ite_eq_right invalid]

theorem marked_tower_refined_mapped_cached_ENTIRE_parent_present
    (child : MarkedTowerRefinedLevelCachedQuery) (signature : LevelSlotSignature)
    (cache : MarkedTowerRefinedLevelCache) :
    markedTowerSourceMemoFind signature (markedTowerRefinedMappedCached child signature cache).2.mapped=
      some (markedTowerRefinedMappedCached child signature cache).1 := by
  cases found : markedTowerSourceMemoFind signature cache.mapped with
  | some table => simp only [markedTowerRefinedMappedCached,found]
  | none =>
    simp only [markedTowerRefinedMappedCached,found]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_refined_mapped_cached_ENTIRE_repeat
    (child : MarkedTowerRefinedLevelCachedQuery) (signature : LevelSlotSignature)
    (cache : MarkedTowerRefinedLevelCache) :
    let first := markedTowerRefinedMappedCached child signature cache
    markedTowerRefinedMappedCached child signature first.2=(first.1,first.2) := by
  dsimp only
  rw [markedTowerRefinedMappedCached,marked_tower_refined_mapped_cached_ENTIRE_parent_present]

/-- Every valid smaller child needed by this parent is proved by the actual
fuelled recursive cache execution, including invalid smaller numeric budgets. -/
theorem marked_tower_refined_level_recursive_slots_ENTIRE_dictionary
    (fuel bound : Nat) (enough : bound≤fuel) (signature : LevelSlotSignature)
    (_positive : 0<signature.size) (smaller : signature.size-1<bound)
    (cache : MarkedTowerRefinedLevelCache) (valid : MarkedTowerRefinedLevelCacheModels cache) :
    (∀ observe,weightedTableObservation
      (markedTowerRefinedMappedCached (markedTowerRefinedLevelCachedFuel fuel) signature cache).1 observe=
      weightedTableObservation (markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature) observe) ∧
    ((markedTowerRefinedMappedCached (markedTowerRefinedLevelCachedFuel fuel) signature cache).1=[] ↔
      markedTowerRefinedRecursiveMappedSlot markedTowerRefinedPrunedColdValue signature=[]) ∧
    MarkedTowerRefinedLevelCacheModels
      (markedTowerRefinedMappedCached (markedTowerRefinedLevelCachedFuel fuel) signature cache).2 := by
  have children : ∀ size,size<bound → ∀ mu chi present current,MarkedTowerRefinedLevelCacheModels current →
      MarkedTowerRefinedLevelTableCorrect (size,mu,chi,present)
        (markedTowerRefinedLevelCachedFuel fuel size mu chi present current).1 ∧
      MarkedTowerRefinedLevelCacheModels (markedTowerRefinedLevelCachedFuel fuel size mu chi present current).2 := by
    intro size small mu chi present current models
    exact marked_tower_refined_level_cached_fuel_ENTIRE_dictionary fuel size mu chi present (by omega) current models
  have run := marked_tower_refined_mapped_cached_ENTIRE_dictionary bound (markedTowerRefinedLevelCachedFuel fuel)
    children signature smaller cache valid
  have callback := marked_tower_refined_mapped_dictionary_ENTIRE_callback signature _ run.1
  exact ⟨callback.1,callback.2,run.2⟩

/-- The executed tmp is the ENTIRE original physical numerator. The source's
nonnegative/exact-divmod assertions hold before ANY natural clipping or quotient,
with every cache model retained and no child/assembly oracle. -/
theorem marked_tower_refined_level_cached_tmp_ENTIRE_physical_numerator
    {V : Type u} {h : V} (listing : FiniteListing V) {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) (fuel : Nat)
    (enough : listing.elements.length-1≤fuel) (c : Nat)
    (cache : MarkedTowerRefinedLevelCache) (valid : MarkedTowerRefinedLevelCacheModels cache)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    let run := markedTowerRefinedCachedTmp
      (markedTowerRefinedMappedCached (markedTowerRefinedLevelCachedFuel fuel)) markedTowerRefinedLevelAssemblyCached
      (listing.elements.length-1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome c cache
    weightedTableLookup run.1 wanted=(markedTowerRefinedSortedPhysicalNumerator (c:=c) listing colors wanted : Int) ∧
      0≤weightedTableLookup run.1 wanted ∧
      (weightedTableLookup run.1 wanted).toNat % Factorial c=0 ∧
      MarkedTowerRefinedLevelCacheModels run.2 := by
  have executed := marked_tower_refined_cached_tmp_ENTIRE_cold_lookup markedTowerRefinedPrunedColdValue
    (listing.elements.length-1) MarkedTowerRefinedLevelCacheModels
    (markedTowerRefinedMappedCached (markedTowerRefinedLevelCachedFuel fuel)) markedTowerRefinedLevelAssemblyCached
    (marked_tower_refined_level_recursive_slots_ENTIRE_dictionary fuel (listing.elements.length-1) enough)
    marked_tower_refined_level_assembly_cached_ENTIRE_dictionary
    (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome c cache valid wanted
  have physical := marked_tower_refined_literal_cold_tmp_ENTIRE_original_numerator listing colors
    markedTowerRefinedPrunedColdValue
    (by intro bound smaller m x returned guard key
        exact marked_tower_refined_pruned_cold_recursive_ENTIRE_original_coefficient
          (bound+1) bound m x returned (Nat.lt_succ_self bound) guard key) c wanted
  have same := executed.1.trans ((congrArg (fun table => weightedTableLookup table wanted)
    (marked_tower_refined_pruned_cold_tmp_ENTIRE_literal markedTowerRefinedPrunedColdValue
      (listing.elements.length-1) (selectionSize listing.elements marks)
      (selectionSize listing.elements children) ret.isSome c)).trans physical)
  dsimp only
  refine ⟨same,?_,?_,executed.2⟩
  · rw [same]; exact Int.natCast_nonneg _
  · rw [same,Int.toNat_natCast]
    exact (marked_tower_refined_sorted_ENTIRE_original_graph_divmod (c:=c) listing colors wanted).2

/-- All physical labels and EVERY original refined graph fiber, from the actual
recursive dlevelG/mapped/dasm/dptree execution on any correctly modeled warm cache. -/
theorem marked_tower_refined_level_cached_source_ENTIRE_physical_graph_count
    {V : Type u} {h : V} (listing : FiniteListing V) {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret)
    (cache : MarkedTowerRefinedLevelCache) (valid : MarkedTowerRefinedLevelCacheModels cache)
    (wanted : MarkedTowerRefinedLevelRawKey) :
    let run := markedTowerRefinedLevelCachedSource (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome cache
    weightedTableLookup run.1 wanted=
      (finiteCardinality ⟨subtypeListing
        (levelMarkedFlatGraphListing listing h (fun a => marks a ∨ children a) ret)
        (fun graph => markedTowerOriginalRefinedLevelRawKey listing marks children ret graph=wanted)⟩ : Int) ∧
      MarkedTowerRefinedLevelCacheModels run.2 := by
  have run := marked_tower_refined_level_cached_source_ENTIRE_dictionary (listing.elements.length-1)
    (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome cache valid
  refine ⟨?_,run.2⟩
  have lookup : weightedTableLookup
      (markedTowerRefinedLevelCachedSource (listing.elements.length-1) (selectionSize listing.elements marks)
        (selectionSize listing.elements children) ret.isSome cache).1 wanted=
      weightedTableLookup (markedTowerRefinedPrunedColdValue (listing.elements.length-1)
        (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome) wanted := by
    unfold weightedTableLookup
    exact marked_tower_source_table_ENTIRE_permutation_observation _ _ run.1 _
  exact lookup.trans (marked_tower_refined_pruned_cold_value_ENTIRE_physical_graph_count listing colors wanted)

def markedTowerRefinedLevelColdCache : MarkedTowerRefinedLevelCache :=
  ⟨[],[],markedTowerRefinedAssemblyColdCache⟩

theorem marked_tower_refined_level_ENTIRE_cold_models :
    MarkedTowerRefinedLevelCacheModels markedTowerRefinedLevelColdCache :=
  ⟨marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _,
    marked_tower_refined_assembly_ENTIRE_cold_models⟩

theorem marked_tower_refined_level_cached_source_ENTIRE_cold_graph_count
    {V : Type u} {h : V} (listing : FiniteListing V) {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) (wanted : MarkedTowerRefinedLevelRawKey) :
    let run := markedTowerRefinedLevelCachedSource (listing.elements.length-1)
      (selectionSize listing.elements marks) (selectionSize listing.elements children) ret.isSome markedTowerRefinedLevelColdCache
    weightedTableLookup run.1 wanted=
      (finiteCardinality ⟨subtypeListing
        (levelMarkedFlatGraphListing listing h (fun a => marks a ∨ children a) ret)
        (fun graph => markedTowerOriginalRefinedLevelRawKey listing marks children ret graph=wanted)⟩ : Int) ∧
      MarkedTowerRefinedLevelCacheModels run.2 :=
  marked_tower_refined_level_cached_source_ENTIRE_physical_graph_count listing colors
    markedTowerRefinedLevelColdCache marked_tower_refined_level_ENTIRE_cold_models wanted

/-- The runtime payload is a positive, unique-key dictionary with EVERY original
coefficient; temporary signed rows are never mistaken for a final count. -/
theorem marked_tower_refined_level_cached_source_ENTIRE_payload
    (size mu chi : Nat) (present : Bool) (guard : mu+chi+bitValue present≤size)
    (cache : MarkedTowerRefinedLevelCache) (valid : MarkedTowerRefinedLevelCacheModels cache) :
    let run := markedTowerRefinedLevelCachedSource size mu chi present cache
    (∀ entry∈run.1,0<entry.2) ∧ (run.1.map Prod.fst).Nodup ∧
      (∀ key,weightedTableLookup run.1 key=
        weightedTableLookup (markedTowerRefinedNumericOriginalStock size mu chi present) key) ∧
      MarkedTowerRefinedLevelCacheModels run.2 := by
  have runtime := marked_tower_refined_level_cached_source_ENTIRE_dictionary size mu chi present cache valid
  have cold := marked_tower_refined_pruned_cold_value_ENTIRE_dictionary size mu chi present guard
  refine ⟨?_,(runtime.1.map Prod.fst).nodup_iff.mpr cold.2.1,?_,runtime.2⟩
  · intro entry member
    exact cold.1 entry (runtime.1.mem_iff.mp member)
  · intro key
    have same : weightedTableLookup (markedTowerRefinedLevelCachedSource size mu chi present cache).1 key=
        weightedTableLookup (markedTowerRefinedPrunedColdValue size mu chi present) key := by
      unfold weightedTableLookup
      exact marked_tower_source_table_ENTIRE_permutation_observation _ _ runtime.1 _
    exact same.trans (cold.2.2 key)

/-- Correct warm states and the cold start produce the same complete key/weight
stock. Their actual insertion orders and cache contents remain explicit. -/
theorem marked_tower_refined_level_cached_source_ENTIRE_cache_independence
    (size mu chi : Nat) (present : Bool)
    (first second : MarkedTowerRefinedLevelCache)
    (firstModels : MarkedTowerRefinedLevelCacheModels first)
    (secondModels : MarkedTowerRefinedLevelCacheModels second) :
    (markedTowerRefinedLevelCachedSource size mu chi present first).1.Perm
      (markedTowerRefinedLevelCachedSource size mu chi present second).1 :=
  (marked_tower_refined_level_cached_source_ENTIRE_dictionary size mu chi present first firstModels).1.trans
    (marked_tower_refined_level_cached_source_ENTIRE_dictionary size mu chi present second secondModels).1.symm

end ReducibleFlow.Formal


/-! Full refined R/M orbit consumers and their actual shared-level caches. -/

namespace ReducibleFlow.Formal
open Classical
universe u v

abbrev MarkedTowerRefinedMOrbitKey := Nat × List (Nat×Bool) × List (Nat×Bool)
abbrev MarkedTowerRefinedROrbitKey := List Nat × List Nat
abbrev MarkedTowerRefinedOrbitQueryKey := Nat × Nat × Nat

/-- Literal _ffd_M_orbit_table projection; all free degrees and return bits survive. -/
def markedTowerRefinedMOrbitKey (key : MarkedTowerRefinedLevelRawKey) : MarkedTowerRefinedMOrbitKey :=
  (key.2.2.2.1+bitValue key.2.1,
    key.2.2.1.mergeSort markedTowerLevelRawChildLE,key.2.2.2.2)

/-- Literal _ffd_R_orbit_table projection after its no-return assertions. -/
def markedTowerRefinedROrbitKey (key : MarkedTowerRefinedLevelRawKey) : MarkedTowerRefinedROrbitKey :=
  (sortedMassList (key.2.2.1.map Prod.fst),key.2.2.2.2.map Prod.fst)

noncomputable def markedTowerRefinedOrbitAggregate {K : Type v} [DecidableEq K]
    (project : MarkedTowerRefinedLevelRawKey → K)
    (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey) : FiniteWeightedTable K :=
  weightedTableCoalesce (weightedTablePushforward project table)

theorem marked_tower_refined_orbit_aggregate_ENTIRE_permutation {K : Type v} [DecidableEq K]
    (project : MarkedTowerRefinedLevelRawKey → K)
    (first second : FiniteWeightedTable MarkedTowerRefinedLevelRawKey) (same : first.Perm second) :
    (markedTowerRefinedOrbitAggregate project first).Perm (markedTowerRefinedOrbitAggregate project second) :=
  marked_tower_source_table_coalesce_ENTIRE_permutation _ _ (same.map (fun row : MarkedTowerRefinedLevelRawKey×Int => (project row.1,row.2)))

theorem marked_tower_refined_orbit_aggregate_ENTIRE_observation {K : Type v} [DecidableEq K]
    (project : MarkedTowerRefinedLevelRawKey → K)
    (table : FiniteWeightedTable MarkedTowerRefinedLevelRawKey) (observe : K → Int) :
    weightedTableObservation (markedTowerRefinedOrbitAggregate project table) observe=
      weightedTableObservation table (fun key => observe (project key)) := by
  rw [markedTowerRefinedOrbitAggregate,weighted_table_coalesce_observation,weighted_table_pushforward_observation]

theorem marked_tower_refined_level_cached_source_ENTIRE_physical_observation
    {V : Type u} {h : V} (vertices : FiniteListing V) {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret)
    (cache : MarkedTowerRefinedLevelCache) (valid : MarkedTowerRefinedLevelCacheModels cache)
    (observe : MarkedTowerRefinedLevelRawKey → Int) :
    weightedTableObservation (markedTowerRefinedLevelCachedSource (vertices.elements.length-1)
      (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome cache).1 observe=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
        (fun graph => observe (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph))).sum := by
  have same : ∀ key,weightedTableLookup
      (markedTowerRefinedLevelCachedSource (vertices.elements.length-1)
        (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome cache).1 key=
      weightedTableLookup (markedTowerRefinedOriginalKeyStock (h:=h) vertices marks children ret) key := by
    intro key
    exact (marked_tower_refined_level_cached_source_ENTIRE_physical_graph_count vertices colors cache valid key).1.trans
      (marked_tower_refined_original_stock_ENTIRE_full_fiber vertices marks children ret key).symm
  rw [weighted_table_lookup_observation_ext _ _ same]
  exact marked_tower_refined_original_stock_ENTIRE_observation vertices marks children ret observe

/-- Both orbit consumers therefore accept ANY signed downstream function of the
complete key, including independent child/histogram allocation observations. -/
theorem marked_tower_refined_orbit_aggregate_ENTIRE_physical_consumer
    {K : Type v} [DecidableEq K] (project : MarkedTowerRefinedLevelRawKey → K)
    {V : Type u} {h : V} (vertices : FiniteListing V) {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret)
    (cache : MarkedTowerRefinedLevelCache) (valid : MarkedTowerRefinedLevelCacheModels cache)
    (observe : K → Int) :
    weightedTableObservation (markedTowerRefinedOrbitAggregate project
      (markedTowerRefinedLevelCachedSource (vertices.elements.length-1)
        (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome cache).1) observe=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
        (fun graph => observe (project (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph)))).sum := by
  rw [marked_tower_refined_orbit_aggregate_ENTIRE_observation]
  exact marked_tower_refined_level_cached_source_ENTIRE_physical_observation vertices colors cache valid _

/-- Independent physical M coordinate, read directly on the original edges. -/
noncomputable def markedTowerOriginalRefinedMOrbitKey {V : Type u} {h r : V}
    (vertices : FiniteListing V) (marks children : V → Prop)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) (some r)) : MarkedTowerRefinedMOrbitKey :=
  (markedTowerFlatRefinedHardShooters vertices graph.val h marks (some r)+bitValue (levelActualReturnShot graph.val (some r) h),
    markedTowerFlatRefinedChildWord vertices graph.val h children (some r),
    markedTowerFlatRefinedFreeWord vertices graph.val h (fun a => marks a ∨ children a) (some r))

noncomputable def markedTowerOriginalRefinedROrbitKey {V : Type u} {h : V}
    (vertices : FiniteListing V) (marks children : V → Prop)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) none) : MarkedTowerRefinedROrbitKey :=
  (sortedMassList ((markedTowerFlatRefinedChildWord vertices graph.val h children none).map Prod.fst),
    (markedTowerFlatRefinedFreeWord vertices graph.val h (fun a => marks a ∨ children a) none).map Prod.fst)

theorem marked_tower_original_refined_M_ENTIRE_physical_coordinate
    {V : Type u} {h r : V} (vertices : FiniteListing V) (marks children : V → Prop)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) (some r)) :
    markedTowerRefinedMOrbitKey (markedTowerOriginalRefinedLevelRawKey vertices marks children (some r) graph)=
      markedTowerOriginalRefinedMOrbitKey vertices marks children graph := by
  rw [marked_tower_original_flat_ENTIRE_refined_physical_key]
  unfold markedTowerRefinedMOrbitKey markedTowerFlatRefinedLevelRawKey markedTowerOriginalRefinedMOrbitKey
  simp only [markedTowerFlatRefinedChildWord,
    marked_tower_refined_word_sort_ENTIRE_idempotent]

theorem marked_tower_original_refined_R_ENTIRE_physical_coordinate
    {V : Type u} {h : V} (vertices : FiniteListing V) (marks children : V → Prop)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) none) :
    markedTowerRefinedROrbitKey (markedTowerOriginalRefinedLevelRawKey vertices marks children none graph)=
      markedTowerOriginalRefinedROrbitKey vertices marks children graph := by
  rw [marked_tower_original_flat_ENTIRE_refined_physical_key]
  rfl

def MarkedTowerRefinedRootAssertions (key : MarkedTowerRefinedLevelRawKey) : Prop :=
  key.2.1=false ∧ key.2.2.2.1=0 ∧ (∀ pair∈key.2.2.1,pair.2=false) ∧
    ∀ pair∈key.2.2.2.2,pair.2=false

theorem marked_tower_original_refined_R_ENTIRE_assertions
    {V : Type u} {h : V} (vertices : FiniteListing V) (marks children : V → Prop)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) none) :
    MarkedTowerRefinedRootAssertions (markedTowerOriginalRefinedLevelRawKey vertices marks children none graph) := by
  rw [marked_tower_original_flat_ENTIRE_refined_physical_key]
  unfold MarkedTowerRefinedRootAssertions markedTowerFlatRefinedLevelRawKey
  refine ⟨rfl,?_,?_,?_⟩
  · simp [markedTowerFlatRefinedHardShooters,levelActualReturnShot,selectionSize]
  · intro pair member
    have raw := (List.mergeSort_perm _ _).mem_iff.mp member
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp raw
    rfl
  · intro pair member
    have raw := (List.mergeSort_perm _ _).mem_iff.mp member
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp raw
    rfl

/-- The assertions are derived for every literal cached root-level row, rather
than imposed as an alphabet hypothesis. -/
theorem marked_tower_refined_level_cached_R_ENTIRE_assertions
    {V : Type u} {h : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (cache : MarkedTowerRefinedLevelCache) (valid : MarkedTowerRefinedLevelCacheModels cache) :
    ∀ row∈(markedTowerRefinedLevelCachedSource (vertices.elements.length-1)
      (selectionSize vertices.elements marks) (selectionSize vertices.elements children) false cache).1,
      MarkedTowerRefinedRootAssertions row.1 := by
  have guard := level_marked_input_numeric_guard vertices colors
  have payload := marked_tower_refined_level_cached_source_ENTIRE_payload (vertices.elements.length-1)
    (selectionSize vertices.elements marks) (selectionSize vertices.elements children) false guard cache valid
  intro row member
  have count := (marked_tower_refined_level_cached_source_ENTIRE_physical_graph_count vertices colors cache valid row.1).1
  change weightedTableLookup (markedTowerRefinedLevelCachedSource (vertices.elements.length-1)
    (selectionSize vertices.elements marks) (selectionSize vertices.elements children) false cache).1 row.1=_ at count
  have weight := marked_tower_source_table_ENTIRE_entry_lookup _ payload.2.1 row member
  have positive : 0<(finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none)
      (fun graph => markedTowerOriginalRefinedLevelRawKey vertices marks children none graph=row.1)⟩ : Int) := by
    rw [←count,weight]
    exact payload.1 row member
  have nonempty : ∃ graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) none,
      markedTowerOriginalRefinedLevelRawKey vertices marks children none graph=row.1 := by
    by_cases existsGraph : ∃ graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) none,
        markedTowerOriginalRefinedLevelRawKey vertices marks children none graph=row.1
    · exact existsGraph
    · have empty : (subtypeListing (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none)
          (fun graph => markedTowerOriginalRefinedLevelRawKey vertices marks children none graph=row.1)).elements=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro graph _
        exact existsGraph ⟨graph.val,graph.property⟩
      rw [cardinality_from_listing _ (subtypeListing
        (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none)
        (fun graph => markedTowerOriginalRefinedLevelRawKey vertices marks children none graph=row.1))] at positive
      rw [empty] at positive
      contradiction
  obtain ⟨graph,same⟩ := nonempty
  exact same ▸ marked_tower_original_refined_R_ENTIRE_assertions vertices marks children graph

noncomputable def markedTowerRefinedMOrbitValue (m J sig : Nat) : FiniteWeightedTable MarkedTowerRefinedMOrbitKey :=
  markedTowerRefinedOrbitAggregate markedTowerRefinedMOrbitKey (markedTowerRefinedPrunedColdValue m sig J true)

/-- Positive physical-root adapter. The signed m=0 call through level size -1
needs a separate raw-cache bridge; no zero-order source theorem is asserted here. -/
noncomputable def markedTowerRefinedROrbitValue (m J sig : Nat) : FiniteWeightedTable MarkedTowerRefinedROrbitKey :=
  markedTowerRefinedOrbitAggregate markedTowerRefinedROrbitKey (markedTowerRefinedPrunedColdValue (m-1) sig J false)

def MarkedTowerRefinedMOrbitTableCorrect (key : MarkedTowerRefinedOrbitQueryKey)
    (table : FiniteWeightedTable MarkedTowerRefinedMOrbitKey) : Prop :=
  table.Perm (markedTowerRefinedMOrbitValue key.1 key.2.1 key.2.2)

def MarkedTowerRefinedROrbitTableCorrect (key : MarkedTowerRefinedOrbitQueryKey)
    (table : FiniteWeightedTable MarkedTowerRefinedROrbitKey) : Prop :=
  table.Perm (markedTowerRefinedROrbitValue key.1 key.2.1 key.2.2)

/-- The two orbit LRUs are independent of each other and the recursive level caches. -/
structure MarkedTowerRefinedOrbitCache where
  dM : List (MarkedTowerRefinedOrbitQueryKey × FiniteWeightedTable MarkedTowerRefinedMOrbitKey)
  dR : List (MarkedTowerRefinedOrbitQueryKey × FiniteWeightedTable MarkedTowerRefinedROrbitKey)
  levels : MarkedTowerRefinedLevelCache

def MarkedTowerRefinedOrbitCacheModels (cache : MarkedTowerRefinedOrbitCache) : Prop :=
  MarkedTowerSourceMemoModels MarkedTowerRefinedMOrbitTableCorrect cache.dM ∧
  MarkedTowerSourceMemoModels MarkedTowerRefinedROrbitTableCorrect cache.dR ∧
  MarkedTowerRefinedLevelCacheModels cache.levels

noncomputable def markedTowerRefinedMOrbitCached (m J sig : Nat) (cache : MarkedTowerRefinedOrbitCache) :
    FiniteWeightedTable MarkedTowerRefinedMOrbitKey × MarkedTowerRefinedOrbitCache :=
  match markedTowerSourceMemoFind (m,J,sig) cache.dM with
  | some table => (table,cache)
  | none =>
    let run := markedTowerRefinedLevelCachedSource m sig J true cache.levels
    let table := markedTowerRefinedOrbitAggregate markedTowerRefinedMOrbitKey run.1
    (table,{cache with dM := markedTowerSourceMemoStore (m,J,sig) table cache.dM,levels := run.2})

noncomputable def markedTowerRefinedROrbitCached (m J sig : Nat) (cache : MarkedTowerRefinedOrbitCache) :
    FiniteWeightedTable MarkedTowerRefinedROrbitKey × MarkedTowerRefinedOrbitCache :=
  match markedTowerSourceMemoFind (m,J,sig) cache.dR with
  | some table => (table,cache)
  | none =>
    let run := markedTowerRefinedLevelCachedSource (m-1) sig J false cache.levels
    let table := markedTowerRefinedOrbitAggregate markedTowerRefinedROrbitKey run.1
    (table,{cache with dR := markedTowerSourceMemoStore (m,J,sig) table cache.dR,levels := run.2})

theorem marked_tower_refined_M_orbit_cached_ENTIRE_dictionary (m J sig : Nat)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache) :
    MarkedTowerRefinedMOrbitTableCorrect (m,J,sig) (markedTowerRefinedMOrbitCached m J sig cache).1 ∧
      MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedMOrbitCached m J sig cache).2 := by
  cases found : markedTowerSourceMemoFind (m,J,sig) cache.dM with
  | some table =>
    simp only [markedTowerRefinedMOrbitCached,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid.1 table found,valid⟩
  | none =>
    have run := marked_tower_refined_level_cached_source_ENTIRE_dictionary m sig J true cache.levels valid.2.2
    have correct := marked_tower_refined_orbit_aggregate_ENTIRE_permutation markedTowerRefinedMOrbitKey _ _ run.1
    simp only [markedTowerRefinedMOrbitCached,found]
    exact ⟨correct,marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.1 correct,valid.2.1,run.2⟩

theorem marked_tower_refined_R_orbit_cached_ENTIRE_dictionary (m J sig : Nat)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache) :
    MarkedTowerRefinedROrbitTableCorrect (m,J,sig) (markedTowerRefinedROrbitCached m J sig cache).1 ∧
      MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedROrbitCached m J sig cache).2 := by
  cases found : markedTowerSourceMemoFind (m,J,sig) cache.dR with
  | some table =>
    simp only [markedTowerRefinedROrbitCached,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid.2.1 table found,valid⟩
  | none =>
    have run := marked_tower_refined_level_cached_source_ENTIRE_dictionary (m-1) sig J false cache.levels valid.2.2
    have correct := marked_tower_refined_orbit_aggregate_ENTIRE_permutation markedTowerRefinedROrbitKey _ _ run.1
    simp only [markedTowerRefinedROrbitCached,found]
    exact ⟨correct,valid.1,marked_tower_source_memo_ENTIRE_store _ _ _ _ valid.2.1 correct,run.2⟩


theorem marked_tower_refined_cold_ENTIRE_physical_observation
    {V : Type u} {h : V} (vertices : FiniteListing V) {marks children : V → Prop} {ret : Option V}
    (colors : LevelSlotColorSpec h marks children ret) (observe : MarkedTowerRefinedLevelRawKey → Int) :
    weightedTableObservation (markedTowerRefinedPrunedColdValue (vertices.elements.length-1)
      (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome) observe=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) ret).elements.map
        (fun graph => observe (markedTowerOriginalRefinedLevelRawKey vertices marks children ret graph))).sum := by
  have run := marked_tower_refined_level_cached_source_ENTIRE_dictionary (vertices.elements.length-1)
    (selectionSize vertices.elements marks) (selectionSize vertices.elements children) ret.isSome
    markedTowerRefinedLevelColdCache marked_tower_refined_level_ENTIRE_cold_models
  exact (marked_tower_source_table_ENTIRE_permutation_observation _ _ run.1 observe).symm.trans
    (marked_tower_refined_level_cached_source_ENTIRE_physical_observation vertices colors
      markedTowerRefinedLevelColdCache marked_tower_refined_level_ENTIRE_cold_models observe)

/-- Actual cached M consumer over the ENTIRE original physical graph population.
The key retains individual free degrees/return flags and all child slot pairs. -/
theorem marked_tower_refined_M_orbit_cached_ENTIRE_physical_consumer
    {V : Type u} {h r : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (observe : MarkedTowerRefinedMOrbitKey → Int) :
    weightedTableObservation (markedTowerRefinedMOrbitCached (vertices.elements.length-1)
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache).1 observe=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) (some r)).elements.map
        (fun graph => observe (markedTowerOriginalRefinedMOrbitKey vertices marks children graph))).sum ∧
      MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedMOrbitCached (vertices.elements.length-1)
        (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache).2 := by
  have run := marked_tower_refined_M_orbit_cached_ENTIRE_dictionary (vertices.elements.length-1)
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache valid
  refine ⟨?_,run.2⟩
  rw [marked_tower_source_table_ENTIRE_permutation_observation _ _ run.1 observe]
  rw [markedTowerRefinedMOrbitValue,marked_tower_refined_orbit_aggregate_ENTIRE_observation]
  change weightedTableObservation (markedTowerRefinedPrunedColdValue (vertices.elements.length-1)
    (selectionSize vertices.elements marks) (selectionSize vertices.elements children) (some r).isSome)
    (fun key => observe (markedTowerRefinedMOrbitKey key))=_
  rw [marked_tower_refined_cold_ENTIRE_physical_observation vertices colors]
  exact congrArg List.sum (List.map_congr_left (fun graph _ =>
    congrArg observe (marked_tower_original_refined_M_ENTIRE_physical_coordinate vertices marks children graph)))

theorem marked_tower_refined_R_orbit_cached_ENTIRE_physical_consumer
    {V : Type u} {h : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (observe : MarkedTowerRefinedROrbitKey → Int) :
    weightedTableObservation (markedTowerRefinedROrbitCached vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache).1 observe=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none).elements.map
        (fun graph => observe (markedTowerOriginalRefinedROrbitKey vertices marks children graph))).sum ∧
      MarkedTowerRefinedOrbitCacheModels (markedTowerRefinedROrbitCached vertices.elements.length
        (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache).2 := by
  have run := marked_tower_refined_R_orbit_cached_ENTIRE_dictionary vertices.elements.length
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache valid
  refine ⟨?_,run.2⟩
  rw [marked_tower_source_table_ENTIRE_permutation_observation _ _ run.1 observe]
  rw [markedTowerRefinedROrbitValue,marked_tower_refined_orbit_aggregate_ENTIRE_observation]
  change weightedTableObservation (markedTowerRefinedPrunedColdValue (vertices.elements.length-1)
    (selectionSize vertices.elements marks) (selectionSize vertices.elements children) (none : Option V).isSome)
    (fun key => observe (markedTowerRefinedROrbitKey key))=_
  rw [marked_tower_refined_cold_ENTIRE_physical_observation vertices colors]
  exact congrArg List.sum (List.map_congr_left (fun graph _ =>
    congrArg observe (marked_tower_original_refined_R_ENTIRE_physical_coordinate vertices marks children graph)))

/-- Every unbounded literal key has its exact original graph coefficient,
including keys absent from the dictionary. -/
theorem marked_tower_refined_M_orbit_cached_ENTIRE_physical_graph_count
    {V : Type u} {h r : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (wanted : MarkedTowerRefinedMOrbitKey) :
    weightedTableLookup (markedTowerRefinedMOrbitCached (vertices.elements.length-1)
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache).1 wanted=
      (finiteCardinality ⟨subtypeListing
        (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) (some r))
        (fun graph => markedTowerOriginalRefinedMOrbitKey vertices marks children graph=wanted)⟩ : Int) := by
  exact (marked_tower_refined_M_orbit_cached_ENTIRE_physical_consumer vertices colors cache valid _).1.trans
    ((weighted_subtype_sum_integer _ _ (fun _ => (1 : Int))).symm.trans (finite_listing_ones_integer _))

theorem marked_tower_refined_R_orbit_cached_ENTIRE_physical_graph_count
    {V : Type u} {h : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (wanted : MarkedTowerRefinedROrbitKey) :
    weightedTableLookup (markedTowerRefinedROrbitCached vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache).1 wanted=
      (finiteCardinality ⟨subtypeListing
        (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none)
        (fun graph => markedTowerOriginalRefinedROrbitKey vertices marks children graph=wanted)⟩ : Int) := by
  exact (marked_tower_refined_R_orbit_cached_ENTIRE_physical_consumer vertices colors cache valid _).1.trans
    ((weighted_subtype_sum_integer _ _ (fun _ => (1 : Int))).symm.trans (finite_listing_ones_integer _))

/-- Coalesced orbit rows have no duplicate keys and strictly positive counts
whenever the original numeric level guard holds. -/
theorem marked_tower_refined_orbit_value_ENTIRE_payload {K : Type v} [DecidableEq K]
    (project : MarkedTowerRefinedLevelRawKey → K) (size mu chi : Nat) (present : Bool)
    (guard : mu+chi+bitValue present≤size) :
    let table := markedTowerRefinedOrbitAggregate project (markedTowerRefinedPrunedColdValue size mu chi present)
    (∀ row∈table,0<row.2) ∧ (table.map Prod.fst).Nodup := by
  refine ⟨?_,marked_tower_source_table_coalesce_ENTIRE_unique _⟩
  apply marked_tower_source_table_coalesce_ENTIRE_positive
  intro row inside
  obtain ⟨original,member,rfl⟩ := List.mem_map.mp inside
  exact (marked_tower_refined_pruned_cold_value_ENTIRE_dictionary size mu chi present guard).1 original member

theorem marked_tower_refined_M_orbit_cached_ENTIRE_payload (m J sig : Nat) (guard : sig+J+1≤m)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache) :
    let table := (markedTowerRefinedMOrbitCached m J sig cache).1
    (∀ row∈table,0<row.2) ∧ (table.map Prod.fst).Nodup := by
  have run := (marked_tower_refined_M_orbit_cached_ENTIRE_dictionary m J sig cache valid).1
  have payload := marked_tower_refined_orbit_value_ENTIRE_payload markedTowerRefinedMOrbitKey m sig J true guard
  exact ⟨fun row member => payload.1 row (run.mem_iff.mp member),(run.map Prod.fst).nodup_iff.mpr payload.2⟩

theorem marked_tower_refined_R_orbit_cached_ENTIRE_payload (m J sig : Nat) (guard : sig+J≤m-1)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache) :
    let table := (markedTowerRefinedROrbitCached m J sig cache).1
    (∀ row∈table,0<row.2) ∧ (table.map Prod.fst).Nodup := by
  have run := (marked_tower_refined_R_orbit_cached_ENTIRE_dictionary m J sig cache valid).1
  have payload := marked_tower_refined_orbit_value_ENTIRE_payload markedTowerRefinedROrbitKey (m-1) sig J false (by simpa [bitValue] using guard)
  exact ⟨fun row member => payload.1 row (run.mem_iff.mp member),(run.map Prod.fst).nodup_iff.mpr payload.2⟩

/-- Exact row membership, rather than only a factor or a scalar total. -/
theorem marked_tower_refined_M_orbit_cached_ENTIRE_original_rows
    {V : Type u} {h r : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (wanted : MarkedTowerRefinedMOrbitKey) (value : Int) :
    (wanted,value)∈(markedTowerRefinedMOrbitCached (vertices.elements.length-1)
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache).1 ↔
    value=(finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) (some r))
      (fun graph => markedTowerOriginalRefinedMOrbitKey vertices marks children graph=wanted)⟩ : Int) ∧ 0<value := by
  have payload := marked_tower_refined_M_orbit_cached_ENTIRE_payload (vertices.elements.length-1)
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks)
    (level_marked_input_numeric_guard vertices colors) cache valid
  rw [marked_tower_source_table_ENTIRE_row_iff _ payload.2 payload.1,
    marked_tower_refined_M_orbit_cached_ENTIRE_physical_graph_count vertices colors cache valid]

theorem marked_tower_refined_R_orbit_cached_ENTIRE_original_rows
    {V : Type u} {h : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children none)
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (wanted : MarkedTowerRefinedROrbitKey) (value : Int) :
    (wanted,value)∈(markedTowerRefinedROrbitCached vertices.elements.length
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache).1 ↔
    value=(finiteCardinality ⟨subtypeListing
      (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) none)
      (fun graph => markedTowerOriginalRefinedROrbitKey vertices marks children graph=wanted)⟩ : Int) ∧ 0<value := by
  have payload := marked_tower_refined_R_orbit_cached_ENTIRE_payload vertices.elements.length
    (selectionSize vertices.elements children) (selectionSize vertices.elements marks)
    (by simpa [bitValue] using level_marked_input_numeric_guard vertices colors) cache valid
  rw [marked_tower_source_table_ENTIRE_row_iff _ payload.2 payload.1,
    marked_tower_refined_R_orbit_cached_ENTIRE_physical_graph_count vertices colors cache valid]

theorem marked_tower_refined_M_orbit_cached_ENTIRE_hit (m J sig : Nat)
    (cache : MarkedTowerRefinedOrbitCache) (table : FiniteWeightedTable MarkedTowerRefinedMOrbitKey)
    (hit : markedTowerSourceMemoFind (m,J,sig) cache.dM=some table) :
    markedTowerRefinedMOrbitCached m J sig cache=(table,cache) := by
  simp only [markedTowerRefinedMOrbitCached,hit]

theorem marked_tower_refined_R_orbit_cached_ENTIRE_hit (m J sig : Nat)
    (cache : MarkedTowerRefinedOrbitCache) (table : FiniteWeightedTable MarkedTowerRefinedROrbitKey)
    (hit : markedTowerSourceMemoFind (m,J,sig) cache.dR=some table) :
    markedTowerRefinedROrbitCached m J sig cache=(table,cache) := by
  simp only [markedTowerRefinedROrbitCached,hit]

theorem marked_tower_refined_M_orbit_cached_ENTIRE_stored (m J sig : Nat)
    (cache : MarkedTowerRefinedOrbitCache) :
    let run := markedTowerRefinedMOrbitCached m J sig cache
    markedTowerSourceMemoFind (m,J,sig) run.2.dM=some run.1 := by
  cases hit : markedTowerSourceMemoFind (m,J,sig) cache.dM with
  | some table => simp only [markedTowerRefinedMOrbitCached,hit]
  | none =>
    simp only [markedTowerRefinedMOrbitCached,hit]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_refined_R_orbit_cached_ENTIRE_stored (m J sig : Nat)
    (cache : MarkedTowerRefinedOrbitCache) :
    let run := markedTowerRefinedROrbitCached m J sig cache
    markedTowerSourceMemoFind (m,J,sig) run.2.dR=some run.1 := by
  cases hit : markedTowerSourceMemoFind (m,J,sig) cache.dR with
  | some table => simp only [markedTowerRefinedROrbitCached,hit]
  | none =>
    simp only [markedTowerRefinedROrbitCached,hit]
    exact marked_tower_source_memo_ENTIRE_stored_find _ _ _

theorem marked_tower_refined_M_orbit_cached_ENTIRE_repeat (m J sig : Nat)
    (cache : MarkedTowerRefinedOrbitCache) :
    let run := markedTowerRefinedMOrbitCached m J sig cache
    markedTowerRefinedMOrbitCached m J sig run.2=(run.1,run.2) :=
  marked_tower_refined_M_orbit_cached_ENTIRE_hit m J sig _ _
    (marked_tower_refined_M_orbit_cached_ENTIRE_stored m J sig cache)

theorem marked_tower_refined_R_orbit_cached_ENTIRE_repeat (m J sig : Nat)
    (cache : MarkedTowerRefinedOrbitCache) :
    let run := markedTowerRefinedROrbitCached m J sig cache
    markedTowerRefinedROrbitCached m J sig run.2=(run.1,run.2) :=
  marked_tower_refined_R_orbit_cached_ENTIRE_hit m J sig _ _
    (marked_tower_refined_R_orbit_cached_ENTIRE_stored m J sig cache)

def markedTowerRefinedOrbitColdCache : MarkedTowerRefinedOrbitCache :=
  ⟨[],[],markedTowerRefinedLevelColdCache⟩

theorem marked_tower_refined_orbit_ENTIRE_cold_models :
    MarkedTowerRefinedOrbitCacheModels markedTowerRefinedOrbitColdCache :=
  ⟨marked_tower_source_memo_ENTIRE_empty _,marked_tower_source_memo_ENTIRE_empty _,
    marked_tower_refined_level_ENTIRE_cold_models⟩


/-- Literal own_set/own_open split in _ttd_W, before ancestor-bin allocation. -/
def markedTowerRefinedOwnDegreeWord (word : List (Nat×Bool)) (shot : Bool) : List Nat :=
  (word.filter (fun pair => pair.2==shot)).map Prod.fst

def markedTowerRefinedOwnSettled (word : List (Nat×Bool)) : List Nat :=
  sortedMassList (markedTowerRefinedOwnDegreeWord word false)

def markedTowerRefinedOwnOpen (word : List (Nat×Bool)) : List Nat :=
  markedTowerRefinedOwnDegreeWord word true

theorem marked_tower_refined_own_degree_word_ENTIRE_histogram
    (word : List (Nat×Bool)) (shot : Bool) (degree : Nat) :
    (markedTowerRefinedOwnDegreeWord word shot).count degree=word.count (degree,shot) := by
  induction word with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨n,bit⟩
    cases bit <;> cases shot <;> by_cases same : n=degree <;>
      simpa [markedTowerRefinedOwnDegreeWord,same] using ih

theorem marked_tower_refined_own_settled_ENTIRE_histogram
    (word : List (Nat×Bool)) (degree : Nat) :
    (markedTowerRefinedOwnSettled word).count degree=word.count (degree,false) := by
  rw [markedTowerRefinedOwnSettled,sortedMassList,(List.mergeSort_perm _ _).count_eq,
    marked_tower_refined_own_degree_word_ENTIRE_histogram]

/-- The actual W split is the physical partition of EVERY hierarchy-defined
inflatable position by its return shot; multiplicities retain every degree. -/
theorem marked_tower_original_refined_M_ENTIRE_own_degree_routing
    {V : Type u} {h r : V} (vertices : FiniteListing V) (marks children : V → Prop)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) (some r)) (degree : Nat) :
    let key := markedTowerOriginalRefinedMOrbitKey vertices marks children graph
    (markedTowerRefinedOwnSettled key.2.2).count degree=
      selectionSize vertices.elements (fun a => some r≠some a ∧ a≠h ∧ ¬(marks a ∨ children a) ∧
        (levelActualNonReturnDegree vertices graph.val (some r) a,levelActualReturnShot graph.val (some r) a)=(degree,false)) ∧
    (markedTowerRefinedOwnOpen key.2.2).count degree=
      selectionSize vertices.elements (fun a => some r≠some a ∧ a≠h ∧ ¬(marks a ∨ children a) ∧
        (levelActualNonReturnDegree vertices graph.val (some r) a,levelActualReturnShot graph.val (some r) a)=(degree,true)) := by
  exact ⟨(marked_tower_refined_own_settled_ENTIRE_histogram _ degree).trans
      (marked_tower_flat_refined_free_word_ENTIRE_count vertices graph.val h (fun a => marks a ∨ children a) (some r) _),
    (marked_tower_refined_own_degree_word_ENTIRE_histogram _ true degree).trans
      (marked_tower_flat_refined_free_word_ENTIRE_count vertices graph.val h (fun a => marks a ∨ children a) (some r) _)⟩

/-- The cached M table can be consumed in the literal W coordinates before
sibling/ancestor-bin allocation, on ALL independently labeled original levels. -/
theorem marked_tower_refined_M_orbit_cached_ENTIRE_W_own_routing
    {V : Type u} {h r : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (consume : Nat → List (Nat×Bool) → List Nat → List Nat → Int) :
    weightedTableObservation (markedTowerRefinedMOrbitCached (vertices.elements.length-1)
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache).1
      (fun key => consume key.1 key.2.1 (markedTowerRefinedOwnSettled key.2.2) (markedTowerRefinedOwnOpen key.2.2))=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) (some r)).elements.map
        (fun graph => consume
          (markedTowerFlatRefinedHardShooters vertices graph.val h marks (some r)+bitValue (levelActualReturnShot graph.val (some r) h))
          (markedTowerFlatRefinedChildWord vertices graph.val h children (some r))
          (markedTowerRefinedOwnSettled (markedTowerFlatRefinedFreeWord vertices graph.val h (fun a => marks a ∨ children a) (some r)))
          (markedTowerRefinedOwnOpen (markedTowerFlatRefinedFreeWord vertices graph.val h (fun a => marks a ∨ children a) (some r))))).sum :=
  (marked_tower_refined_M_orbit_cached_ENTIRE_physical_consumer vertices colors cache valid _).1

theorem marked_tower_refined_M_orbit_cached_ENTIRE_cache_independence (m J sig : Nat)
    (first second : MarkedTowerRefinedOrbitCache)
    (firstModels : MarkedTowerRefinedOrbitCacheModels first) (secondModels : MarkedTowerRefinedOrbitCacheModels second) :
    (markedTowerRefinedMOrbitCached m J sig first).1.Perm (markedTowerRefinedMOrbitCached m J sig second).1 :=
  (marked_tower_refined_M_orbit_cached_ENTIRE_dictionary m J sig first firstModels).1.trans
    (marked_tower_refined_M_orbit_cached_ENTIRE_dictionary m J sig second secondModels).1.symm

theorem marked_tower_refined_R_orbit_cached_ENTIRE_cache_independence (m J sig : Nat)
    (first second : MarkedTowerRefinedOrbitCache)
    (firstModels : MarkedTowerRefinedOrbitCacheModels first) (secondModels : MarkedTowerRefinedOrbitCacheModels second) :
    (markedTowerRefinedROrbitCached m J sig first).1.Perm (markedTowerRefinedROrbitCached m J sig second).1 :=
  (marked_tower_refined_R_orbit_cached_ENTIRE_dictionary m J sig first firstModels).1.trans
    (marked_tower_refined_R_orbit_cached_ENTIRE_dictionary m J sig second secondModels).1.symm

/-- Opposite orbit namespaces survive both hit and miss paths literally. -/
theorem marked_tower_refined_M_orbit_cached_ENTIRE_R_namespace (m J sig : Nat)
    (cache : MarkedTowerRefinedOrbitCache) :
    (markedTowerRefinedMOrbitCached m J sig cache).2.dR=cache.dR := by
  unfold markedTowerRefinedMOrbitCached
  split <;> rfl

theorem marked_tower_refined_R_orbit_cached_ENTIRE_M_namespace (m J sig : Nat)
    (cache : MarkedTowerRefinedOrbitCache) :
    (markedTowerRefinedROrbitCached m J sig cache).2.dM=cache.dM := by
  unfold markedTowerRefinedROrbitCached
  split <;> rfl

end ReducibleFlow.Formal


/-! Literal open-degree ancestor-bin allocation on original physical M stocks. -/

namespace ReducibleFlow.Formal
open Classical
universe u v

/-- The positive-parts histogram loop preserves every signed observation of
literal physical assignments, with its sequential binomial source weight. -/
theorem marked_tower_refined_histogram_ENTIRE_physical_consumer
    {R : Type u} (rows : FiniteListing R) (parts : Nat) (positive : 0<parts)
    (consume : List Nat → Int) :
    ((generalPiListing rows (fun _ => finListing parts)).elements.map
      (fun assignment => consume (selfcorePhysicalHistogram rows parts assignment))).sum =
      ((standaloneValidHeaderSelfcoreHists rows.elements.length parts).map
        (fun histogram => (standaloneValidHeaderSelfcoreHistWeight rows.elements.length histogram : Int)*consume histogram)).sum := by
  classical
  let population := generalPiListing rows (fun _ => finListing parts)
  let histograms := selfcorePhysicalSourceHistogramListing rows.elements.length parts positive
  let tag : (R → Fin parts) → SelfcorePhysicalSourceHistogram rows.elements.length parts :=
    fun assignment => ⟨selfcorePhysicalHistogram rows parts assignment,
      selfcore_physical_histogram_ALL_assignments_source_iterator rows parts positive assignment⟩
  have grouped := weighted_tag_grouping_integer population.elements histograms tag
    (fun _ => 1) (fun histogram => consume histogram.val)
  simp only [Int.one_mul] at grouped
  have fibers : ∀ histogram : SelfcorePhysicalSourceHistogram rows.elements.length parts,
      (population.elements.map (fun assignment => @ite Int (tag assignment=histogram) (Classical.propDecidable _) 1 0)).sum =
        (standaloneValidHeaderSelfcoreHistWeight rows.elements.length histogram.val : Int) := by
    intro histogram
    obtain ⟨reference,recovered,counted⟩ := selfcore_actual_histogram_ALL_rows_WHOLE_physical_assignment_fibers
      rows parts positive histogram.val histogram.property
    have equal : ∀ assignment : R → Fin parts,
        tag assignment=histogram ↔ ∀ i,
          (tagFiberListing rows reference i).elements.length=(tagFiberListing rows assignment i).elements.length := by
      intro assignment
      constructor
      · intro same i
        have words : selfcorePhysicalHistogram rows parts reference=selfcorePhysicalHistogram rows parts assignment :=
          recovered.trans (congrArg Subtype.val same).symm
        exact (List.map_inj_left.mp words) i ((finListing parts).complete i)
      · intro same
        apply Subtype.ext
        exact (List.map_congr_left (fun i _ => (same i).symm)).trans recovered
    let iso : LabelIso {assignment : R → Fin parts // tag assignment=histogram}
        (ColorPopulationAssignment rows reference) :=
      ⟨fun a => ⟨a.val,(equal a.val).mp a.property⟩,
        fun a => ⟨a.val,(equal a.val).mpr a.property⟩,fun _ => rfl,fun _ => rfl⟩
    rw [←@weighted_subtype_sum_integer _ population (fun assignment => tag assignment=histogram) (fun _ => Classical.propDecidable _) (fun _ => 1),
      finite_listing_ones_integer]
    have card := cardinality_bijection ⟨subtypeListing population (fun assignment => tag assignment=histogram)⟩
      ⟨colorPopulationAssignmentListing rows (finListing parts) reference⟩ iso.forward iso.backward iso.left_inverse iso.right_inverse
    rw [card,counted]
  have terms := congrArg List.sum (List.map_congr_left (l := histograms.elements)
    (fun histogram _ => congrArg (fun n : Int => n*consume histogram.val) (fibers histogram)))
  refine grouped.trans (terms.trans ?_)
  change ((standaloneValidHeaderSelfcoreHists rows.elements.length parts).attach.map
    (fun histogram => (standaloneValidHeaderSelfcoreHistWeight rows.elements.length histogram.val : Int)*consume histogram.val)).sum = _
  simpa only [List.map_map,Function.comp_def] using congrArg
    (fun words : List (List Nat) => (words.map (fun histogram =>
      (standaloneValidHeaderSelfcoreHistWeight rows.elements.length histogram : Int)*consume histogram)).sum)
    (List.attach_map_subtype_val (standaloneValidHeaderSelfcoreHists rows.elements.length parts))

/-- Literal append of equal-degree physical positions to the selected bins. -/
def markedTowerRefinedOpenBinUpdate {parts : Nat} (bins : Fin parts → List Nat)
    (degree : Nat) (histogram : List Nat) : Fin parts → List Nat :=
  fun j => bins j ++ List.replicate (histogram[j.val]?.getD 0) degree

/-- Direct functional port of _ttd_open_splits.rec, including the running
weight and final sorted physical degree words. -/
def markedTowerRefinedOpenSplitRec (parts : Nat) :
    List (Nat×Nat) → (Fin parts → List Nat) → Nat → List (List (List Nat)×Nat)
  | [],bins,ways => [((finListing parts).elements.map (fun j => sortedMassList (bins j)),ways)]
  | (degree,k)::items,bins,ways =>
      (standaloneValidHeaderSelfcoreHists k parts).flatMap (fun histogram =>
        markedTowerRefinedOpenSplitRec parts items (markedTowerRefinedOpenBinUpdate bins degree histogram)
          (ways*standaloneValidHeaderSelfcoreHistWeight k histogram))

noncomputable def markedTowerRefinedDegreeItems (degrees : List Nat) : List (Nat×Nat) :=
  (sortedMassList (uniqueList degrees)).map (fun degree => (degree,degrees.count degree))

/-- The literal parts=0 branch is separate from _sc_hists' own zero branch. -/
noncomputable def markedTowerRefinedOpenSplits (degrees : List Nat) (parts : Nat) : List (List (List Nat)×Nat) :=
  if parts=0 then if degrees=[] then [([],1)] else [] else
    markedTowerRefinedOpenSplitRec parts (markedTowerRefinedDegreeItems degrees) (fun _ => []) 1

def markedTowerRefinedOpenSplitObservation (table : List (List (List Nat)×Nat))
    (consume : List (List Nat) → Int) : Int :=
  (table.map (fun row => (row.2 : Int)*consume row.1)).sum

theorem marked_tower_refined_open_split_rec_ENTIRE_weight (parts : Nat)
    (items : List (Nat×Nat)) (bins : Fin parts → List Nat) (ways : Nat)
    (consume : List (List Nat) → Int) :
    markedTowerRefinedOpenSplitObservation (markedTowerRefinedOpenSplitRec parts items bins ways) consume=
      (ways : Int)*markedTowerRefinedOpenSplitObservation (markedTowerRefinedOpenSplitRec parts items bins 1) consume := by
  induction items generalizing bins ways with
  | nil => simp [markedTowerRefinedOpenSplitRec,markedTowerRefinedOpenSplitObservation]
  | cons item items ih =>
    rcases item with ⟨degree,k⟩
    simp only [markedTowerRefinedOpenSplitRec,markedTowerRefinedOpenSplitObservation,flat_map_weight_sum_integer]
    rw [←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro histogram _
    change markedTowerRefinedOpenSplitObservation _ consume= (ways : Int)*markedTowerRefinedOpenSplitObservation _ consume
    rw [ih,ih (markedTowerRefinedOpenBinUpdate bins degree histogram) (1*standaloneValidHeaderSelfcoreHistWeight k histogram)]
    simp only [Int.natCast_mul,Nat.one_mul,Int.mul_assoc]

noncomputable def markedTowerRefinedOpenPhysicalFold {C : Type v} {R : C → Type u}
    (mass : C → Nat) (rows : ∀ c,FiniteListing (R c)) (parts : Nat)
    (assignment : ∀ c,R c → Fin parts) : List C → (Fin parts → List Nat) → Fin parts → List Nat
  | [],bins => bins
  | c::rest,bins => markedTowerRefinedOpenPhysicalFold mass rows parts assignment rest
      (markedTowerRefinedOpenBinUpdate bins (mass c) (selfcorePhysicalHistogram (rows c) parts (assignment c)))

theorem marked_tower_refined_open_physical_fold_ENTIRE_agreement
    {C : Type v} {R : C → Type u} (mass : C → Nat) (rows : ∀ c,FiniteListing (R c))
    (parts : Nat) (first second : ∀ c,R c → Fin parts) (labels : List C)
    (same : ∀ c,c∈labels → first c=second c) (bins : Fin parts → List Nat) :
    markedTowerRefinedOpenPhysicalFold mass rows parts first labels bins=
      markedTowerRefinedOpenPhysicalFold mass rows parts second labels bins := by
  induction labels generalizing bins with
  | nil => rfl
  | cons c rest ih =>
    simp only [markedTowerRefinedOpenPhysicalFold]
    rw [same c (List.mem_cons_self)]
    exact ih (fun x member => same x (List.mem_cons_of_mem c member)) _

/-- The source Counter-item recursion counts ALL independent physical
assignments in every equal-degree class; downstream observations may inspect
all bins jointly and may be signed. -/
theorem marked_tower_refined_open_split_rec_ENTIRE_class_assignments
    {C : Type v} {R : C → Type u} [DecidableEq C]
    (mass : C → Nat) (rows : ∀ c,FiniteListing (R c)) (parts : Nat) (positive : 0<parts)
    (labels : List C) (unique : labels.Nodup) (bins : Fin parts → List Nat)
    (consume : List (List Nat) → Int) :
    ((piCandidates (fun c => (generalPiListing (rows c) (fun _ => finListing parts)).elements)
      (fun _ _ => ⟨0,positive⟩) labels).map (fun assignment => consume
        ((finListing parts).elements.map (fun j => sortedMassList
          (markedTowerRefinedOpenPhysicalFold mass rows parts assignment labels bins j))))).sum =
    markedTowerRefinedOpenSplitObservation
      (markedTowerRefinedOpenSplitRec parts
        (labels.map (fun c => (mass c,(rows c).elements.length))) bins 1) consume := by
  induction labels generalizing bins with
  | nil => simp [piCandidates,markedTowerRefinedOpenPhysicalFold,markedTowerRefinedOpenSplitRec,markedTowerRefinedOpenSplitObservation]
  | cons c rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    let choices := piCandidates (fun x => (generalPiListing (rows x) (fun _ => finListing parts)).elements)
      (fun _ _ => ⟨0,positive⟩) rest
    let selections := generalPiListing (rows c) (fun _ => finListing parts)
    have expanded : ((piCandidates (fun x => (generalPiListing (rows x) (fun _ => finListing parts)).elements)
        (fun _ _ => ⟨0,positive⟩) (c::rest)).map (fun assignment => consume
          ((finListing parts).elements.map (fun j => sortedMassList
            (markedTowerRefinedOpenPhysicalFold mass rows parts assignment (c::rest) bins j))))).sum = (choices.map (fun assignment => (selections.elements.map
        (fun selected => consume ((finListing parts).elements.map (fun j => sortedMassList
          (markedTowerRefinedOpenPhysicalFold mass rows parts assignment rest
            (markedTowerRefinedOpenBinUpdate bins (mass c) (selfcorePhysicalHistogram (rows c) parts selected)) j))))).sum)).sum := by
      change ((choices.flatMap (fun assignment => selections.elements.map (fun selected => piSet assignment c selected))).map
        (fun assignment => consume ((finListing parts).elements.map (fun j => sortedMassList
          (markedTowerRefinedOpenPhysicalFold mass rows parts assignment (c::rest) bins j))))).sum = _
      rw [flat_map_weight_sum_integer]
      apply congrArg List.sum
      apply List.map_congr_left
      intro assignment _
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro selected _
      simp only [Function.comp_apply,markedTowerRefinedOpenPhysicalFold,pi_set_at]
      rw [marked_tower_refined_open_physical_fold_ENTIRE_agreement mass rows parts
        (piSet assignment c selected) assignment rest (fun x member => pi_set_other _ _ _ x
          (fun same => fresh (same ▸ member)))]
    rw [expanded,sum_map_exchange_integer choices selections.elements _]
    have recursive := congrArg List.sum (List.map_congr_left (l := selections.elements)
      (fun selected _ => ih tail (markedTowerRefinedOpenBinUpdate bins (mass c)
        (selfcorePhysicalHistogram (rows c) parts selected))))
    refine recursive.trans ?_
    rw [marked_tower_refined_histogram_ENTIRE_physical_consumer (rows c) parts positive
      (fun histogram => markedTowerRefinedOpenSplitObservation (markedTowerRefinedOpenSplitRec parts
        (rest.map (fun x => (mass x,(rows x).elements.length)))
        (markedTowerRefinedOpenBinUpdate bins (mass c) histogram) 1) consume)]
    simp only [List.map_cons,markedTowerRefinedOpenSplitRec,markedTowerRefinedOpenSplitObservation,flat_map_weight_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro histogram _
    exact (marked_tower_refined_open_split_rec_ENTIRE_weight parts _ _ _ consume).symm.trans (by simp only [Nat.one_mul]; rfl)

/-- Independent restriction/assembly of actual physical assignments by degree
classes, with both maps retaining every physical position. -/
def markedTowerRefinedOpenClassLabels {R : Type u} {C : Type v} (tag : R → C) (parts : Nat) :
    LabelIso (R → Fin parts) (∀ c,TagFiber tag c → Fin parts) where
  forward assignment := fun _ a => assignment a.val
  backward assignment := fun a => assignment (tag a) ⟨a,rfl⟩
  left_inverse _ := rfl
  right_inverse := by
    intro assignment
    funext c a
    rcases a with ⟨a,same⟩
    cases same
    rfl

theorem marked_tower_refined_physical_histogram_ENTIRE_bin
    {R : Type u} (rows : FiniteListing R) (parts : Nat) (assignment : R → Fin parts) (i : Fin parts) :
    (selfcorePhysicalHistogram rows parts assignment)[i.val]?.getD 0=
      (tagFiberListing rows assignment i).elements.length := by
  have bound : i.val<(selfcorePhysicalHistogram rows parts assignment).length := by
    simpa only [selfcorePhysicalHistogram,List.length_map,fin_listing_length] using i.isLt
  rw [List.getElem?_eq_getElem bound,Option.getD_some]
  simp only [selfcorePhysicalHistogram,List.getElem_map]
  apply congrArg (fun k : Fin parts => (tagFiberListing rows assignment k).elements.length)
  exact (List.getElem_finRange (by simpa only [List.length_finRange] using i.isLt)).trans (Fin.ext rfl)

theorem marked_tower_refined_open_physical_fold_ENTIRE_bins
    {C : Type v} {R : C → Type u} (mass : C → Nat) (rows : ∀ c,FiniteListing (R c))
    (parts : Nat) (assignment : ∀ c,R c → Fin parts) (labels : List C)
    (bins : Fin parts → List Nat) (j : Fin parts) :
    markedTowerRefinedOpenPhysicalFold mass rows parts assignment labels bins j=
      bins j ++ expandMassHistogram labels mass (fun c =>
        (tagFiberListing (rows c) (assignment c) j).elements.length) := by
  induction labels generalizing bins with
  | nil => simp [markedTowerRefinedOpenPhysicalFold,expandMassHistogram]
  | cons c rest ih =>
    simp only [markedTowerRefinedOpenPhysicalFold,ih,markedTowerRefinedOpenBinUpdate,
      marked_tower_refined_physical_histogram_ENTIRE_bin,expandMassHistogram,List.flatMap_cons,List.append_assoc]

noncomputable def markedTowerRefinedPhysicalOpenBins {R : Type u} (rows : FiniteListing R)
    (degree : R → Nat) (parts : Nat) (assignment : R → Fin parts) : List (List Nat) :=
  (finListing parts).elements.map (fun j => sortedMassList
    ((subtypeListing rows (fun a => assignment a=j)).elements.map (fun a => degree a.val)))

theorem marked_tower_refined_open_physical_fold_ENTIRE_original_words
    {R : Type u} {C : Type v} (rows : FiniteListing R) (classes : FiniteListing C)
    (tag : R → C) (mass : C → Nat) (parts : Nat) (assignment : R → Fin parts) :
    ((finListing parts).elements.map (fun j => sortedMassList
      (markedTowerRefinedOpenPhysicalFold mass (tagFiberListing rows tag) parts
        ((markedTowerRefinedOpenClassLabels tag parts).forward assignment) classes.elements (fun _ => []) j)))=
      markedTowerRefinedPhysicalOpenBins rows (fun a => mass (tag a)) parts assignment := by
  apply List.map_congr_left
  intro j _
  rw [marked_tower_refined_open_physical_fold_ENTIRE_bins,List.nil_append]
  have counts : ∀ c,
      (tagFiberListing (tagFiberListing rows tag c)
        ((markedTowerRefinedOpenClassLabels tag parts).forward assignment c) j).elements.length=
      (fiberSelectionVector rows tag (fun a => assignment a=j) c).val := by
    intro c
    exact selection_size_listing (tagFiberListing rows tag c) _
  simp only [counts]
  exact (retained_mass_histogram_sorted rows classes tag mass (fun a => assignment a=j)).symm

/-- Every independent physical assignment is counted by the actual source
item recursion, without assuming a tower grammar or a bounded degree alphabet. -/
theorem marked_tower_refined_open_split_rec_ENTIRE_physical_consumer
    {R : Type u} {C : Type v} (rows : FiniteListing R) (classes : FiniteListing C)
    (tag : R → C) (mass : C → Nat) (parts : Nat) (positive : 0<parts)
    (consume : List (List Nat) → Int) :
    markedTowerRefinedOpenSplitObservation
      (markedTowerRefinedOpenSplitRec parts (classes.elements.map
        (fun c => (mass c,(tagFiberListing rows tag c).elements.length))) (fun _ => []) 1) consume=
      ((generalPiListing rows (fun _ => finListing parts)).elements.map (fun assignment =>
        consume (markedTowerRefinedPhysicalOpenBins rows (fun a => mass (tag a)) parts assignment))).sum := by
  let source := generalPiListing rows (fun _ => finListing parts)
  let target := piListing classes (fun c => generalPiListing (tagFiberListing rows tag c) (fun _ => finListing parts))
    (fun _ _ => ⟨0,positive⟩)
  have transported := weighted_sum_relabel_integer source target (markedTowerRefinedOpenClassLabels tag parts)
    (fun assignment => consume (markedTowerRefinedPhysicalOpenBins rows (fun a => mass (tag a)) parts assignment))
    (fun assignment => consume ((finListing parts).elements.map (fun j => sortedMassList
      (markedTowerRefinedOpenPhysicalFold mass (tagFiberListing rows tag) parts assignment classes.elements (fun _ => []) j))))
    (fun assignment => congrArg consume (marked_tower_refined_open_physical_fold_ENTIRE_original_words
      rows classes tag mass parts assignment).symm)
  exact (transported.trans (marked_tower_refined_open_split_rec_ENTIRE_class_assignments
    mass (tagFiberListing rows tag) parts positive classes.elements classes.nodup (fun _ => []) consume)).symm

noncomputable def markedTowerRefinedPhysicalDegreeClasses {R : Type u} (rows : FiniteListing R) (degree : R → Nat) :
    FiniteListing (FiniteTagImage degree) := sortedMassVertexListing (finiteTagImageListing rows degree) Subtype.val

theorem marked_tower_refined_degree_classes_ENTIRE_sorted_counter
    {R : Type u} (rows : FiniteListing R) (degree : R → Nat) :
    (markedTowerRefinedPhysicalDegreeClasses rows degree).elements.map Subtype.val=
      sortedMassList (uniqueList (rows.elements.map degree)) := by
  rw [markedTowerRefinedPhysicalDegreeClasses,sorted_vertex_masses]
  apply sorted_mass_permutation_equal
  have unique := nodup_map_on (finiteTagImageListing rows degree).nodup
    (fun a _ b _ same => Subtype.ext same)
  apply (List.perm_ext_iff_of_nodup unique (uniqueList_nodup _)).mpr
  intro n
  rw [mem_uniqueList]
  constructor
  · intro member
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp member
    obtain ⟨a,same⟩ := c.property
    exact List.mem_map.mpr ⟨a,rows.complete a,same⟩
  · intro member
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp member
    exact List.mem_map.mpr ⟨finiteTagImageTag degree a,(finiteTagImageListing rows degree).complete _,rfl⟩

theorem marked_tower_refined_degree_classes_ENTIRE_multiplicity
    {R : Type u} (rows : FiniteListing R) (degree : R → Nat) (c : FiniteTagImage degree) :
    (tagFiberListing rows (finiteTagImageTag degree) c).elements.length=(rows.elements.map degree).count c.val := by
  change (subtypeListing rows (fun a => finiteTagImageTag degree a=c)).elements.length=_
  rw [selection_size_listing]
  have same : (fun a => finiteTagImageTag degree a=c)=(fun a => degree a=c.val) := by
    funext a
    apply propext
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  rw [same,selectionSize,list_count_map_nat_indicator]
  rw [sum_map_indicator_filter]
  simp only [Nat.mul_one]
  apply congrArg List.length
  apply List.filter_congr
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]

/-- Counter construction, multiplicities, and ascending item traversal are
joined to the actual physical population rather than a supplied key alphabet. -/
theorem marked_tower_refined_open_splits_ENTIRE_positive_physical_consumer
    {R : Type u} (rows : FiniteListing R) (degree : R → Nat) (parts : Nat) (positive : 0<parts)
    (consume : List (List Nat) → Int) :
    markedTowerRefinedOpenSplitObservation (markedTowerRefinedOpenSplits (rows.elements.map degree) parts) consume=
      ((generalPiListing rows (fun _ => finListing parts)).elements.map (fun assignment =>
        consume (markedTowerRefinedPhysicalOpenBins rows degree parts assignment))).sum := by
  have physical := marked_tower_refined_open_split_rec_ENTIRE_physical_consumer rows
    (markedTowerRefinedPhysicalDegreeClasses rows degree) (finiteTagImageTag degree) Subtype.val parts positive consume
  have items : (markedTowerRefinedPhysicalDegreeClasses rows degree).elements.map
      (fun c => (c.val,(tagFiberListing rows (finiteTagImageTag degree) c).elements.length))=
      markedTowerRefinedDegreeItems (rows.elements.map degree) := by
    simp only [marked_tower_refined_degree_classes_ENTIRE_multiplicity]
    rw [markedTowerRefinedDegreeItems,←marked_tower_refined_degree_classes_ENTIRE_sorted_counter rows degree,List.map_map]
    rfl
  rw [items] at physical
  simpa only [markedTowerRefinedOpenSplits,ite_eq_right (by omega : parts≠0),finiteTagImageTag] using physical

/-- The source's explicit zero-bin branch counts the empty assignment once
and counts no assignment from a nonempty physical population. -/
theorem marked_tower_refined_open_splits_ENTIRE_zero_physical_consumer
    {R : Type u} (rows : FiniteListing R) (degree : R → Nat)
    (consume : List (List Nat) → Int) :
    markedTowerRefinedOpenSplitObservation (markedTowerRefinedOpenSplits (rows.elements.map degree) 0) consume=
      ((generalPiListing rows (fun _ => finListing 0)).elements.map (fun assignment =>
        consume (markedTowerRefinedPhysicalOpenBins rows degree 0 assignment))).sum := by
  have constant : ∀ assignment : R → Fin 0,
      markedTowerRefinedPhysicalOpenBins rows degree 0 assignment=[] := by
    intro assignment
    rfl
  simp only [constant,finite_listing_constant_integer]
  rw [cardinality_pi_general rows (fun _ => ⟨finListing 0⟩)]
  have zero : finiteCardinality ⟨finListing 0⟩=0 :=
    (cardinality_from_listing _ (finListing 0)).trans (fin_listing_length 0)
  simp only [zero]
  cases same : rows.elements with
  | nil => simp [markedTowerRefinedOpenSplits,markedTowerRefinedOpenSplitObservation]
  | cons a rest => simp [markedTowerRefinedOpenSplits,markedTowerRefinedOpenSplitObservation]

/-- All source branches, including parts=0, count every independent physical
assignment, preserving arbitrary signed consumers of all ancestor bins. -/
theorem marked_tower_refined_open_splits_ENTIRE_physical_consumer
    {R : Type u} (rows : FiniteListing R) (degree : R → Nat) (parts : Nat)
    (consume : List (List Nat) → Int) :
    markedTowerRefinedOpenSplitObservation (markedTowerRefinedOpenSplits (rows.elements.map degree) parts) consume=
      ((generalPiListing rows (fun _ => finListing parts)).elements.map (fun assignment =>
        consume (markedTowerRefinedPhysicalOpenBins rows degree parts assignment))).sum := by
  cases parts with
  | zero => exact marked_tower_refined_open_splits_ENTIRE_zero_physical_consumer rows degree consume
  | succ parts => exact marked_tower_refined_open_splits_ENTIRE_positive_physical_consumer rows degree _ (by omega) consume

theorem marked_tower_refined_degree_items_ENTIRE_permutation
    {first second : List Nat} (same : first.Perm second) :
    markedTowerRefinedDegreeItems first=markedTowerRefinedDegreeItems second := by
  have unique : (uniqueList first).Perm (uniqueList second) := by
    apply (List.perm_ext_iff_of_nodup (uniqueList_nodup _) (uniqueList_nodup _)).mpr
    intro n
    simp only [mem_uniqueList]
    exact same.mem_iff
  have sorted := sorted_mass_permutation_equal unique
  simp only [markedTowerRefinedDegreeItems,sorted,same.count_eq]

theorem marked_tower_refined_open_splits_ENTIRE_permutation
    {first second : List Nat} (same : first.Perm second) (parts : Nat) :
    markedTowerRefinedOpenSplits first parts=markedTowerRefinedOpenSplits second parts := by
  have empty : first=[] ↔ second=[] := by
    constructor <;> intro h
    · have size := same.length_eq
      rw [h] at size
      exact List.length_eq_zero_iff.mp size.symm
    · have size := same.length_eq
      rw [h] at size
      exact List.length_eq_zero_iff.mp size
  simp only [markedTowerRefinedOpenSplits,marked_tower_refined_degree_items_ENTIRE_permutation same,empty]

/-- Actual open positions of the original physical M graph, retaining labels,
return exclusion, root exclusion, and hierarchy-defined free positions. -/
def MarkedTowerOriginalRefinedOpenPosition {V : Type u} {h r : V}
    (marks children : V → Prop)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) (some r)) :=
  {a : V // some r≠some a ∧ a≠h ∧ ¬(marks a ∨ children a) ∧
    levelActualReturnShot graph.val (some r) a=true}

noncomputable def markedTowerOriginalRefinedOpenPositions {V : Type u} {h r : V}
    (vertices : FiniteListing V) (marks children : V → Prop)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) (some r)) :
    FiniteListing (MarkedTowerOriginalRefinedOpenPosition marks children graph) :=
  subtypeListing vertices _

theorem marked_tower_original_refined_M_ENTIRE_open_physical_word
    {V : Type u} {h r : V} (vertices : FiniteListing V) (marks children : V → Prop)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) (some r)) :
    (markedTowerRefinedOwnOpen (markedTowerOriginalRefinedMOrbitKey vertices marks children graph).2.2).Perm
      ((markedTowerOriginalRefinedOpenPositions vertices marks children graph).elements.map
        (fun a => levelActualNonReturnDegree vertices graph.val (some r) a.val)) := by
  classical
  apply List.perm_iff_count.mpr
  intro degree
  rw [(marked_tower_original_refined_M_ENTIRE_own_degree_routing vertices marks children graph degree).2]
  let rows := markedTowerOriginalRefinedOpenPositions vertices marks children graph
  have counted : (rows.elements.map (fun a => levelActualNonReturnDegree vertices graph.val (some r) a.val)).count degree=
      selectionSize rows.elements (fun a => levelActualNonReturnDegree vertices graph.val (some r) a.val=degree) := by
    rw [list_count_map_nat_indicator,sum_map_indicator_filter]
    simp only [Nat.mul_one,selectionSize]
    apply congrArg List.length
    apply List.filter_congr
    intro a _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
  rw [counted]
  change _=selectionSize (subtypeListing vertices _).elements
    (fun a => levelActualNonReturnDegree vertices graph.val (some r) a.val=degree)
  have restricted := contained_selection_size vertices
    (S := fun a => some r≠some a ∧ a≠h ∧ ¬(marks a ∨ children a) ∧ levelActualReturnShot graph.val (some r) a=true)
    (P := fun a => (some r≠some a ∧ a≠h ∧ ¬(marks a ∨ children a) ∧ levelActualReturnShot graph.val (some r) a=true) ∧
      levelActualNonReturnDegree vertices graph.val (some r) a=degree) (fun _ hit => hit.1)
  have mask : subsetRestriction
      (fun a => some r≠some a ∧ a≠h ∧ ¬(marks a ∨ children a) ∧ levelActualReturnShot graph.val (some r) a=true)
      (fun a => (some r≠some a ∧ a≠h ∧ ¬(marks a ∨ children a) ∧ levelActualReturnShot graph.val (some r) a=true) ∧
        levelActualNonReturnDegree vertices graph.val (some r) a=degree)=
      (fun a => levelActualNonReturnDegree vertices graph.val (some r) a.val=degree) := by
    funext a
    apply propext
    exact ⟨fun hit => hit.2,fun hit => ⟨a.property,hit⟩⟩
  rw [mask] at restricted
  rw [restricted]
  apply congrArg (selectionSize vertices.elements)
  funext a
  apply propext
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨nr,nh,free,d,shot⟩
    exact ⟨⟨nr,nh,free,shot⟩,d⟩
  · rintro ⟨⟨nr,nh,free,shot⟩,d⟩
    exact ⟨nr,nh,free,d,shot⟩

/-- The actual M own_open word is consumed by the literal source allocator on
ALL independently labeled physical positions, including the zero-bin boundary. -/
theorem marked_tower_original_refined_M_ENTIRE_open_splits
    {V : Type u} {h r : V} (vertices : FiniteListing V) (marks children : V → Prop)
    (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) (some r)) (parts : Nat)
    (consume : List (List Nat) → Int) :
    markedTowerRefinedOpenSplitObservation (markedTowerRefinedOpenSplits
      (markedTowerRefinedOwnOpen (markedTowerOriginalRefinedMOrbitKey vertices marks children graph).2.2) parts) consume=
    ((generalPiListing (markedTowerOriginalRefinedOpenPositions vertices marks children graph)
      (fun _ => finListing parts)).elements.map (fun assignment => consume
        (markedTowerRefinedPhysicalOpenBins (markedTowerOriginalRefinedOpenPositions vertices marks children graph)
          (fun a => levelActualNonReturnDegree vertices graph.val (some r) a.val) parts assignment))).sum := by
  rw [marked_tower_refined_open_splits_ENTIRE_permutation
    (marked_tower_original_refined_M_ENTIRE_open_physical_word vertices marks children graph)]
  exact marked_tower_refined_open_splits_ENTIRE_physical_consumer _ _ parts consume

/-- Every literal bin-word key, including an absent key, has exactly the
cardinality of its independent physical assignment fiber. -/
theorem marked_tower_refined_open_splits_ENTIRE_physical_fiber
    {R : Type u} (rows : FiniteListing R) (degree : R → Nat) (parts : Nat)
    (wanted : List (List Nat)) :
    markedTowerRefinedOpenSplitObservation (markedTowerRefinedOpenSplits (rows.elements.map degree) parts)
      (fun bins => if bins=wanted then 1 else 0)=
      (finiteCardinality ⟨subtypeListing (generalPiListing rows (fun _ => finListing parts))
        (fun assignment => markedTowerRefinedPhysicalOpenBins rows degree parts assignment=wanted)⟩ : Int) := by
  exact (marked_tower_refined_open_splits_ENTIRE_physical_consumer rows degree parts _).trans
    ((weighted_subtype_sum_integer _ _ (fun _ => (1 : Int))).symm.trans (finite_listing_ones_integer _))

/-- The total source weight counts every physical assignment, including
empty populations and zero bins, with the expected parts^number-of-positions. -/
theorem marked_tower_refined_open_splits_ENTIRE_total_weight
    {R : Type u} (rows : FiniteListing R) (degree : R → Nat) (parts : Nat) :
    markedTowerRefinedOpenSplitObservation (markedTowerRefinedOpenSplits (rows.elements.map degree) parts)
      (fun _ => 1)=(parts^rows.elements.length : Nat) := by
  rw [marked_tower_refined_open_splits_ENTIRE_physical_consumer,finite_listing_ones_integer,
    cardinality_pi_general rows (fun _ => ⟨finListing parts⟩)]
  have each : finiteCardinality ⟨finListing parts⟩=parts :=
    (cardinality_from_listing _ (finListing parts)).trans (fin_listing_length parts)
  simp only [each,list_product_constant_nat]

/-- Literal cached M rows and their open_splits product weights count the
ENTIRE original physical M graph/ancestor-bin assignment stock. All hard/root
shooters, child degree/return pairs, and settled words remain available to an
arbitrary signed downstream W consumer. No supplied grammar or alphabet. -/
theorem marked_tower_refined_M_orbit_cached_ENTIRE_W_open_splits
    {V : Type u} {h r : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (parts : Nat) (consume : Nat → List (Nat×Bool) → List Nat → List (List Nat) → Int) :
    weightedTableObservation (markedTowerRefinedMOrbitCached (vertices.elements.length-1)
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache).1
      (fun key => markedTowerRefinedOpenSplitObservation
        (markedTowerRefinedOpenSplits (markedTowerRefinedOwnOpen key.2.2) parts)
        (consume key.1 key.2.1 (markedTowerRefinedOwnSettled key.2.2)))=
      ((levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) (some r)).elements.map
        (fun graph => ((generalPiListing (markedTowerOriginalRefinedOpenPositions vertices marks children graph)
          (fun _ => finListing parts)).elements.map (fun assignment => consume
          (markedTowerFlatRefinedHardShooters vertices graph.val h marks (some r)+bitValue (levelActualReturnShot graph.val (some r) h))
          (markedTowerFlatRefinedChildWord vertices graph.val h children (some r))
          (markedTowerRefinedOwnSettled (markedTowerFlatRefinedFreeWord vertices graph.val h (fun a => marks a ∨ children a) (some r)))
          (markedTowerRefinedPhysicalOpenBins (markedTowerOriginalRefinedOpenPositions vertices marks children graph)
            (fun a => levelActualNonReturnDegree vertices graph.val (some r) a.val) parts assignment))).sum)).sum := by
  refine (marked_tower_refined_M_orbit_cached_ENTIRE_W_own_routing vertices colors cache valid
    (fun hard child settled degrees => markedTowerRefinedOpenSplitObservation
      (markedTowerRefinedOpenSplits degrees parts) (consume hard child settled))).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro graph _
  exact marked_tower_original_refined_M_ENTIRE_open_splits vertices marks children graph parts _

abbrev MarkedTowerRefinedWOwnKey := Nat × List (Nat×Bool) × List Nat × List (List Nat)

/-- Independent physical stock: an original M graph and a bin for each of its
actual open positions. This stock is defined without the source allocator. -/
def MarkedTowerOriginalRefinedWOwnStock {V : Type u} (h r : V)
    (marks children : V → Prop) (parts : Nat) :=
  (graph : LevelMarkedFlatGraph V h (fun a => marks a ∨ children a) (some r)) ×
    (MarkedTowerOriginalRefinedOpenPosition marks children graph → Fin parts)

noncomputable def markedTowerOriginalRefinedWOwnStockListing {V : Type u} {h r : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (parts : Nat) :
    FiniteListing (MarkedTowerOriginalRefinedWOwnStock h r marks children parts) :=
  sigmaListing (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) (some r))
    (fun graph => generalPiListing (markedTowerOriginalRefinedOpenPositions vertices marks children graph)
      (fun _ => finListing parts))

noncomputable def markedTowerOriginalRefinedWOwnKey {V : Type u} {h r : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (parts : Nat)
    (stock : MarkedTowerOriginalRefinedWOwnStock h r marks children parts) : MarkedTowerRefinedWOwnKey :=
  let key := markedTowerOriginalRefinedMOrbitKey vertices marks children stock.1
  (key.1,key.2.1,markedTowerRefinedOwnSettled key.2.2,
    markedTowerRefinedPhysicalOpenBins (markedTowerOriginalRefinedOpenPositions vertices marks children stock.1)
      (fun a => levelActualNonReturnDegree vertices stock.1.val (some r) a.val) parts stock.2)

/-- The whole cached M/open_splits consumer equals the independent physical
joint stock, retaining every downstream W coordinate and signed observation. -/
theorem marked_tower_refined_M_orbit_cached_ENTIRE_W_open_stock
    {V : Type u} {h r : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (parts : Nat) (consume : MarkedTowerRefinedWOwnKey → Int) :
    weightedTableObservation (markedTowerRefinedMOrbitCached (vertices.elements.length-1)
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache).1
      (fun key => markedTowerRefinedOpenSplitObservation
        (markedTowerRefinedOpenSplits (markedTowerRefinedOwnOpen key.2.2) parts)
        (fun bins => consume (key.1,key.2.1,markedTowerRefinedOwnSettled key.2.2,bins)))=
      ((markedTowerOriginalRefinedWOwnStockListing (h := h) (r := r) vertices marks children parts).elements.map
        (fun stock => consume (markedTowerOriginalRefinedWOwnKey vertices marks children parts stock))).sum := by
  refine (marked_tower_refined_M_orbit_cached_ENTIRE_W_open_splits vertices colors cache valid parts
    (fun hard child settled bins => consume (hard,child,settled,bins))).trans ?_
  exact (weighted_sigma_sum_integer
    (levelMarkedFlatGraphListing vertices h (fun a => marks a ∨ children a) (some r))
    (fun graph => generalPiListing (markedTowerOriginalRefinedOpenPositions vertices marks children graph)
      (fun _ => finListing parts))
    (fun stock => consume (markedTowerOriginalRefinedWOwnKey vertices marks children parts stock))).symm

/-- Every complete W-own key, whether present or absent, has the exact count
of original graph/physical ancestor-bin assignments in its independent fiber. -/
theorem marked_tower_refined_M_orbit_cached_ENTIRE_W_open_stock_fiber
    {V : Type u} {h r : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (parts : Nat) (wanted : MarkedTowerRefinedWOwnKey) :
    weightedTableObservation (markedTowerRefinedMOrbitCached (vertices.elements.length-1)
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache).1
      (fun key => markedTowerRefinedOpenSplitObservation
        (markedTowerRefinedOpenSplits (markedTowerRefinedOwnOpen key.2.2) parts)
        (fun bins => if (key.1,key.2.1,markedTowerRefinedOwnSettled key.2.2,bins)=wanted then 1 else 0))=
      (finiteCardinality ⟨subtypeListing (markedTowerOriginalRefinedWOwnStockListing (h := h) (r := r) vertices marks children parts)
        (fun stock => markedTowerOriginalRefinedWOwnKey vertices marks children parts stock=wanted)⟩ : Int) := by
  refine (marked_tower_refined_M_orbit_cached_ENTIRE_W_open_stock vertices colors cache valid parts
    (fun key => if key=wanted then 1 else 0)).trans ?_
  exact (weighted_subtype_sum_integer
    (markedTowerOriginalRefinedWOwnStockListing (h := h) (r := r) vertices marks children parts)
    (fun stock => markedTowerOriginalRefinedWOwnKey vertices marks children parts stock=wanted)
    (fun _ => (1 : Int))).symm.trans (finite_listing_ones_integer _)

end ReducibleFlow.Formal


/-! Literal degree_lift and the physical all-pass-bin source consumer. -/

namespace ReducibleFlow.Formal
open Classical
universe u v w

/-- Literal interleaved factorial-division/binomial-power loop in
_ttd_degree_lift; the accumulated integer is retained at every step. -/
def markedTowerRefinedDegreeLiftWeightLoop (targets : Nat) : List (Nat×Nat) → Nat → Nat
  | [],weight => weight
  | (count,j)::rest,weight => markedTowerRefinedDegreeLiftWeightLoop targets rest
      ((weight/Factorial count)*Binomial targets j^count)

theorem marked_tower_refined_degree_lift_weight_ENTIRE_factorial_loop
    (targets : Nat) (items : List (Nat×Nat)) (scale : Nat) :
    markedTowerRefinedDegreeLiftWeightLoop targets items (scale*Factorial (items.map Prod.fst).sum)=
      scale*numericSequentialMultinomial (items.map Prod.fst).sum (items.map Prod.fst)*
        (items.map (fun row => Binomial targets row.2^row.1)).prod := by
  induction items generalizing scale with
  | nil => simp [markedTowerRefinedDegreeLiftWeightLoop,Factorial,numericSequentialMultinomial]
  | cons row rest ih =>
    rcases row with ⟨count,j⟩
    simp only [List.map_cons,List.sum_cons,List.prod_cons]
    have fact := binomial_factorial_identity (count+(rest.map Prod.fst).sum) count (by omega)
    have remain : count+(rest.map Prod.fst).sum-count=(rest.map Prod.fst).sum := by omega
    rw [remain] at fact
    have division : (scale*Factorial (count+(rest.map Prod.fst).sum))/Factorial count=
        scale*Binomial (count+(rest.map Prod.fst).sum) count*Factorial (rest.map Prod.fst).sum := by
      rw [←fact]
      have arrange : scale*(Binomial (count+(rest.map Prod.fst).sum) count*Factorial count*Factorial (rest.map Prod.fst).sum)=
          (scale*Binomial (count+(rest.map Prod.fst).sum) count*Factorial (rest.map Prod.fst).sum)*Factorial count := by ac_rfl
      rw [arrange,Nat.mul_div_cancel _ (factorial_positive count)]
    simp only [markedTowerRefinedDegreeLiftWeightLoop,division]
    have arrange : scale*Binomial (count+(rest.map Prod.fst).sum) count*Factorial (rest.map Prod.fst).sum*Binomial targets j^count=
        (scale*Binomial (count+(rest.map Prod.fst).sum) count*Binomial targets j^count)*Factorial (rest.map Prod.fst).sum := by ac_rfl
    rw [arrange,ih]
    simp only [numericSequentialMultinomial,remain]
    ac_rfl

/-- The literal increasing range(jmin,v+1), represented by its finite indices. -/
def markedTowerRefinedDegreeLiftChoices (targets minimum : Nat) : List Nat :=
  (finListing (targets+1-minimum)).elements.map (fun j => minimum+j.val)

def markedTowerRefinedDegreeLiftHistogramPairs (targets minimum : Nat) (histogram : List Nat) : List (Nat×Nat) :=
  histogram.zip (markedTowerRefinedDegreeLiftChoices targets minimum)

def markedTowerRefinedDegreeLiftHistogramWord (degree targets minimum : Nat) (histogram : List Nat) : List Nat :=
  (markedTowerRefinedDegreeLiftHistogramPairs targets minimum histogram).flatMap
    (fun row => List.replicate row.1 (degree+row.2))

def markedTowerRefinedDegreeLiftHistogramWeight (count targets minimum : Nat) (histogram : List Nat) : Nat :=
  markedTowerRefinedDegreeLiftWeightLoop targets
    (markedTowerRefinedDegreeLiftHistogramPairs targets minimum histogram) (Factorial count)

/-- _sc_hists option order, literal zip, factorial divisions and dictionary +=. -/
def markedTowerRefinedDegreeLiftOptions (degree count targets minimum : Nat) : FiniteWeightedTable (List Nat) :=
  weightedTableCoalesce ((standaloneValidHeaderSelfcoreHists count (targets+1-minimum)).map
    (fun histogram => (markedTowerRefinedDegreeLiftHistogramWord degree targets minimum histogram,
      (markedTowerRefinedDegreeLiftHistogramWeight count targets minimum histogram : Int))))

/-- One original Counter-class iteration of states -> nxt, preserving all
collisions through the literal dictionary addition. -/
def markedTowerRefinedDegreeLiftStep (targets minimum : Nat)
    (states : FiniteWeightedTable (List Nat)) (item : Nat×Nat) : FiniteWeightedTable (List Nat) :=
  weightedTableCoalesce (states.flatMap (fun prior =>
    (markedTowerRefinedDegreeLiftOptions item.1 item.2 targets minimum).map
      (fun add => (sortedMassList (prior.1++add.1),prior.2*add.2))))

noncomputable def markedTowerRefinedDegreeLift (degrees : List Nat) (targets minimum : Nat) : FiniteWeightedTable (List Nat) :=
  if degrees=[] then [([],1)] else if targets+1-minimum=0 then [] else
    (markedTowerRefinedDegreeItems degrees).foldl (markedTowerRefinedDegreeLiftStep targets minimum) [([],1)]

theorem marked_tower_refined_histogram_ENTIRE_index_word
    (histogram : List Nat) (parts : Nat) (size : histogram.length=parts) :
    (finListing parts).elements.map (fun j => histogram[j.val]?.getD 0)=histogram := by
  apply List.ext_getElem
  · simp only [List.length_map,fin_listing_length,size]
  · intro i before beforeRow
    simp only [finListing,List.getElem_map,List.getElem_finRange,Fin.val_cast,
      List.getElem?_eq_getElem beforeRow,Option.getD_some]

theorem marked_tower_refined_zip_ENTIRE_same_indices {A : Type u} (items : List A) :
    items.zip items=items.map (fun a => (a,a)) := by
  induction items with
  | nil => rfl
  | cons a rest ih => simp only [List.zip_cons_cons,List.map_cons,ih]

theorem marked_tower_refined_degree_lift_histogram_ENTIRE_pairs
    (targets minimum : Nat) (histogram : List Nat) (size : histogram.length=targets+1-minimum) :
    markedTowerRefinedDegreeLiftHistogramPairs targets minimum histogram=
      (finListing (targets+1-minimum)).elements.map
        (fun j => (histogram[j.val]?.getD 0,minimum+j.val)) := by
  unfold markedTowerRefinedDegreeLiftHistogramPairs markedTowerRefinedDegreeLiftChoices
  conv => lhs; arg 1; rw [←marked_tower_refined_histogram_ENTIRE_index_word histogram _ size]
  rw [List.zip_map,marked_tower_refined_zip_ENTIRE_same_indices,List.map_map]
  rfl

theorem marked_tower_refined_degree_lift_histogram_ENTIRE_multinomial_weight
    (count targets minimum : Nat) (histogram : List Nat)
    (size : histogram.length=targets+1-minimum) (total : histogram.sum=count) :
    markedTowerRefinedDegreeLiftHistogramWeight count targets minimum histogram=
      standaloneValidHeaderSelfcoreHistWeight count histogram*
        ((finListing (targets+1-minimum)).elements.map
          (fun j => Binomial targets (minimum+j.val)^(histogram[j.val]?.getD 0))).prod := by
  have pairs := marked_tower_refined_degree_lift_histogram_ENTIRE_pairs targets minimum histogram size
  have first : (markedTowerRefinedDegreeLiftHistogramPairs targets minimum histogram).map Prod.fst=histogram := by
    rw [pairs,List.map_map]
    exact marked_tower_refined_histogram_ENTIRE_index_word histogram _ size
  have loop := marked_tower_refined_degree_lift_weight_ENTIRE_factorial_loop targets
    (markedTowerRefinedDegreeLiftHistogramPairs targets minimum histogram) 1
  simp only [first,total,Nat.one_mul] at loop
  rw [markedTowerRefinedDegreeLiftHistogramWeight,loop,
    standalone_valid_header_selfcore_hist_weight_actual_multinomial,pairs,List.map_map]
  rfl

theorem marked_tower_refined_assignment_ENTIRE_sorted_histogram
    {R : Type u} {C : Type v} (rows : FiniteListing R) (classes : FiniteListing C)
    (tag : R → C) (mass : C → Nat) :
    sortedMassList (rows.elements.map (fun a => mass (tag a)))=
      sortedMassList (expandMassHistogram classes.elements mass
        (fun c => (tagFiberListing rows tag c).elements.length)) := by
  classical
  apply sorted_mass_permutation_equal
  apply List.perm_iff_count.mpr
  intro degree
  rw [list_count_map_nat_indicator,expand_mass_histogram_count]
  have grouped := finite_weighted_grouping rows.elements classes tag
    (fun c => if mass c=degree then 1 else 0)
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  have count := selection_size_listing rows (fun a => tag a=c)
  change (tagFiberListing rows tag c).elements.length=
    (rows.elements.filter (fun a => decide (tag a=c))).length at count
  rw [←count]
  by_cases hit : mass c=degree <;> simp only [hit,ite_true,ite_false,Nat.mul_one,Nat.mul_zero]

theorem marked_tower_refined_degree_lift_histogram_ENTIRE_assignment_word
    {R : Type u} (rows : FiniteListing R) (degree targets minimum : Nat)
    (assignment : R → Fin (targets+1-minimum)) :
    sortedMassList (markedTowerRefinedDegreeLiftHistogramWord degree targets minimum
      (selfcorePhysicalHistogram rows (targets+1-minimum) assignment))=
      sortedMassList (rows.elements.map (fun a => degree+(minimum+(assignment a).val))) := by
  rw [markedTowerRefinedDegreeLiftHistogramWord,
    marked_tower_refined_degree_lift_histogram_ENTIRE_pairs targets minimum _
      (by simp only [selfcorePhysicalHistogram,List.length_map,fin_listing_length]),List.flatMap_map]
  simp only [marked_tower_refined_physical_histogram_ENTIRE_bin]
  exact (marked_tower_refined_assignment_ENTIRE_sorted_histogram rows (finListing _)
    assignment (fun j => degree+(minimum+j.val))).symm

/-- The source histogram options count every physical cardinality assignment
with its independent target-subset binomial weight; no bounded degree alphabet. -/
theorem marked_tower_refined_degree_lift_options_ENTIRE_cardinality_consumer
    {R : Type u} (rows : FiniteListing R) (degree targets minimum : Nat)
    (positive : 0<targets+1-minimum) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedDegreeLiftOptions degree rows.elements.length targets minimum)
      (fun word => consume (sortedMassList word))=
      ((generalPiListing rows (fun _ => finListing (targets+1-minimum))).elements.map (fun assignment =>
        ((rows.elements.map (fun a => (Binomial targets (minimum+(assignment a).val) : Int))).prod)*
          consume (sortedMassList (rows.elements.map (fun a => degree+(minimum+(assignment a).val)))))).sum := by
  have grouped := marked_tower_refined_histogram_ENTIRE_physical_consumer rows (targets+1-minimum) positive
    (fun histogram => (((finListing (targets+1-minimum)).elements.map
      (fun j => Binomial targets (minimum+j.val)^(histogram[j.val]?.getD 0))).prod : Nat)*
        consume (sortedMassList (markedTowerRefinedDegreeLiftHistogramWord degree targets minimum histogram)))
  have physical : ∀ assignment : R → Fin (targets+1-minimum),
      (((finListing (targets+1-minimum)).elements.map
        (fun j => Binomial targets (minimum+j.val)^((selfcorePhysicalHistogram rows (targets+1-minimum) assignment)[j.val]?.getD 0))).prod : Int)*
          consume (sortedMassList (markedTowerRefinedDegreeLiftHistogramWord degree targets minimum
            (selfcorePhysicalHistogram rows (targets+1-minimum) assignment)))=
      ((rows.elements.map (fun a => (Binomial targets (minimum+(assignment a).val) : Int))).prod)*
          consume (sortedMassList (rows.elements.map (fun a => degree+(minimum+(assignment a).val)))) := by
    intro assignment
    rw [marked_tower_refined_degree_lift_histogram_ENTIRE_assignment_word]
    apply congrArg (fun weight : Int => weight*consume _)
    rw [product_map_nat_cast]
    apply congrArg (fun n : Nat => (n : Int))
    have regroup := color_population_product_by_vector rows (finListing _) assignment
      (fun j => Binomial targets (minimum+j.val))
    simp only [←marked_tower_refined_physical_histogram_ENTIRE_bin,
      colorPopulationVector] at regroup ⊢
    exact regroup.symm
  have left := congrArg List.sum (List.map_congr_left
    (l := (generalPiListing rows (fun _ => finListing (targets+1-minimum))).elements)
    (fun assignment _ => physical assignment))
  refine Eq.trans ?_ (grouped.symm.trans left)
  rw [markedTowerRefinedDegreeLiftOptions,weighted_table_coalesce_observation,weightedTableObservation,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro histogram member
  obtain ⟨size,total⟩ := (standalone_valid_header_selfcore_hists_positive_mem _ _ positive histogram).mp member
  simp only [Function.comp_def]
  rw [marked_tower_refined_degree_lift_histogram_ENTIRE_multinomial_weight _ _ _ histogram size total,Int.natCast_mul]
  exact Int.mul_assoc _ _ _

/-- An independent subset of the actual target population with the literal
jmin lower bound. Neither its membership nor its cardinality is a degree grammar. -/
abbrev MarkedTowerRefinedDegreeSubset {T : Type w} (targets : FiniteListing T) (minimum : Nat) :=
  {selected : T → Prop // minimum ≤ selectionSize targets.elements selected}

noncomputable def markedTowerRefinedDegreeSubsetListing {T : Type w}
    (targets : FiniteListing T) (minimum : Nat) :
    FiniteListing (MarkedTowerRefinedDegreeSubset targets minimum) :=
  subtypeListing (predicateListing targets.elements targets.complete) _

noncomputable def markedTowerRefinedDegreeSubsetTag {T : Type w} (targets : FiniteListing T) (minimum : Nat)
    (selected : MarkedTowerRefinedDegreeSubset targets minimum) : Fin (targets.elements.length+1-minimum) :=
  ⟨selectionSize targets.elements selected.val-minimum,by
    have bound := selection_size_bound targets.elements selected.val
    have lower := selected.property
    omega⟩

def markedTowerRefinedDegreeSubsetSizeLabels {T : Type w} (targets : FiniteListing T)
    (minimum : Nat) (j : Fin (targets.elements.length+1-minimum)) :
    LabelIso (TagFiber (markedTowerRefinedDegreeSubsetTag targets minimum) j)
      {selected : T → Prop // selectionSize targets.elements selected=minimum+j.val} where
  forward selected := ⟨selected.val.val,by
    have same := congrArg Fin.val selected.property
    change selectionSize targets.elements selected.val.val-minimum=j.val at same
    have lower := selected.val.property
    omega⟩
  backward selected := ⟨⟨selected.val,by have := selected.property; omega⟩,by
    apply Fin.ext
    change selectionSize targets.elements selected.val-minimum=j.val
    have := selected.property
    omega⟩
  left_inverse selected := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inverse selected := by apply Subtype.ext; rfl

theorem marked_tower_refined_degree_subset_ENTIRE_size_fiber
    {T : Type w} (targets : FiniteListing T) (minimum : Nat)
    (j : Fin (targets.elements.length+1-minimum)) :
    ((markedTowerRefinedDegreeSubsetListing targets minimum).elements.map
      (fun selected => @ite Int (markedTowerRefinedDegreeSubsetTag targets minimum selected=j) (Classical.propDecidable _) 1 0)).sum=
      (Binomial targets.elements.length (minimum+j.val) : Int) := by
  classical
  rw [←@weighted_subtype_sum_integer _ (markedTowerRefinedDegreeSubsetListing targets minimum)
    (fun selected => markedTowerRefinedDegreeSubsetTag targets minimum selected=j)
    (fun _ => Classical.propDecidable _) (fun _ => 1),
    finite_listing_ones_integer]
  have iso := markedTowerRefinedDegreeSubsetSizeLabels targets minimum j
  have count := cardinality_bijection
    ⟨tagFiberListing (markedTowerRefinedDegreeSubsetListing targets minimum)
      (markedTowerRefinedDegreeSubsetTag targets minimum) j⟩
    ⟨subsetSizeListing targets (minimum+j.val)⟩
    iso.forward iso.backward iso.left_inverse iso.right_inverse
  change (finiteCardinality ⟨tagFiberListing (markedTowerRefinedDegreeSubsetListing targets minimum)
    (markedTowerRefinedDegreeSubsetTag targets minimum) j⟩ : Int)=_
  rw [count,finite_subset_size_count]

/-- Each literal degree-class option counts ALL independent actual target
subsets at its physical positions, including absent output degree words. -/
theorem marked_tower_refined_degree_lift_options_ENTIRE_subset_consumer
    {R : Type u} {T : Type w} (rows : FiniteListing R) (targets : FiniteListing T)
    (degree minimum : Nat) (positive : 0<targets.elements.length+1-minimum)
    (consume : List Nat → Int) :
    weightedTableObservation
      (markedTowerRefinedDegreeLiftOptions degree rows.elements.length targets.elements.length minimum)
      (fun word => consume (sortedMassList word))=
      ((generalPiListing rows (fun _ => markedTowerRefinedDegreeSubsetListing targets minimum)).elements.map
        (fun choices => consume (sortedMassList (rows.elements.map
          (fun a => degree+selectionSize targets.elements (choices a).val))))).sum := by
  classical
  have grouped := weighted_pi_tag_grouping_integer rows
    (fun _ => markedTowerRefinedDegreeSubsetListing targets minimum)
    (fun _ => finListing (targets.elements.length+1-minimum))
    (fun _ => markedTowerRefinedDegreeSubsetTag targets minimum) (fun _ _ => 1)
    (fun assignment => consume (sortedMassList (rows.elements.map
      (fun a => degree+(minimum+(assignment a).val)))))
  dsimp only at grouped
  have coefficients : ∀ g : R → Fin (targets.elements.length+1-minimum),
      (rows.elements.map (fun a => ((markedTowerRefinedDegreeSubsetListing targets minimum).elements.map
        (fun b => @ite Int (markedTowerRefinedDegreeSubsetTag targets minimum b=g a) (Classical.propDecidable _) 1 0)).sum)).prod=
      (rows.elements.map (fun a => (Binomial targets.elements.length (minimum+(g a).val) : Int))).prod := by
    intro g
    apply congrArg List.prod
    apply List.map_congr_left
    intro a _
    exact marked_tower_refined_degree_subset_ENTIRE_size_fiber targets minimum (g a)
  have counted := congrArg List.sum (List.map_congr_left
    (l := (generalPiListing rows (fun _ => finListing (targets.elements.length+1-minimum))).elements)
    (fun g _ => congrArg (fun weight : Int => weight*consume (sortedMassList
      (rows.elements.map (fun a => degree+(minimum+(g a).val)))) ) (coefficients g)))
  have direct : ∀ choices : R → MarkedTowerRefinedDegreeSubset targets minimum,
      (rows.elements.map (fun _ => (1 : Int))).prod *
        consume (sortedMassList (rows.elements.map (fun a =>
          degree+(minimum+(markedTowerRefinedDegreeSubsetTag targets minimum (choices a)).val))))=
      consume (sortedMassList (rows.elements.map
        (fun a => degree+selectionSize targets.elements (choices a).val))) := by
    intro choices
    have ones : (rows.elements.map (fun _ => (1 : Int))).prod=1 := by
      induction rows.elements with
      | nil => rfl
      | cons a rest ih => simpa only [List.map_cons,List.prod_cons,Int.one_mul] using ih
    rw [ones,Int.one_mul]
    apply congrArg consume
    apply congrArg sortedMassList
    apply List.map_congr_left
    intro a _
    change degree+(minimum+(selectionSize targets.elements (choices a).val-minimum))=_
    have := (choices a).property
    omega
  exact (marked_tower_refined_degree_lift_options_ENTIRE_cardinality_consumer rows degree
    targets.elements.length minimum positive consume).trans
      ((grouped.trans counted).symm.trans (congrArg List.sum (List.map_congr_left (fun choices _ => direct choices))))

theorem marked_tower_refined_degree_lift_ENTIRE_sort_right (prior word : List Nat) :
    sortedMassList (prior++sortedMassList word)=sortedMassList (prior++word) :=
  sorted_mass_permutation_equal ((List.Perm.refl prior).append (sorted_mass_list_permutation word))

theorem marked_tower_refined_degree_lift_ENTIRE_sort_left (prior word : List Nat) :
    sortedMassList (sortedMassList prior++word)=sortedMassList (prior++word) :=
  sorted_mass_permutation_equal ((sorted_mass_list_permutation prior).append (List.Perm.refl word))

/-- The exact states/opts/nxt dictionary iteration preserves all independent
subset choices, including every collision of the sorted degree word. -/
theorem marked_tower_refined_degree_lift_step_ENTIRE_subset_consumer
    {R : Type u} {T : Type w} (rows : FiniteListing R) (targets : FiniteListing T)
    (degree minimum : Nat) (positive : 0<targets.elements.length+1-minimum)
    (states : FiniteWeightedTable (List Nat)) (consume : List Nat → Int) :
    weightedTableObservation
      (markedTowerRefinedDegreeLiftStep targets.elements.length minimum states (degree,rows.elements.length)) consume=
      weightedTableObservation states (fun prior =>
        ((generalPiListing rows (fun _ => markedTowerRefinedDegreeSubsetListing targets minimum)).elements.map
          (fun choices => consume (sortedMassList (prior++rows.elements.map
            (fun a => degree+selectionSize targets.elements (choices a).val))))).sum) := by
  rw [markedTowerRefinedDegreeLiftStep,weighted_table_coalesce_observation,
    weightedTableObservation,flat_map_weight_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro prior _
  rw [List.map_map]
  have options := marked_tower_refined_degree_lift_options_ENTIRE_subset_consumer rows targets degree minimum positive
    (fun word => consume (sortedMassList (prior.1++word)))
  simp only [marked_tower_refined_degree_lift_ENTIRE_sort_right] at options
  have factor : ((markedTowerRefinedDegreeLiftOptions degree rows.elements.length targets.elements.length minimum).map
      (fun add => prior.2*add.2*consume (sortedMassList (prior.1++add.1)))).sum=
      prior.2*weightedTableObservation
        (markedTowerRefinedDegreeLiftOptions degree rows.elements.length targets.elements.length minimum)
        (fun word => consume (sortedMassList (prior.1++word))) := by
    simp only [Int.mul_assoc,weightedTableObservation]
    exact sum_map_mul_left_integer _ _ _
  exact factor.trans (congrArg (fun n : Int => prior.2*n) options)

noncomputable def markedTowerRefinedDegreePhysicalFold
    {C : Type v} {R : C → Type u} {T : Type w}
    (mass : C → Nat) (rows : ∀ c,FiniteListing (R c)) (targets : FiniteListing T)
    (minimum : Nat) (choices : ∀ c,R c → MarkedTowerRefinedDegreeSubset targets minimum) :
    List C → List Nat → List Nat
  | [],prior => prior
  | c::rest,prior => markedTowerRefinedDegreePhysicalFold mass rows targets minimum choices rest
      (sortedMassList (prior++(rows c).elements.map
        (fun a => mass c+selectionSize targets.elements (choices c a).val)))

theorem marked_tower_refined_degree_physical_fold_ENTIRE_agreement
    {C : Type v} {R : C → Type u} {T : Type w}
    (mass : C → Nat) (rows : ∀ c,FiniteListing (R c)) (targets : FiniteListing T)
    (minimum : Nat) (first second : ∀ c,R c → MarkedTowerRefinedDegreeSubset targets minimum)
    (labels : List C) (same : ∀ c,c∈labels → first c=second c) (prior : List Nat) :
    markedTowerRefinedDegreePhysicalFold mass rows targets minimum first labels prior=
      markedTowerRefinedDegreePhysicalFold mass rows targets minimum second labels prior := by
  induction labels generalizing prior with
  | nil => rfl
  | cons c rest ih =>
    simp only [markedTowerRefinedDegreePhysicalFold,same c List.mem_cons_self]
    exact ih (fun x member => same x (List.mem_cons_of_mem c member)) _

/-- The entire class fold, not merely one histogram, counts all independent
physical subset choices. The original dictionary order and running state survive. -/
theorem marked_tower_refined_degree_lift_fold_ENTIRE_class_consumer
    {C : Type v} {R : C → Type u} {T : Type w} [DecidableEq C]
    (mass : C → Nat) (rows : ∀ c,FiniteListing (R c)) (targets : FiniteListing T)
    (minimum : Nat) (positive : 0<targets.elements.length+1-minimum)
    (defaultChoice : MarkedTowerRefinedDegreeSubset targets minimum)
    (labels : List C) (unique : labels.Nodup)
    (states : FiniteWeightedTable (List Nat)) (consume : List Nat → Int) :
    weightedTableObservation
      ((labels.map (fun c => (mass c,(rows c).elements.length))).foldl
        (markedTowerRefinedDegreeLiftStep targets.elements.length minimum) states) consume=
      weightedTableObservation states (fun prior =>
        ((piCandidates (fun c => (generalPiListing (rows c)
          (fun _ => markedTowerRefinedDegreeSubsetListing targets minimum)).elements)
          (fun _ _ => defaultChoice) labels).map (fun choices => consume
            (markedTowerRefinedDegreePhysicalFold mass rows targets minimum choices labels prior))).sum) := by
  induction labels generalizing states with
  | nil => simp [piCandidates,markedTowerRefinedDegreePhysicalFold]
  | cons c rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rw [List.map_cons,List.foldl_cons,ih tail,
      marked_tower_refined_degree_lift_step_ENTIRE_subset_consumer (rows c) targets (mass c) minimum positive]
    unfold weightedTableObservation
    apply congrArg List.sum
    apply List.map_congr_left
    intro prior _
    apply congrArg (fun n : Int => prior.2*n)
    dsimp only
    rw [sum_map_exchange_integer]
    simp only [piCandidates,flat_map_weight_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro choices _
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    simp only [Function.comp_apply,markedTowerRefinedDegreePhysicalFold,pi_set_at]
    exact congrArg consume (marked_tower_refined_degree_physical_fold_ENTIRE_agreement
      mass rows targets minimum choices (piSet choices c selected) rest
        (fun x member => (pi_set_other choices c selected x (fun same => fresh (same ▸ member))).symm) _)

theorem marked_tower_refined_degree_physical_fold_ENTIRE_sorted_union
    {C : Type v} {R : C → Type u} {T : Type w}
    (mass : C → Nat) (rows : ∀ c,FiniteListing (R c)) (targets : FiniteListing T)
    (minimum : Nat) (choices : ∀ c,R c → MarkedTowerRefinedDegreeSubset targets minimum)
    (labels : List C) (prior : List Nat) (ordered : sortedMassList prior=prior) :
    markedTowerRefinedDegreePhysicalFold mass rows targets minimum choices labels prior=
      sortedMassList (prior++labels.flatMap (fun c => (rows c).elements.map
        (fun a => mass c+selectionSize targets.elements (choices c a).val))) := by
  induction labels generalizing prior with
  | nil => simpa only [markedTowerRefinedDegreePhysicalFold,List.flatMap_nil,List.append_nil] using ordered.symm
  | cons c rest ih =>
    rw [markedTowerRefinedDegreePhysicalFold,ih _
      (sorted_mass_permutation_equal (sorted_mass_list_permutation _)),
      marked_tower_refined_degree_lift_ENTIRE_sort_left]
    simp only [List.flatMap_cons,List.append_assoc]

theorem marked_tower_refined_degree_physical_fold_ENTIRE_original_word
    {R : Type u} {C : Type v} {T : Type w}
    (rows : FiniteListing R) (classes : FiniteListing C) (tag : R → C) (mass : C → Nat)
    (targets : FiniteListing T) (minimum : Nat)
    (choices : R → MarkedTowerRefinedDegreeSubset targets minimum) :
    markedTowerRefinedDegreePhysicalFold mass (tagFiberListing rows tag) targets minimum
      ((fiberFunctionLabels tag (fun _ => MarkedTowerRefinedDegreeSubset targets minimum)).forward choices)
        classes.elements []=
      sortedMassList (rows.elements.map (fun a => mass (tag a)+selectionSize targets.elements (choices a).val)) := by
  rw [marked_tower_refined_degree_physical_fold_ENTIRE_sorted_union _ _ _ _ _ _ [] (by simp [sortedMassList]),List.nil_append]
  apply sorted_mass_permutation_equal
  apply List.perm_iff_count.mpr
  intro degree
  rw [list_count_map_nat_indicator]
  have grouped := fiber_function_weight_sum rows classes tag
    (fun _ => MarkedTowerRefinedDegreeSubset targets minimum) choices
    (fun c selected => if mass c+selectionSize targets.elements selected.val=degree then 1 else 0)
  have count : ∀ labels : List C,
      (labels.flatMap (fun c => (tagFiberListing rows tag c).elements.map (fun a =>
        mass c+selectionSize targets.elements
          (((fiberFunctionLabels tag (fun _ => MarkedTowerRefinedDegreeSubset targets minimum)).forward choices) c a).val))).count degree=
      (labels.map (fun c => ((tagFiberListing rows tag c).elements.map
        (fun a => if mass c+selectionSize targets.elements
          (splitFiberFunction tag (fun _ => MarkedTowerRefinedDegreeSubset targets minimum) choices c a).val=degree
          then 1 else 0)).sum)).sum := by
    intro labels
    induction labels with
    | nil => rfl
    | cons c rest ih =>
      simp only [List.flatMap_cons,List.count_append,list_count_map_nat_indicator,List.map_cons,List.sum_cons,ih]
      rfl
  exact (count classes.elements).trans grouped.symm

/-- All Counter classes are assembled through BOTH independent physical
restriction/assembly maps, without a supplied target grammar. -/
theorem marked_tower_refined_degree_lift_fold_ENTIRE_physical_consumer
    {R : Type u} {C : Type v} {T : Type w}
    (rows : FiniteListing R) (classes : FiniteListing C) (tag : R → C) (mass : C → Nat)
    (targets : FiniteListing T) (minimum : Nat) (positive : 0<targets.elements.length+1-minimum)
    (consume : List Nat → Int) :
    weightedTableObservation
      ((classes.elements.map (fun c => (mass c,(tagFiberListing rows tag c).elements.length))).foldl
        (markedTowerRefinedDegreeLiftStep targets.elements.length minimum) [([],1)]) consume=
      ((generalPiListing rows (fun _ => markedTowerRefinedDegreeSubsetListing targets minimum)).elements.map
        (fun choices => consume (sortedMassList (rows.elements.map
          (fun a => mass (tag a)+selectionSize targets.elements (choices a).val))))).sum := by
  classical
  let defaultChoice : MarkedTowerRefinedDegreeSubset targets minimum := ⟨fun _ => True,by
    have full : selectionSize targets.elements (fun _ => True)=targets.elements.length := by simp [selectionSize]
    rw [full]
    omega⟩
  let source := generalPiListing rows (fun _ => markedTowerRefinedDegreeSubsetListing targets minimum)
  let target := piListing classes
    (fun c => generalPiListing (tagFiberListing rows tag c)
      (fun _ => markedTowerRefinedDegreeSubsetListing targets minimum)) (fun _ _ => defaultChoice)
  have transported := weighted_sum_relabel_integer source target
    (fiberFunctionLabels tag (fun _ => MarkedTowerRefinedDegreeSubset targets minimum))
    (fun choices => consume (sortedMassList (rows.elements.map
      (fun a => mass (tag a)+selectionSize targets.elements (choices a).val))))
    (fun choices => consume (markedTowerRefinedDegreePhysicalFold mass (tagFiberListing rows tag)
      targets minimum choices classes.elements []))
    (fun choices => congrArg consume (marked_tower_refined_degree_physical_fold_ENTIRE_original_word
      rows classes tag mass targets minimum choices).symm)
  have folded := marked_tower_refined_degree_lift_fold_ENTIRE_class_consumer mass (tagFiberListing rows tag)
    targets minimum positive defaultChoice classes.elements classes.nodup [([],1)] consume
  simp only [weightedTableObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.one_mul,Int.add_zero] at folded
  exact folded.trans transported.symm

/-- The original sorted Counter, including its physical multiplicities, is
joined to the complete literal degree_lift state machine on nonempty choices. -/
theorem marked_tower_refined_degree_lift_ENTIRE_positive_physical_consumer
    {R : Type u} {T : Type w} (rows : FiniteListing R) (degree : R → Nat)
    (targets : FiniteListing T) (minimum : Nat) (positive : 0<targets.elements.length+1-minimum)
    (nonempty : rows.elements≠[]) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedDegreeLift (rows.elements.map degree) targets.elements.length minimum) consume=
      ((generalPiListing rows (fun _ => markedTowerRefinedDegreeSubsetListing targets minimum)).elements.map
        (fun choices => consume (sortedMassList (rows.elements.map
          (fun a => degree a+selectionSize targets.elements (choices a).val))))).sum := by
  have physical := marked_tower_refined_degree_lift_fold_ENTIRE_physical_consumer rows
    (markedTowerRefinedPhysicalDegreeClasses rows degree) (finiteTagImageTag degree) Subtype.val
    targets minimum positive consume
  have items : (markedTowerRefinedPhysicalDegreeClasses rows degree).elements.map
      (fun c => (c.val,(tagFiberListing rows (finiteTagImageTag degree) c).elements.length))=
      markedTowerRefinedDegreeItems (rows.elements.map degree) := by
    simp only [marked_tower_refined_degree_classes_ENTIRE_multiplicity]
    rw [markedTowerRefinedDegreeItems,←marked_tower_refined_degree_classes_ENTIRE_sorted_counter rows degree,List.map_map]
    rfl
  rw [items] at physical
  have wordNonempty : rows.elements.map degree≠[] := by
    intro same
    have length := congrArg List.length same
    simp only [List.length_map,List.length_nil] at length
    exact nonempty (List.length_eq_zero_iff.mp length)
  simpa only [markedTowerRefinedDegreeLift,ite_eq_right wordNonempty,ite_eq_right (by omega : targets.elements.length+1-minimum≠0),
    finiteTagImageTag] using physical

/-- Every source branch, including empty degree words and an empty j-range,
counts every independently chosen actual target subset exactly once. -/
theorem marked_tower_refined_degree_lift_ENTIRE_physical_consumer
    {R : Type u} {T : Type w} (rows : FiniteListing R) (degree : R → Nat)
    (targets : FiniteListing T) (minimum : Nat) (consume : List Nat → Int) :
    weightedTableObservation (markedTowerRefinedDegreeLift (rows.elements.map degree) targets.elements.length minimum) consume=
      ((generalPiListing rows (fun _ => markedTowerRefinedDegreeSubsetListing targets minimum)).elements.map
        (fun choices => consume (sortedMassList (rows.elements.map
          (fun a => degree a+selectionSize targets.elements (choices a).val))))).sum := by
  classical
  by_cases empty : rows.elements=[]
  · simp only [empty,List.map_nil]
    rw [finite_listing_constant_integer,cardinality_pi_general rows
      (fun _ => ⟨markedTowerRefinedDegreeSubsetListing targets minimum⟩)]
    simp [markedTowerRefinedDegreeLift,weightedTableObservation,empty,sortedMassList]
  · by_cases positive : 0<targets.elements.length+1-minimum
    · exact marked_tower_refined_degree_lift_ENTIRE_positive_physical_consumer rows degree targets minimum positive empty consume
    · have zero : targets.elements.length+1-minimum=0 := by omega
      have wordNonempty : rows.elements.map degree≠[] := by
        intro same
        have length := congrArg List.length same
        simp only [List.length_map,List.length_nil] at length
        exact empty (List.length_eq_zero_iff.mp length)
      obtain ⟨a,rest,same⟩ := List.exists_cons_of_ne_nil empty
      have impossible : ∀ choices : R → MarkedTowerRefinedDegreeSubset targets minimum,False := by
        intro choices
        have lower := (choices a).property
        have upper := selection_size_bound targets.elements (choices a).val
        omega
      have absent : (generalPiListing rows (fun _ => markedTowerRefinedDegreeSubsetListing targets minimum)).elements=[] :=
        List.eq_nil_iff_forall_not_mem.mpr (fun choices _ => impossible choices)
      simp [markedTowerRefinedDegreeLift,wordNonempty,zero,absent,weightedTableObservation]

/-- The source accepts arbitrary input order; every original Counter class
and its multiplicity remain identical under a physical reordering. -/
theorem marked_tower_refined_degree_lift_ENTIRE_permutation
    {first second : List Nat} (same : first.Perm second) (targets minimum : Nat) :
    markedTowerRefinedDegreeLift first targets minimum=markedTowerRefinedDegreeLift second targets minimum := by
  have classes := marked_tower_refined_degree_items_ENTIRE_permutation same
  have empty : first=[] ↔ second=[] := by
    constructor <;> intro hit
    · subst first
      exact List.length_eq_zero_iff.mp (by simpa using same.length_eq.symm)
    · subst second
      exact List.length_eq_zero_iff.mp (by simpa using same.length_eq)
  by_cases nil : first=[]
  · simp only [markedTowerRefinedDegreeLift,ite_eq_left nil,ite_eq_left (empty.mp nil)]
  · simp only [markedTowerRefinedDegreeLift,ite_eq_right nil,ite_eq_right (fun h => nil (empty.mpr h)),classes]

/-- Every output dictionary coefficient, including an absent degree word,
is the exact fiber cardinality of the independent physical subset population. -/
theorem marked_tower_refined_degree_lift_ENTIRE_physical_fiber
    {R : Type u} {T : Type w} (rows : FiniteListing R) (degree : R → Nat)
    (targets : FiniteListing T) (minimum : Nat) (wanted : List Nat) :
    weightedTableObservation (markedTowerRefinedDegreeLift (rows.elements.map degree) targets.elements.length minimum)
      (fun word => if word=wanted then 1 else 0)=
      (finiteCardinality ⟨subtypeListing
        (generalPiListing rows (fun _ => markedTowerRefinedDegreeSubsetListing targets minimum))
        (fun choices => sortedMassList (rows.elements.map
          (fun a => degree a+selectionSize targets.elements (choices a).val))=wanted)⟩ : Int) := by
  exact (marked_tower_refined_degree_lift_ENTIRE_physical_consumer rows degree targets minimum _).trans
    ((weighted_subtype_sum_integer _ _ (fun _ => (1 : Int))).symm.trans (finite_listing_ones_integer _))

theorem marked_tower_refined_degree_lift_ENTIRE_total_weight
    {R : Type u} {T : Type w} (rows : FiniteListing R) (degree : R → Nat)
    (targets : FiniteListing T) (minimum : Nat) :
    weightedTableObservation (markedTowerRefinedDegreeLift (rows.elements.map degree) targets.elements.length minimum)
      (fun _ => 1)=
      (finiteCardinality ⟨markedTowerRefinedDegreeSubsetListing targets minimum⟩^rows.elements.length : Nat) := by
  rw [marked_tower_refined_degree_lift_ENTIRE_physical_consumer,finite_listing_ones_integer,
    cardinality_pi_general rows (fun _ => ⟨markedTowerRefinedDegreeSubsetListing targets minimum⟩),list_product_constant_nat]

/-- Literal pass-bin iteration in _ttd_lift, with every intermediate
new_pass_bins dictionary collision accumulated. -/
noncomputable def markedTowerRefinedDegreeLiftPassStep (targets : Nat)
    (states : FiniteWeightedTable (List (List Nat))) (degrees : List Nat) :
    FiniteWeightedTable (List (List Nat)) :=
  weightedTableCoalesce (states.flatMap (fun prior =>
    (markedTowerRefinedDegreeLift degrees targets 0).map
      (fun lifted => (prior.1++[lifted.1],prior.2*lifted.2))))

noncomputable def markedTowerRefinedDegreeLiftPassBins (bins : List (List Nat)) (targets : Nat) :
    FiniteWeightedTable (List (List Nat)) :=
  bins.foldl (markedTowerRefinedDegreeLiftPassStep targets) [([],1)]

theorem marked_tower_refined_degree_lift_pass_step_ENTIRE_physical_consumer
    {R : Type u} {T : Type w} (rows : FiniteListing R) (degree : R → Nat)
    (targets : FiniteListing T) (states : FiniteWeightedTable (List (List Nat)))
    (consume : List (List Nat) → Int) :
    weightedTableObservation
      (markedTowerRefinedDegreeLiftPassStep targets.elements.length states (rows.elements.map degree)) consume=
      weightedTableObservation states (fun prior =>
        ((generalPiListing rows (fun _ => markedTowerRefinedDegreeSubsetListing targets 0)).elements.map
          (fun choices => consume (prior++[sortedMassList (rows.elements.map
            (fun a => degree a+selectionSize targets.elements (choices a).val))]))).sum) := by
  rw [markedTowerRefinedDegreeLiftPassStep,weighted_table_coalesce_observation,
    weightedTableObservation,flat_map_weight_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro prior _
  rw [List.map_map]
  have factor : ((markedTowerRefinedDegreeLift (rows.elements.map degree) targets.elements.length 0).map
      (fun lifted => prior.2*lifted.2*consume (prior.1++[lifted.1]))).sum=
      prior.2*weightedTableObservation
        (markedTowerRefinedDegreeLift (rows.elements.map degree) targets.elements.length 0)
        (fun word => consume (prior.1++[word])) := by
    simp only [Int.mul_assoc,weightedTableObservation]
    exact sum_map_mul_left_integer _ _ _
  exact factor.trans (congrArg (fun n : Int => prior.2*n)
    (marked_tower_refined_degree_lift_ENTIRE_physical_consumer rows degree targets 0 _))

/-- This is the entire ordered pass-bin fold of the source, with physical
subset choices retained independently in each bin. -/
theorem marked_tower_refined_degree_lift_pass_fold_ENTIRE_class_consumer
    {C : Type v} {R : C → Type u} {T : Type w} [DecidableEq C]
    (rows : ∀ c,FiniteListing (R c)) (degree : ∀ c,R c → Nat) (targets : FiniteListing T)
    (defaultChoice : MarkedTowerRefinedDegreeSubset targets 0)
    (labels : List C) (unique : labels.Nodup)
    (states : FiniteWeightedTable (List (List Nat))) (consume : List (List Nat) → Int) :
    weightedTableObservation
      ((labels.map (fun c => (rows c).elements.map (degree c))).foldl
        (markedTowerRefinedDegreeLiftPassStep targets.elements.length) states) consume=
      weightedTableObservation states (fun prior =>
        ((piCandidates (fun c => (generalPiListing (rows c)
          (fun _ => markedTowerRefinedDegreeSubsetListing targets 0)).elements)
          (fun _ _ => defaultChoice) labels).map (fun choices => consume
            (prior++labels.map (fun c => sortedMassList ((rows c).elements.map
              (fun a => degree c a+selectionSize targets.elements (choices c a).val)))))).sum) := by
  induction labels generalizing states with
  | nil => simp [piCandidates]
  | cons c rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    rw [List.map_cons,List.foldl_cons,ih tail,
      marked_tower_refined_degree_lift_pass_step_ENTIRE_physical_consumer (rows c) (degree c) targets]
    unfold weightedTableObservation
    apply congrArg List.sum
    apply List.map_congr_left
    intro prior _
    apply congrArg (fun n : Int => prior.2*n)
    dsimp only
    rw [sum_map_exchange_integer]
    simp only [piCandidates,flat_map_weight_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro choices _
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    simp only [Function.comp_apply,List.map_cons,pi_set_at,List.append_assoc,List.singleton_append]
    apply congrArg consume
    apply congrArg (fun tail => prior.1++_::tail)
    apply List.map_congr_left
    intro x member
    rw [pi_set_other choices c selected x (fun same => fresh (same ▸ member))]

/-- The literal pass-bin source loop equals ALL independently chosen actual
target subsets at the original physical positions. -/
theorem marked_tower_refined_degree_lift_pass_bins_ENTIRE_physical_consumer
    {R : Type u} {C : Type v} {T : Type w}
    (rows : FiniteListing R) (classes : FiniteListing C) (tag : R → C) (degree : R → Nat)
    (targets : FiniteListing T) (consume : List (List Nat) → Int) :
    weightedTableObservation (markedTowerRefinedDegreeLiftPassBins
      (classes.elements.map (fun c => (tagFiberListing rows tag c).elements.map (fun a => degree a.val)))
      targets.elements.length) consume=
      ((generalPiListing rows (fun _ => markedTowerRefinedDegreeSubsetListing targets 0)).elements.map
        (fun choices => consume (classes.elements.map (fun c => sortedMassList
          ((tagFiberListing rows tag c).elements.map
            (fun a => degree a.val+selectionSize targets.elements (choices a.val).val)))))).sum := by
  classical
  let defaultChoice : MarkedTowerRefinedDegreeSubset targets 0 := ⟨fun _ => False,Nat.zero_le _⟩
  let source := generalPiListing rows (fun _ => markedTowerRefinedDegreeSubsetListing targets 0)
  let target := piListing classes (fun c => generalPiListing (tagFiberListing rows tag c)
    (fun _ => markedTowerRefinedDegreeSubsetListing targets 0)) (fun _ _ => defaultChoice)
  have transported := weighted_sum_relabel_integer source target
    (fiberFunctionLabels tag (fun _ => MarkedTowerRefinedDegreeSubset targets 0))
    (fun choices => consume (classes.elements.map (fun c => sortedMassList
      ((tagFiberListing rows tag c).elements.map
        (fun a => degree a.val+selectionSize targets.elements (choices a.val).val)))))
    (fun choices => consume (classes.elements.map (fun c => sortedMassList
      ((tagFiberListing rows tag c).elements.map
        (fun a => degree a.val+selectionSize targets.elements (choices c a).val)))))
    (fun choices => by
      apply congrArg consume
      apply List.map_congr_left
      intro c _
      apply congrArg sortedMassList
      apply List.map_congr_left
      intro a _
      rcases a with ⟨a,same⟩
      cases same
      rfl)
  have folded := marked_tower_refined_degree_lift_pass_fold_ENTIRE_class_consumer
    (tagFiberListing rows tag) (fun _ a => degree a.val) targets defaultChoice
    classes.elements classes.nodup [([],1)] consume
  simp only [weightedTableObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Int.one_mul,Int.add_zero,List.nil_append] at folded
  exact folded.trans transported.symm

/-- A sorted incoming physical bin has exactly the same source degree_lift
as its independently listed positions. -/
theorem marked_tower_refined_degree_lift_pass_bins_ENTIRE_sorted_input
    (bins : List (List Nat)) (targets : Nat) :
    markedTowerRefinedDegreeLiftPassBins (bins.map sortedMassList) targets=
      markedTowerRefinedDegreeLiftPassBins bins targets := by
  unfold markedTowerRefinedDegreeLiftPassBins
  have steps : ∀ word states,
      markedTowerRefinedDegreeLiftPassStep targets states (sortedMassList word)=
        markedTowerRefinedDegreeLiftPassStep targets states word := by
    intro word states
    unfold markedTowerRefinedDegreeLiftPassStep
    rw [marked_tower_refined_degree_lift_ENTIRE_permutation (sorted_mass_list_permutation word)]
  have same : ∀ states, (bins.map sortedMassList).foldl (markedTowerRefinedDegreeLiftPassStep targets) states=
      bins.foldl (markedTowerRefinedDegreeLiftPassStep targets) states := by
    induction bins with
    | nil => intro states; rfl
    | cons word rest ih => intro states; simp only [List.map_cons,List.foldl_cons,steps,ih]
  exact same _

theorem marked_tower_refined_degree_lift_pass_bins_ENTIRE_original_bins
    {R : Type u} {T : Type w} (rows : FiniteListing R) (degree : R → Nat)
    (parts : Nat) (assignment : R → Fin parts) (targets : FiniteListing T)
    (consume : List (List Nat) → Int) :
    weightedTableObservation (markedTowerRefinedDegreeLiftPassBins
      (markedTowerRefinedPhysicalOpenBins rows degree parts assignment) targets.elements.length) consume=
      ((generalPiListing rows (fun _ => markedTowerRefinedDegreeSubsetListing targets 0)).elements.map
        (fun choices => consume ((finListing parts).elements.map (fun c => sortedMassList
          ((tagFiberListing rows assignment c).elements.map
            (fun a => degree a.val+selectionSize targets.elements (choices a.val).val)))))).sum := by
  have source : markedTowerRefinedPhysicalOpenBins rows degree parts assignment=
      ((finListing parts).elements.map (fun c => (tagFiberListing rows assignment c).elements.map
        (fun a => degree a.val))).map sortedMassList := by
    rw [List.map_map]
    rfl
  rw [source,marked_tower_refined_degree_lift_pass_bins_ENTIRE_sorted_input]
  exact marked_tower_refined_degree_lift_pass_bins_ENTIRE_physical_consumer rows (finListing parts) assignment degree targets consume

/-- The finite indices used above are exactly the literal increasing Python
range, including its empty lower-bound-above-upper-bound case. -/
theorem marked_tower_refined_degree_lift_choices_ENTIRE_literal_range (targets minimum : Nat) :
    markedTowerRefinedDegreeLiftChoices targets minimum=List.range' minimum (targets+1-minimum) := by
  apply List.ext_getElem
  · simp [markedTowerRefinedDegreeLiftChoices,fin_listing_length]
  · intro i before after
    simp [markedTowerRefinedDegreeLiftChoices,finListing,List.getElem_finRange]

abbrev MarkedTowerRefinedDegreeLiftCacheKey := List Nat × Nat × Nat
abbrev MarkedTowerRefinedDegreeLiftCache :=
  List (MarkedTowerRefinedDegreeLiftCacheKey × FiniteWeightedTable (List Nat))

def MarkedTowerRefinedDegreeLiftCacheModels (cache : MarkedTowerRefinedDegreeLiftCache) : Prop :=
  MarkedTowerSourceMemoModels
    (fun key table => table=markedTowerRefinedDegreeLift key.1 key.2.1 key.2.2) cache

/-- The original lru_cache namespace: hit returns the stored literal table;
miss executes the proved source loop and stores that result. -/
noncomputable def markedTowerRefinedDegreeLiftCached (degrees : List Nat) (targets minimum : Nat)
    (cache : MarkedTowerRefinedDegreeLiftCache) :
    FiniteWeightedTable (List Nat) × MarkedTowerRefinedDegreeLiftCache :=
  match markedTowerSourceMemoFind (degrees,targets,minimum) cache with
  | some table => (table,cache)
  | none =>
    let table := markedTowerRefinedDegreeLift degrees targets minimum
    (table,markedTowerSourceMemoStore (degrees,targets,minimum) table cache)

theorem marked_tower_refined_degree_lift_cached_ENTIRE_payload
    (degrees : List Nat) (targets minimum : Nat)
    (cache : MarkedTowerRefinedDegreeLiftCache) (valid : MarkedTowerRefinedDegreeLiftCacheModels cache) :
    (markedTowerRefinedDegreeLiftCached degrees targets minimum cache).1=
        markedTowerRefinedDegreeLift degrees targets minimum ∧
      MarkedTowerRefinedDegreeLiftCacheModels (markedTowerRefinedDegreeLiftCached degrees targets minimum cache).2 := by
  cases found : markedTowerSourceMemoFind (degrees,targets,minimum) cache with
  | some table =>
    simp only [markedTowerRefinedDegreeLiftCached,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid table found,valid⟩
  | none =>
    simp only [markedTowerRefinedDegreeLiftCached,found]
    exact ⟨by trivial,marked_tower_source_memo_ENTIRE_store _ _ _ _ valid rfl⟩

theorem marked_tower_refined_degree_lift_cached_ENTIRE_stored
    (degrees : List Nat) (targets minimum : Nat) (cache : MarkedTowerRefinedDegreeLiftCache) :
    markedTowerSourceMemoFind (degrees,targets,minimum)
      (markedTowerRefinedDegreeLiftCached degrees targets minimum cache).2=
      some (markedTowerRefinedDegreeLiftCached degrees targets minimum cache).1 := by
  cases found : markedTowerSourceMemoFind (degrees,targets,minimum) cache with
  | some table => simp only [markedTowerRefinedDegreeLiftCached,found]
  | none => simp only [markedTowerRefinedDegreeLiftCached,found,marked_tower_source_memo_ENTIRE_stored_find]

theorem marked_tower_refined_degree_lift_cached_ENTIRE_hit
    (degrees : List Nat) (targets minimum : Nat) (cache : MarkedTowerRefinedDegreeLiftCache)
    (table : FiniteWeightedTable (List Nat)) (found : markedTowerSourceMemoFind (degrees,targets,minimum) cache=some table) :
    markedTowerRefinedDegreeLiftCached degrees targets minimum cache=(table,cache) := by
  simp only [markedTowerRefinedDegreeLiftCached,found]

theorem marked_tower_refined_degree_lift_ENTIRE_cold_models :
    MarkedTowerRefinedDegreeLiftCacheModels [] := marked_tower_source_memo_ENTIRE_empty _

/-- Cache correspondence is on the complete physical population, including
all-order output keys and both empty source branches. -/
theorem marked_tower_refined_degree_lift_cached_ENTIRE_physical_consumer
    {R : Type u} {T : Type w} (rows : FiniteListing R) (degree : R → Nat)
    (targets : FiniteListing T) (minimum : Nat)
    (cache : MarkedTowerRefinedDegreeLiftCache) (valid : MarkedTowerRefinedDegreeLiftCacheModels cache)
    (consume : List Nat → Int) :
    weightedTableObservation
      (markedTowerRefinedDegreeLiftCached (rows.elements.map degree) targets.elements.length minimum cache).1 consume=
      ((generalPiListing rows (fun _ => markedTowerRefinedDegreeSubsetListing targets minimum)).elements.map
        (fun choices => consume (sortedMassList (rows.elements.map
          (fun a => degree a+selectionSize targets.elements (choices a).val))))).sum := by
  rw [(marked_tower_refined_degree_lift_cached_ENTIRE_payload _ _ _ cache valid).1]
  exact marked_tower_refined_degree_lift_ENTIRE_physical_consumer rows degree targets minimum consume

/-- Independent stock for the actual M/open_splits/pass-bin-lift fragment:
an original graph, a physical ancestor bin per open position, and an actual
target subset at EACH such position. -/
abbrev MarkedTowerOriginalRefinedWDegreeStock {V : Type u} {T : Type w}
    (h r : V) (marks children : V → Prop) (parts : Nat) (targets : FiniteListing T) :=
  (stock : MarkedTowerOriginalRefinedWOwnStock h r marks children parts) ×
    (MarkedTowerOriginalRefinedOpenPosition marks children stock.1 → MarkedTowerRefinedDegreeSubset targets 0)

noncomputable def markedTowerOriginalRefinedWDegreeStockListing {V : Type u} {T : Type w} {h r : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (parts : Nat) (targets : FiniteListing T) :
    FiniteListing (MarkedTowerOriginalRefinedWDegreeStock h r marks children parts targets) :=
  sigmaListing (markedTowerOriginalRefinedWOwnStockListing (h := h) (r := r) vertices marks children parts)
    (fun stock => generalPiListing (markedTowerOriginalRefinedOpenPositions vertices marks children stock.1)
      (fun _ => markedTowerRefinedDegreeSubsetListing targets 0))

noncomputable def markedTowerOriginalRefinedWDegreeStockKey {V : Type u} {T : Type w} {h r : V}
    (vertices : FiniteListing V) (marks children : V → Prop) (parts : Nat) (targets : FiniteListing T)
    (stock : MarkedTowerOriginalRefinedWDegreeStock h r marks children parts targets) : MarkedTowerRefinedWOwnKey :=
  let key := markedTowerOriginalRefinedWOwnKey vertices marks children parts stock.1
  (key.1,key.2.1,key.2.2.1,
    (finListing parts).elements.map (fun c => sortedMassList
      ((tagFiberListing (markedTowerOriginalRefinedOpenPositions vertices marks children stock.1.1) stock.1.2 c).elements.map
        (fun a => levelActualNonReturnDegree vertices stock.1.1.val (some r) a.val.val+
          selectionSize targets.elements (stock.2 a.val).val))))

/-- The literal cached M/open_splits/ALL-pass-bin-degree-lift consumer equals
the ENTIRE independent physical graph/bin/subset stock. Hard/root/child and
settled coordinates are retained; no coverage condition is assumed. -/
theorem marked_tower_refined_M_orbit_cached_ENTIRE_W_degree_stock
    {V : Type u} {T : Type w} {h r : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (parts : Nat) (targets : FiniteListing T) (consume : MarkedTowerRefinedWOwnKey → Int) :
    weightedTableObservation (markedTowerRefinedMOrbitCached (vertices.elements.length-1)
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache).1
      (fun key => markedTowerRefinedOpenSplitObservation
        (markedTowerRefinedOpenSplits (markedTowerRefinedOwnOpen key.2.2) parts)
        (fun bins => weightedTableObservation (markedTowerRefinedDegreeLiftPassBins bins targets.elements.length)
          (fun lifted => consume (key.1,key.2.1,markedTowerRefinedOwnSettled key.2.2,lifted))))=
      ((markedTowerOriginalRefinedWDegreeStockListing (h := h) (r := r)
        vertices marks children parts targets).elements.map
        (fun stock => consume (markedTowerOriginalRefinedWDegreeStockKey vertices marks children parts targets stock))).sum := by
  refine (marked_tower_refined_M_orbit_cached_ENTIRE_W_open_stock vertices colors cache valid parts
    (fun key => weightedTableObservation (markedTowerRefinedDegreeLiftPassBins key.2.2.2 targets.elements.length)
      (fun lifted => consume (key.1,key.2.1,key.2.2.1,lifted)))).trans ?_
  have physical := congrArg List.sum (List.map_congr_left
    (l := (markedTowerOriginalRefinedWOwnStockListing (h := h) (r := r) vertices marks children parts).elements)
    (fun stock _ => marked_tower_refined_degree_lift_pass_bins_ENTIRE_original_bins
      (markedTowerOriginalRefinedOpenPositions vertices marks children stock.1)
      (fun a => levelActualNonReturnDegree vertices stock.1.val (some r) a.val)
      parts stock.2 targets (fun lifted => consume
        ((markedTowerOriginalRefinedWOwnKey vertices marks children parts stock).1,
          (markedTowerOriginalRefinedWOwnKey vertices marks children parts stock).2.1,
          (markedTowerOriginalRefinedWOwnKey vertices marks children parts stock).2.2.1,lifted))))
  exact physical.trans (weighted_sigma_sum_integer
    (markedTowerOriginalRefinedWOwnStockListing (h := h) (r := r) vertices marks children parts)
    (fun stock => generalPiListing (markedTowerOriginalRefinedOpenPositions vertices marks children stock.1)
      (fun _ => markedTowerRefinedDegreeSubsetListing targets 0))
    (fun stock => consume (markedTowerOriginalRefinedWDegreeStockKey vertices marks children parts targets stock))).symm

theorem marked_tower_refined_M_orbit_cached_ENTIRE_W_degree_stock_fiber
    {V : Type u} {T : Type w} {h r : V} (vertices : FiniteListing V) {marks children : V → Prop}
    (colors : LevelSlotColorSpec h marks children (some r))
    (cache : MarkedTowerRefinedOrbitCache) (valid : MarkedTowerRefinedOrbitCacheModels cache)
    (parts : Nat) (targets : FiniteListing T) (wanted : MarkedTowerRefinedWOwnKey) :
    weightedTableObservation (markedTowerRefinedMOrbitCached (vertices.elements.length-1)
      (selectionSize vertices.elements children) (selectionSize vertices.elements marks) cache).1
      (fun key => markedTowerRefinedOpenSplitObservation
        (markedTowerRefinedOpenSplits (markedTowerRefinedOwnOpen key.2.2) parts)
        (fun bins => weightedTableObservation (markedTowerRefinedDegreeLiftPassBins bins targets.elements.length)
          (fun lifted => if (key.1,key.2.1,markedTowerRefinedOwnSettled key.2.2,lifted)=wanted then 1 else 0)))=
      (finiteCardinality ⟨subtypeListing (markedTowerOriginalRefinedWDegreeStockListing (h := h) (r := r)
        vertices marks children parts targets)
        (fun stock => markedTowerOriginalRefinedWDegreeStockKey vertices marks children parts targets stock=wanted)⟩ : Int) := by
  refine (marked_tower_refined_M_orbit_cached_ENTIRE_W_degree_stock vertices colors cache valid parts targets
    (fun key => if key=wanted then 1 else 0)).trans ?_
  exact (weighted_subtype_sum_integer
    (markedTowerOriginalRefinedWDegreeStockListing (h := h) (r := r) vertices marks children parts targets)
    (fun stock => markedTowerOriginalRefinedWDegreeStockKey vertices marks children parts targets stock=wanted)
    (fun _ => (1 : Int))).symm.trans (finite_listing_ones_integer _)

end ReducibleFlow.Formal


namespace ReducibleFlow.Formal
open Classical
universe u v w q s k

/-- Physical shooter columns used by _ttd_lift: pass/hard-free and
mandatory-tracked/hard-mandatory remain independent populations. -/
abbrev MarkedTowerRefinedLiftColumns (R : Type u) (M : Type v) (A : Type q) (B : Type s) :=
  Sum (Sum R A) (Sum M B)

abbrev MarkedTowerRefinedLiftStock {T : Type w} (targets : FiniteListing T)
    (R : Type u) (M : Type v) (A : Type q) (B : Type s) :=
  (R → MarkedTowerRefinedDegreeSubset targets 0) ×
    ((M → MarkedTowerRefinedDegreeSubset targets 1) × RequiredColumns T (Sum A B) MandatoryTarget)

noncomputable def markedTowerRefinedLiftStockListing {R : Type u} {M : Type v} {A : Type q} {B : Type s} {T : Type w}
    (rows : FiniteListing R) (mandatory : FiniteListing M) (hardFree : FiniteListing A)
    (hardMandatory : FiniteListing B) (targets : FiniteListing T) :
    FiniteListing (MarkedTowerRefinedLiftStock targets R M A B) :=
  productListing (generalPiListing rows (fun _ => markedTowerRefinedDegreeSubsetListing targets 0))
    (productListing (generalPiListing mandatory (fun _ => markedTowerRefinedDegreeSubsetListing targets 1))
      (requiredColumnsListing targets (sumListing hardFree hardMandatory) MandatoryTarget))

noncomputable def markedTowerRefinedLiftStockLabels {R : Type u} {M : Type v} {A : Type q} {B : Type s} {T : Type w}
    (targets : FiniteListing T) :
    LabelIso (RequiredColumns T (MarkedTowerRefinedLiftColumns R M A B) MandatoryTarget)
      (MarkedTowerRefinedLiftStock targets R M A B) where
  forward graph :=
    ((fun r => ⟨fun t => graph.val t (.inl (.inl r)),Nat.zero_le _⟩),
      (fun m => ⟨fun t => graph.val t (.inr (.inl m)),
        (selection_size_positive_iff_exists targets _).mpr (graph.property _ True.intro)⟩),
      ⟨fun t a => match a with
        | .inl a => graph.val t (.inl (.inr a))
        | .inr b => graph.val t (.inr (.inr b)),by
          intro a needed
          cases a with
          | inl a => exact False.elim needed
          | inr b => exact graph.property _ True.intro⟩)
  backward stock := ⟨fun t a => match a with
    | .inl (.inl r) => (stock.1 r).val t
    | .inl (.inr a) => stock.2.2.val t (.inl a)
    | .inr (.inl m) => (stock.2.1 m).val t
    | .inr (.inr b) => stock.2.2.val t (.inr b),by
      intro a needed
      cases a with
      | inl a => exact False.elim needed
      | inr a =>
        cases a with
        | inl m => exact (selection_size_positive_iff_exists targets _).mp (stock.2.1 m).property
        | inr b => exact stock.2.2.property _ True.intro⟩
  left_inverse := by
    intro graph
    apply Subtype.ext
    funext t a
    rcases a with (r|a)|(m|b) <;> rfl
  right_inverse := by
    intro stock
    apply Prod.ext
    · funext r; exact Subtype.ext rfl
    · apply Prod.ext
      · funext m; exact Subtype.ext rfl
      · apply Subtype.ext; funext t a; cases a <;> rfl

/-- Every literal bin and settled degree word, before coverage restriction. -/
noncomputable def markedTowerRefinedLiftPhysicalKey {R : Type u} {M : Type v} {A : Type q} {B : Type s} {C : Type k} {T : Type w}
    (rows : FiniteListing R) (classes : FiniteListing C) (tag : R → C) (degree : R → Nat)
    (mandatory : FiniteListing M) (mandatoryDegree : M → Nat) (targets : FiniteListing T)
    (graph : RequiredColumns T (MarkedTowerRefinedLiftColumns R M A B) MandatoryTarget) : List (List Nat) × List Nat :=
  (classes.elements.map (fun c => sortedMassList ((tagFiberListing rows tag c).elements.map
    (fun r => degree r.val+selectionSize targets.elements (fun t => graph.val t (.inl (.inl r.val)))))),
    sortedMassList (mandatory.elements.map (fun m => mandatoryDegree m+
      selectionSize targets.elements (fun t => graph.val t (.inr (.inl m))))))

/-- BOTH independent matrix/column-stock maps retain the entire output key;
the untracked columns have exactly the source hard multiplicity. -/
theorem marked_tower_refined_lift_ENTIRE_uncovered_consumer
    {R : Type u} {M : Type v} {A : Type q} {B : Type s} {C : Type k} {T : Type w}
    (rows : FiniteListing R) (classes : FiniteListing C) (tag : R → C) (degree : R → Nat)
    (mandatory : FiniteListing M) (mandatoryDegree : M → Nat)
    (hardFree : FiniteListing A) (hardMandatory : FiniteListing B) (targets : FiniteListing T)
    (consume : List (List Nat) × List Nat → Int) :
    ((requiredColumnsListing targets (sumListing (sumListing rows hardFree) (sumListing mandatory hardMandatory))
      MandatoryTarget).elements.map (fun graph => consume
        (markedTowerRefinedLiftPhysicalKey rows classes tag degree mandatory mandatoryDegree targets graph))).sum=
      (2^(targets.elements.length*hardFree.elements.length)*(2^targets.elements.length-1)^hardMandatory.elements.length : Nat)*
        weightedTableObservation (markedTowerRefinedDegreeLiftPassBins
          (classes.elements.map (fun c => (tagFiberListing rows tag c).elements.map (fun r => degree r.val))) targets.elements.length)
          (fun bins => weightedTableObservation (markedTowerRefinedDegreeLift (mandatory.elements.map mandatoryDegree)
            targets.elements.length 1) (fun settled => consume (bins,settled))) := by
  have transport := weighted_sum_relabel_integer
    (requiredColumnsListing targets (sumListing (sumListing rows hardFree) (sumListing mandatory hardMandatory)) MandatoryTarget)
    (markedTowerRefinedLiftStockListing rows mandatory hardFree hardMandatory targets)
    (markedTowerRefinedLiftStockLabels targets)
    (fun graph => consume (markedTowerRefinedLiftPhysicalKey rows classes tag degree mandatory mandatoryDegree targets graph))
    (fun stock => consume (classes.elements.map (fun c => sortedMassList ((tagFiberListing rows tag c).elements.map
      (fun r => degree r.val+selectionSize targets.elements (stock.1 r.val).val))),
      sortedMassList (mandatory.elements.map (fun m => mandatoryDegree m+selectionSize targets.elements (stock.2.1 m).val))))
    (fun _ => rfl)
  refine transport.trans ?_
  unfold markedTowerRefinedLiftStockListing
  rw [weighted_product_sum_integer]
  have inside : ∀ choices : R → MarkedTowerRefinedDegreeSubset targets 0,
      ((productListing (generalPiListing mandatory (fun _ => markedTowerRefinedDegreeSubsetListing targets 1))
        (requiredColumnsListing targets (sumListing hardFree hardMandatory) MandatoryTarget)).elements.map
        (fun stock => consume (classes.elements.map (fun c => sortedMassList ((tagFiberListing rows tag c).elements.map
          (fun r => degree r.val+selectionSize targets.elements (choices r.val).val))),
          sortedMassList (mandatory.elements.map (fun m => mandatoryDegree m+selectionSize targets.elements (stock.1 m).val))))).sum=
      (2^(targets.elements.length*hardFree.elements.length)*(2^targets.elements.length-1)^hardMandatory.elements.length : Nat)*
        weightedTableObservation (markedTowerRefinedDegreeLift (mandatory.elements.map mandatoryDegree) targets.elements.length 1)
          (fun settled => consume (classes.elements.map (fun c => sortedMassList ((tagFiberListing rows tag c).elements.map
            (fun r => degree r.val+selectionSize targets.elements (choices r.val).val))),settled)) := by
    intro choices
    rw [weighted_product_sum_integer]
    simp only [finite_listing_constant_integer]
    rw [sum_map_mul_right_integer]
    have hard := mandatory_columns_count targets hardFree hardMandatory
    change _*(finiteCardinality ⟨requiredColumnsListing targets (sumListing hardFree hardMandatory) MandatoryTarget⟩ : Int)=_
    rw [hard,marked_tower_refined_degree_lift_ENTIRE_physical_consumer]
    exact Int.mul_comm _ _
  rw [show ((generalPiListing rows (fun _ => markedTowerRefinedDegreeSubsetListing targets 0)).elements.map
    (fun choices => ((productListing (generalPiListing mandatory (fun _ => markedTowerRefinedDegreeSubsetListing targets 1))
      (requiredColumnsListing targets (sumListing hardFree hardMandatory) MandatoryTarget)).elements.map
      (fun stock => consume (classes.elements.map (fun c => sortedMassList ((tagFiberListing rows tag c).elements.map
        (fun r => degree r.val+selectionSize targets.elements (choices r.val).val))),
        sortedMassList (mandatory.elements.map (fun m => mandatoryDegree m+selectionSize targets.elements (stock.1 m).val))))).sum)).sum=_
    from congrArg List.sum (List.map_congr_left (fun choices _ => inside choices)),
    sum_map_mul_left_integer,marked_tower_refined_degree_lift_pass_bins_ENTIRE_physical_consumer]

abbrev MarkedTowerRefinedLiftKey := List (List Nat) × List Nat

def markedTowerRefinedLiftHard (targets hardMandatory hardFree : Nat) : Nat :=
  2^(targets*hardFree)*(2^targets-1)^hardMandatory

/-- One literal v-iteration, including the source hard=0 continue branch. -/
noncomputable def markedTowerRefinedLiftAt (total targets : Nat) (bins : List (List Nat))
    (hardMandatory hardFree : Nat) (mandatory : List Nat) : FiniteWeightedTable MarkedTowerRefinedLiftKey :=
  let hard := markedTowerRefinedLiftHard targets hardMandatory hardFree
  if hard=0 then [] else
    (markedTowerRefinedDegreeLiftPassBins bins targets).flatMap (fun prior =>
      (markedTowerRefinedDegreeLift mandatory targets 1).map (fun settled =>
        ((prior.1,settled.1),
          (AlternatingSign (total-targets)*(Binomial total targets : Int)*(hard : Int))*prior.2*settled.2)))

/-- The complete literal _ttd_lift dictionary, with every v and every output
key retained, including dictionary collisions and signed cancellations. -/
noncomputable def markedTowerRefinedLift (targets : Nat) (bins : List (List Nat))
    (hardMandatory hardFree : Nat) (mandatory : List Nat) : FiniteWeightedTable MarkedTowerRefinedLiftKey :=
  weightedTableCoalesce ((finListing (targets+1)).elements.flatMap (fun v =>
    markedTowerRefinedLiftAt targets v.val bins hardMandatory hardFree mandatory))

theorem marked_tower_refined_lift_at_ENTIRE_consumer (total targets : Nat) (bins : List (List Nat))
    (hardMandatory hardFree : Nat) (mandatory : List Nat) (consume : MarkedTowerRefinedLiftKey → Int) :
    weightedTableObservation (markedTowerRefinedLiftAt total targets bins hardMandatory hardFree mandatory) consume=
      AlternatingSign (total-targets)*(Binomial total targets : Int)*
        (markedTowerRefinedLiftHard targets hardMandatory hardFree : Int)*
          weightedTableObservation (markedTowerRefinedDegreeLiftPassBins bins targets)
            (fun bins => weightedTableObservation (markedTowerRefinedDegreeLift mandatory targets 1)
              (fun settled => consume (bins,settled))) := by
  unfold markedTowerRefinedLiftAt
  by_cases zero : markedTowerRefinedLiftHard targets hardMandatory hardFree=0
  · simp [zero,weightedTableObservation]
  · simp only [zero,ite_false,weightedTableObservation,flat_map_weight_sum_integer,List.map_map,Function.comp_def]
    rw [←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro prior _
    rw [←sum_map_mul_left_integer,←sum_map_mul_left_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro settled _
    ac_rfl

theorem marked_tower_refined_lift_ENTIRE_signed_loop (targets : Nat) (bins : List (List Nat))
    (hardMandatory hardFree : Nat) (mandatory : List Nat) (consume : MarkedTowerRefinedLiftKey → Int) :
    weightedTableObservation (markedTowerRefinedLift targets bins hardMandatory hardFree mandatory) consume=
      IntPrefixSum (targets+1) (fun v =>
        AlternatingSign (targets-v)*(Binomial targets v : Int)*
          (markedTowerRefinedLiftHard v hardMandatory hardFree : Int)*
            weightedTableObservation (markedTowerRefinedDegreeLiftPassBins bins v)
              (fun bins => weightedTableObservation (markedTowerRefinedDegreeLift mandatory v 1)
                (fun settled => consume (bins,settled)))) := by
  rw [markedTowerRefinedLift,weighted_table_coalesce_observation]
  simp only [weightedTableObservation,flat_map_weight_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  exact marked_tower_refined_lift_at_ENTIRE_consumer targets v.val bins hardMandatory hardFree mandatory consume

/-- Restricting to the actual allowed target subset retains every physical
pass-bin and mandatory-column degree. -/
theorem marked_tower_refined_lift_ENTIRE_allowed_key
    {R : Type u} {M : Type v} {A : Type q} {B : Type s} {C : Type k} {T : Type w}
    (rows : FiniteListing R) (classes : FiniteListing C) (tag : R → C) (degree : R → Nat)
    (mandatory : FiniteListing M) (mandatoryDegree : M → Nat) (targets : FiniteListing T)
    (selected : T → Prop)
    (graph : {graph : RequiredColumns T (MarkedTowerRefinedLiftColumns R M A B) MandatoryTarget //
      HitAllowed targets.elements (RowHit graph) selected}) :
    markedTowerRefinedLiftPhysicalKey rows classes tag degree mandatory mandatoryDegree targets graph.val=
      markedTowerRefinedLiftPhysicalKey rows classes tag degree mandatory mandatoryDegree
        (subtypeListing targets selected) (restrictAllowedRows targets selected graph) := by
  have degrees := bipartite_allowed_rows_target_degree targets MandatoryTarget selected graph
  apply Prod.ext
  · apply List.map_congr_left
    intro c _
    apply congrArg sortedMassList
    apply List.map_congr_left
    intro r _
    exact congrArg (fun d => degree r.val+d) (congrFun degrees (.inl (.inl r.val)))
  · apply congrArg sortedMassList
    apply List.map_congr_left
    intro m _
    exact congrArg (fun d => mandatoryDegree m+d) (congrFun degrees (.inr (.inl m)))

/-- The allowed-target population is evaluated from the independently
restricted incidence matrix, with its complete tracked output intact. -/
theorem marked_tower_refined_lift_ENTIRE_allowed_consumer
    {R : Type u} {M : Type v} {A : Type q} {B : Type s} {C : Type k} {T : Type w}
    (rows : FiniteListing R) (classes : FiniteListing C) (tag : R → C) (degree : R → Nat)
    (mandatory : FiniteListing M) (mandatoryDegree : M → Nat)
    (hardFree : FiniteListing A) (hardMandatory : FiniteListing B) (targets : FiniteListing T)
    (selected : T → Prop) (consume : MarkedTowerRefinedLiftKey → Int) :
    ((allowedHitListing
      (requiredColumnsListing targets (sumListing (sumListing rows hardFree) (sumListing mandatory hardMandatory)) MandatoryTarget)
      targets RowHit selected).elements.map (fun graph => consume
        (markedTowerRefinedLiftPhysicalKey rows classes tag degree mandatory mandatoryDegree targets graph.val))).sum=
      (markedTowerRefinedLiftHard (selectionSize targets.elements selected)
        hardMandatory.elements.length hardFree.elements.length : Int)*
        weightedTableObservation (markedTowerRefinedDegreeLiftPassBins
          (classes.elements.map (fun c => (tagFiberListing rows tag c).elements.map (fun r => degree r.val)))
          (selectionSize targets.elements selected))
          (fun bins => weightedTableObservation (markedTowerRefinedDegreeLift (mandatory.elements.map mandatoryDegree)
            (selectionSize targets.elements selected) 1) (fun settled => consume (bins,settled))) := by
  have transport := weighted_sum_relabel_integer
    (allowedHitListing (requiredColumnsListing targets
      (sumListing (sumListing rows hardFree) (sumListing mandatory hardMandatory)) MandatoryTarget) targets RowHit selected)
    (requiredColumnsListing (subtypeListing targets selected)
      (sumListing (sumListing rows hardFree) (sumListing mandatory hardMandatory)) MandatoryTarget)
    (bipartiteAllowedRowsLabels targets MandatoryTarget selected)
    (fun graph => consume (markedTowerRefinedLiftPhysicalKey rows classes tag degree mandatory mandatoryDegree targets graph.val))
    (fun graph => consume (markedTowerRefinedLiftPhysicalKey rows classes tag degree mandatory mandatoryDegree
      (subtypeListing targets selected) graph))
    (fun graph => congrArg consume (marked_tower_refined_lift_ENTIRE_allowed_key rows classes tag degree mandatory mandatoryDegree targets selected graph))
  refine transport.trans ?_
  have physical := marked_tower_refined_lift_ENTIRE_uncovered_consumer rows classes tag degree mandatory mandatoryDegree
    hardFree hardMandatory (subtypeListing targets selected) consume
  simpa only [selection_size_listing,markedTowerRefinedLiftHard] using physical

/-- ALL-order target-coverage count with the ENTIRE output statistic. The
coverage requirement is imposed on the genuine independent incidence stock,
not postulated as a grammar premise. -/
theorem marked_tower_refined_lift_ENTIRE_covered_consumer
    {R : Type u} {M : Type v} {A : Type q} {B : Type s} {C : Type k} {T : Type w}
    (rows : FiniteListing R) (classes : FiniteListing C) (tag : R → C) (degree : R → Nat)
    (mandatory : FiniteListing M) (mandatoryDegree : M → Nat)
    (hardFree : FiniteListing A) (hardMandatory : FiniteListing B) (targets : FiniteListing T)
    (consume : MarkedTowerRefinedLiftKey → Int) :
    weightedTableObservation (markedTowerRefinedLift targets.elements.length
      (classes.elements.map (fun c => (tagFiberListing rows tag c).elements.map (fun r => degree r.val)))
      hardMandatory.elements.length hardFree.elements.length (mandatory.elements.map mandatoryDegree)) consume=
    ((fullHitListing
      (requiredColumnsListing targets (sumListing (sumListing rows hardFree) (sumListing mandatory hardMandatory)) MandatoryTarget)
      targets RowHit).elements.map (fun graph => consume
        (markedTowerRefinedLiftPhysicalKey rows classes tag degree mandatory mandatoryDegree targets graph.val))).sum := by
  have sieve := weighted_allowed_subset_sieve
    (requiredColumnsListing targets (sumListing (sumListing rows hardFree) (sumListing mandatory hardMandatory)) MandatoryTarget)
    targets RowHit (fun graph => consume
      (markedTowerRefinedLiftPhysicalKey rows classes tag degree mandatory mandatoryDegree targets graph))
  refine Eq.trans ?_ sieve.symm
  have physical := congrArg List.sum (List.map_congr_left (l := predicateCandidates targets.elements)
    (fun selected _ => congrArg (fun n => AlternatingSign (targets.elements.length-selectionSize targets.elements selected)*n)
      (marked_tower_refined_lift_ENTIRE_allowed_consumer rows classes tag degree mandatory mandatoryDegree
        hardFree hardMandatory targets selected consume)))
  refine Eq.trans ?_ physical.symm
  refine (marked_tower_refined_lift_ENTIRE_signed_loop _ _ _ _ _ consume).trans ?_
  refine Eq.trans ?_ (subset_integer_size_sum targets (fun v =>
    AlternatingSign (targets.elements.length-v)*
      ((markedTowerRefinedLiftHard v hardMandatory.elements.length hardFree.elements.length : Int)*
        weightedTableObservation (markedTowerRefinedDegreeLiftPassBins
          (classes.elements.map (fun c => (tagFiberListing rows tag c).elements.map (fun r => degree r.val))) v)
          (fun bins => weightedTableObservation (markedTowerRefinedDegreeLift (mandatory.elements.map mandatoryDegree) v 1)
            (fun settled => consume (bins,settled)))))).symm
  apply int_prefix_sum_congr
  intro v _
  ac_rfl

/-- Every complete output fiber, including absent keys, has its exact
nonnegative covered physical-incidence cardinality. -/
theorem marked_tower_refined_lift_ENTIRE_covered_fiber
    {R : Type u} {M : Type v} {A : Type q} {B : Type s} {C : Type k} {T : Type w}
    (rows : FiniteListing R) (classes : FiniteListing C) (tag : R → C) (degree : R → Nat)
    (mandatory : FiniteListing M) (mandatoryDegree : M → Nat)
    (hardFree : FiniteListing A) (hardMandatory : FiniteListing B) (targets : FiniteListing T)
    (wanted : MarkedTowerRefinedLiftKey) :
    weightedTableLookup (markedTowerRefinedLift targets.elements.length
      (classes.elements.map (fun c => (tagFiberListing rows tag c).elements.map (fun r => degree r.val)))
      hardMandatory.elements.length hardFree.elements.length (mandatory.elements.map mandatoryDegree)) wanted=
    (finiteCardinality ⟨subtypeListing (fullHitListing
      (requiredColumnsListing targets (sumListing (sumListing rows hardFree) (sumListing mandatory hardMandatory)) MandatoryTarget)
      targets RowHit) (fun graph =>
        markedTowerRefinedLiftPhysicalKey rows classes tag degree mandatory mandatoryDegree targets graph.val=wanted)⟩ : Int) := by
  exact (marked_tower_refined_lift_ENTIRE_covered_consumer rows classes tag degree mandatory mandatoryDegree
    hardFree hardMandatory targets (fun key => if key=wanted then 1 else 0)).trans
    (finite_listing_indicator_count_integer _ _)

/-- Forgetting the complete tracked key recovers the genuine scalar lift
on the same independent populations, to every order. -/
theorem marked_tower_refined_lift_ENTIRE_total_weight
    {R : Type u} {M : Type v} {A : Type q} {B : Type s} {C : Type k} {T : Type w}
    (rows : FiniteListing R) (classes : FiniteListing C) (tag : R → C) (degree : R → Nat)
    (mandatory : FiniteListing M) (mandatoryDegree : M → Nat)
    (hardFree : FiniteListing A) (hardMandatory : FiniteListing B) (targets : FiniteListing T) :
    weightedTableObservation (markedTowerRefinedLift targets.elements.length
      (classes.elements.map (fun c => (tagFiberListing rows tag c).elements.map (fun r => degree r.val)))
      hardMandatory.elements.length hardFree.elements.length (mandatory.elements.map mandatoryDegree)) (fun _ => 1)=
      (BipartiteCoverageNumber targets (sumListing rows hardFree) (sumListing mandatory hardMandatory) : Int) := by
  exact (marked_tower_refined_lift_ENTIRE_covered_consumer rows classes tag degree mandatory mandatoryDegree
    hardFree hardMandatory targets (fun _ => 1)).trans (finite_listing_ones_integer _)

abbrev MarkedTowerRefinedLiftCacheKey := Nat × List (List Nat) × Nat × Nat × List Nat
abbrev MarkedTowerRefinedLiftCache := List (MarkedTowerRefinedLiftCacheKey × FiniteWeightedTable MarkedTowerRefinedLiftKey)

def MarkedTowerRefinedLiftCacheModels (cache : MarkedTowerRefinedLiftCache) : Prop :=
  MarkedTowerSourceMemoModels
    (fun key table => table=markedTowerRefinedLift key.1 key.2.1 key.2.2.1 key.2.2.2.1 key.2.2.2.2) cache

/-- Actual _ttd_lift lru namespace: hit returns the entire table; miss
executes the signed loop and stores that complete dictionary. -/
noncomputable def markedTowerRefinedLiftCached (targets : Nat) (bins : List (List Nat))
    (hardMandatory hardFree : Nat) (mandatory : List Nat) (cache : MarkedTowerRefinedLiftCache) :
    FiniteWeightedTable MarkedTowerRefinedLiftKey × MarkedTowerRefinedLiftCache :=
  match markedTowerSourceMemoFind (targets,bins,hardMandatory,hardFree,mandatory) cache with
  | some table => (table,cache)
  | none =>
    let table := markedTowerRefinedLift targets bins hardMandatory hardFree mandatory
    (table,markedTowerSourceMemoStore (targets,bins,hardMandatory,hardFree,mandatory) table cache)

theorem marked_tower_refined_lift_cached_ENTIRE_payload
    (targets : Nat) (bins : List (List Nat)) (hardMandatory hardFree : Nat) (mandatory : List Nat)
    (cache : MarkedTowerRefinedLiftCache) (valid : MarkedTowerRefinedLiftCacheModels cache) :
    (markedTowerRefinedLiftCached targets bins hardMandatory hardFree mandatory cache).1=
      markedTowerRefinedLift targets bins hardMandatory hardFree mandatory ∧
      MarkedTowerRefinedLiftCacheModels (markedTowerRefinedLiftCached targets bins hardMandatory hardFree mandatory cache).2 := by
  cases found : markedTowerSourceMemoFind (targets,bins,hardMandatory,hardFree,mandatory) cache with
  | some table =>
    simp only [markedTowerRefinedLiftCached,found]
    exact ⟨marked_tower_source_memo_ENTIRE_find _ _ _ valid table found,valid⟩
  | none =>
    simp only [markedTowerRefinedLiftCached,found]
    exact ⟨by trivial,marked_tower_source_memo_ENTIRE_store _ _ _ _ valid rfl⟩

theorem marked_tower_refined_lift_cached_ENTIRE_stored
    (targets : Nat) (bins : List (List Nat)) (hardMandatory hardFree : Nat) (mandatory : List Nat)
    (cache : MarkedTowerRefinedLiftCache) :
    markedTowerSourceMemoFind (targets,bins,hardMandatory,hardFree,mandatory)
      (markedTowerRefinedLiftCached targets bins hardMandatory hardFree mandatory cache).2=
      some (markedTowerRefinedLiftCached targets bins hardMandatory hardFree mandatory cache).1 := by
  cases found : markedTowerSourceMemoFind (targets,bins,hardMandatory,hardFree,mandatory) cache with
  | some table => simp only [markedTowerRefinedLiftCached,found]
  | none => simp only [markedTowerRefinedLiftCached,found,marked_tower_source_memo_ENTIRE_stored_find]

theorem marked_tower_refined_lift_cached_ENTIRE_hit
    (targets : Nat) (bins : List (List Nat)) (hardMandatory hardFree : Nat) (mandatory : List Nat)
    (cache : MarkedTowerRefinedLiftCache) (table : FiniteWeightedTable MarkedTowerRefinedLiftKey)
    (found : markedTowerSourceMemoFind (targets,bins,hardMandatory,hardFree,mandatory) cache=some table) :
    markedTowerRefinedLiftCached targets bins hardMandatory hardFree mandatory cache=(table,cache) := by
  simp only [markedTowerRefinedLiftCached,found]

theorem marked_tower_refined_lift_ENTIRE_cold_models : MarkedTowerRefinedLiftCacheModels [] :=
  marked_tower_source_memo_ENTIRE_empty _

/-- Cache correspondence retains EVERY covered graph and full output key,
including empty targets, absent keys and signed intermediate cancellations. -/
theorem marked_tower_refined_lift_cached_ENTIRE_covered_consumer
    {R : Type u} {M : Type v} {A : Type q} {B : Type s} {C : Type k} {T : Type w}
    (rows : FiniteListing R) (classes : FiniteListing C) (tag : R → C) (degree : R → Nat)
    (mandatory : FiniteListing M) (mandatoryDegree : M → Nat)
    (hardFree : FiniteListing A) (hardMandatory : FiniteListing B) (targets : FiniteListing T)
    (cache : MarkedTowerRefinedLiftCache) (valid : MarkedTowerRefinedLiftCacheModels cache)
    (consume : MarkedTowerRefinedLiftKey → Int) :
    weightedTableObservation (markedTowerRefinedLiftCached targets.elements.length
      (classes.elements.map (fun c => (tagFiberListing rows tag c).elements.map (fun r => degree r.val)))
      hardMandatory.elements.length hardFree.elements.length (mandatory.elements.map mandatoryDegree) cache).1 consume=
    ((fullHitListing
      (requiredColumnsListing targets (sumListing (sumListing rows hardFree) (sumListing mandatory hardMandatory)) MandatoryTarget)
      targets RowHit).elements.map (fun graph => consume
        (markedTowerRefinedLiftPhysicalKey rows classes tag degree mandatory mandatoryDegree targets graph.val))).sum := by
  have payload := (marked_tower_refined_lift_cached_ENTIRE_payload targets.elements.length
    (classes.elements.map (fun c => (tagFiberListing rows tag c).elements.map (fun r => degree r.val)))
    hardMandatory.elements.length hardFree.elements.length (mandatory.elements.map mandatoryDegree) cache valid).1
  exact (congrArg (fun table => weightedTableObservation table consume) payload).trans
    (marked_tower_refined_lift_ENTIRE_covered_consumer rows classes tag degree mandatory mandatoryDegree
      hardFree hardMandatory targets consume)

/-- Literal coverage on the independently chosen physical subset stocks. -/
def MarkedTowerRefinedLiftStockCovered {R : Type u} {M : Type v} {A : Type q} {B : Type s} {T : Type w}
    {targets : FiniteListing T} (stock : MarkedTowerRefinedLiftStock targets R M A B) : Prop :=
  ∀ t, (∃ r,(stock.1 r).val t) ∨ (∃ m,(stock.2.1 m).val t) ∨ ∃ a,stock.2.2.val t a

noncomputable def markedTowerRefinedLiftCoveredStockLabels
    {R : Type u} {M : Type v} {A : Type q} {B : Type s} {T : Type w}
    (targets : FiniteListing T) :
    LabelIso {graph : RequiredColumns T (MarkedTowerRefinedLiftColumns R M A B) MandatoryTarget //
      AllHit targets.elements (RowHit graph)}
      {stock : MarkedTowerRefinedLiftStock targets R M A B // MarkedTowerRefinedLiftStockCovered stock} where
  forward graph := ⟨(markedTowerRefinedLiftStockLabels targets).forward graph.val,by
    intro t
    obtain ⟨a,edge⟩ := graph.property t (targets.complete t)
    rcases a with (r|a)|(m|b)
    · exact Or.inl ⟨r,edge⟩
    · exact Or.inr (Or.inr ⟨.inl a,edge⟩)
    · exact Or.inr (Or.inl ⟨m,edge⟩)
    · exact Or.inr (Or.inr ⟨.inr b,edge⟩)⟩
  backward stock := ⟨(markedTowerRefinedLiftStockLabels targets).backward stock.val,by
    intro t _
    rcases stock.property t with ⟨r,edge⟩|⟨m,edge⟩|⟨a,edge⟩
    · exact ⟨.inl (.inl r),edge⟩
    · exact ⟨.inr (.inl m),edge⟩
    · cases a with
      | inl a => exact ⟨.inl (.inr a),edge⟩
      | inr b => exact ⟨.inr (.inr b),edge⟩⟩
  left_inverse graph := Subtype.ext ((markedTowerRefinedLiftStockLabels targets).left_inverse graph.val)
  right_inverse stock := Subtype.ext ((markedTowerRefinedLiftStockLabels targets).right_inverse stock.val)

noncomputable def markedTowerRefinedLiftCoveredStockListing
    {R : Type u} {M : Type v} {A : Type q} {B : Type s} {T : Type w}
    (rows : FiniteListing R) (mandatory : FiniteListing M) (hardFree : FiniteListing A)
    (hardMandatory : FiniteListing B) (targets : FiniteListing T) :
    FiniteListing {stock : MarkedTowerRefinedLiftStock targets R M A B // MarkedTowerRefinedLiftStockCovered stock} :=
  subtypeListing (markedTowerRefinedLiftStockListing rows mandatory hardFree hardMandatory targets) _

noncomputable def markedTowerRefinedLiftStockKey
    {R : Type u} {M : Type v} {A : Type q} {B : Type s} {C : Type k} {T : Type w}
    (rows : FiniteListing R) (classes : FiniteListing C) (tag : R → C) (degree : R → Nat)
    (mandatory : FiniteListing M) (mandatoryDegree : M → Nat) (targets : FiniteListing T)
    (stock : MarkedTowerRefinedLiftStock targets R M A B) : MarkedTowerRefinedLiftKey :=
  (classes.elements.map (fun c => sortedMassList ((tagFiberListing rows tag c).elements.map
    (fun r => degree r.val+selectionSize targets.elements (stock.1 r.val).val))),
    sortedMassList (mandatory.elements.map (fun m => mandatoryDegree m+selectionSize targets.elements (stock.2.1 m).val)))

/-- The literal cached source is the whole independent COVERED subset-stock
consumer through BOTH physical matrix/stock maps, rather than just a factor. -/
theorem marked_tower_refined_lift_cached_ENTIRE_independent_stock_consumer
    {R : Type u} {M : Type v} {A : Type q} {B : Type s} {C : Type k} {T : Type w}
    (rows : FiniteListing R) (classes : FiniteListing C) (tag : R → C) (degree : R → Nat)
    (mandatory : FiniteListing M) (mandatoryDegree : M → Nat)
    (hardFree : FiniteListing A) (hardMandatory : FiniteListing B) (targets : FiniteListing T)
    (cache : MarkedTowerRefinedLiftCache) (valid : MarkedTowerRefinedLiftCacheModels cache)
    (consume : MarkedTowerRefinedLiftKey → Int) :
    weightedTableObservation (markedTowerRefinedLiftCached targets.elements.length
      (classes.elements.map (fun c => (tagFiberListing rows tag c).elements.map (fun r => degree r.val)))
      hardMandatory.elements.length hardFree.elements.length (mandatory.elements.map mandatoryDegree) cache).1 consume=
    ((markedTowerRefinedLiftCoveredStockListing rows mandatory hardFree hardMandatory targets).elements.map
      (fun stock => consume (markedTowerRefinedLiftStockKey rows classes tag degree mandatory mandatoryDegree targets stock.val))).sum := by
  refine (marked_tower_refined_lift_cached_ENTIRE_covered_consumer rows classes tag degree mandatory mandatoryDegree
    hardFree hardMandatory targets cache valid consume).trans ?_
  exact weighted_sum_relabel_integer _ _ (markedTowerRefinedLiftCoveredStockLabels targets) _ _ (fun _ => rfl)

theorem marked_tower_refined_lift_cached_ENTIRE_independent_stock_fiber
    {R : Type u} {M : Type v} {A : Type q} {B : Type s} {C : Type k} {T : Type w}
    (rows : FiniteListing R) (classes : FiniteListing C) (tag : R → C) (degree : R → Nat)
    (mandatory : FiniteListing M) (mandatoryDegree : M → Nat)
    (hardFree : FiniteListing A) (hardMandatory : FiniteListing B) (targets : FiniteListing T)
    (cache : MarkedTowerRefinedLiftCache) (valid : MarkedTowerRefinedLiftCacheModels cache)
    (wanted : MarkedTowerRefinedLiftKey) :
    weightedTableLookup (markedTowerRefinedLiftCached targets.elements.length
      (classes.elements.map (fun c => (tagFiberListing rows tag c).elements.map (fun r => degree r.val)))
      hardMandatory.elements.length hardFree.elements.length (mandatory.elements.map mandatoryDegree) cache).1 wanted=
    (finiteCardinality ⟨subtypeListing (markedTowerRefinedLiftCoveredStockListing rows mandatory hardFree hardMandatory targets)
      (fun stock => markedTowerRefinedLiftStockKey rows classes tag degree mandatory mandatoryDegree targets stock.val=wanted)⟩ : Int) := by
  exact (marked_tower_refined_lift_cached_ENTIRE_independent_stock_consumer rows classes tag degree mandatory mandatoryDegree
    hardFree hardMandatory targets cache valid (fun key => if key=wanted then 1 else 0)).trans
    (finite_listing_indicator_count_integer _ _)

/-- These columns are also exactly the actual exiting-row edge relation;
the existing transpose has BOTH inverses and retains all target incidences. -/
theorem marked_tower_refined_lift_ENTIRE_exit_edges_consumer
    {R : Type u} {M : Type v} {A : Type q} {B : Type s} {C : Type k} {T : Type w}
    (rows : FiniteListing R) (classes : FiniteListing C) (tag : R → C) (degree : R → Nat)
    (mandatory : FiniteListing M) (mandatoryDegree : M → Nat)
    (hardFree : FiniteListing A) (hardMandatory : FiniteListing B) (targets : FiniteListing T)
    (consume : MarkedTowerRefinedLiftKey → Int) :
    weightedTableObservation (markedTowerRefinedLift targets.elements.length
      (classes.elements.map (fun c => (tagFiberListing rows tag c).elements.map (fun r => degree r.val)))
      hardMandatory.elements.length hardFree.elements.length (mandatory.elements.map mandatoryDegree)) consume=
    ((exitLiftEdgesListing targets
      (sumListing (sumListing rows hardFree) (sumListing mandatory hardMandatory)) MandatoryTarget).elements.map
      (fun edges => consume (markedTowerRefinedLiftPhysicalKey rows classes tag degree mandatory mandatoryDegree targets
        ((exitLiftMatrixLabels targets MandatoryTarget).forward edges).val))).sum := by
  refine (marked_tower_refined_lift_ENTIRE_covered_consumer rows classes tag degree mandatory mandatoryDegree
    hardFree hardMandatory targets consume).trans ?_
  exact (weighted_sum_relabel_integer _ _ (exitLiftMatrixLabels targets MandatoryTarget) _ _ (fun _ => rfl)).symm

end ReducibleFlow.Formal


/-! FR546: physical minimum-exit shooter stocks and literal refined child contraction. -/

namespace ReducibleFlow.Formal
open Classical
universe u w

section RefinedShooterSplit
variable {X : Type u} {T : Type w} {depth : Nat}
variable (hard : X → Prop) (tag : X → Fin (depth+1))

abbrev MarkedTowerRefinedPassFree := {a : X // ¬hard a ∧ tag a≠Fin.last depth}
abbrev MarkedTowerRefinedPassHard := {a : X // hard a ∧ tag a≠Fin.last depth}
abbrev MarkedTowerRefinedLastFree := {a : X // ¬hard a ∧ tag a=Fin.last depth}
abbrev MarkedTowerRefinedLastHard := {a : X // hard a ∧ tag a=Fin.last depth}

/-- Classify the independent physical shooter pool by its actual color and
minimum-exit stratum. Assembly simply forgets these two predicates. -/
noncomputable def markedTowerRefinedShooterSplit :
    LabelIso X (MarkedTowerRefinedLiftColumns
      (MarkedTowerRefinedPassFree hard tag) (MarkedTowerRefinedLastFree hard tag)
      (MarkedTowerRefinedPassHard hard tag) (MarkedTowerRefinedLastHard hard tag)) where
  forward a := if last : tag a=Fin.last depth then
    if color : hard a then .inr (.inr ⟨a,color,last⟩) else .inr (.inl ⟨a,color,last⟩)
    else if color : hard a then .inl (.inr ⟨a,color,last⟩) else .inl (.inl ⟨a,color,last⟩)
  backward a := match a with
    | .inl (.inl a) => a.val
    | .inl (.inr a) => a.val
    | .inr (.inl a) => a.val
    | .inr (.inr a) => a.val
  left_inverse := by
    intro a
    by_cases last : tag a=Fin.last depth <;> by_cases color : hard a <;>
      simp only [last,color,dite_true,dite_false]
  right_inverse := by
    intro a
    rcases a with (a|a)|(a|a)
    · simp only [dite_eq_right a.property.2,dite_eq_right a.property.1]
    · simp only [dite_eq_right a.property.2,dite_eq_left a.property.1]
    · simp only [dite_eq_left a.property.2,dite_eq_right a.property.1]
    · simp only [dite_eq_left a.property.2,dite_eq_left a.property.1]

theorem marked_tower_refined_shooter_split_ENTIRE_mandatory
    (a : MarkedTowerRefinedLiftColumns
      (MarkedTowerRefinedPassFree hard tag) (MarkedTowerRefinedLastFree hard tag)
      (MarkedTowerRefinedPassHard hard tag) (MarkedTowerRefinedLastHard hard tag)) :
    tag ((markedTowerRefinedShooterSplit hard tag).backward a)=Fin.last depth ↔ MandatoryTarget a := by
  rcases a with (a|a)|(a|a)
  · exact ⟨fun h => False.elim (a.property.2 h),False.elim⟩
  · exact ⟨fun h => False.elim (a.property.2 h),False.elim⟩
  · exact ⟨fun _ => trivial,fun _ => a.property.2⟩
  · exact ⟨fun _ => trivial,fun _ => a.property.2⟩

/-- BOTH exiting-edge maps use the independent classification, preserving every
individual edge and the mandatory last stratum, as well as target coverage. -/
noncomputable def markedTowerRefinedShooterEdgesLabels :
    LabelIso (ExitLiftEdges T X (fun a => tag a=Fin.last depth))
      (ExitLiftEdges T (MarkedTowerRefinedLiftColumns
        (MarkedTowerRefinedPassFree hard tag) (MarkedTowerRefinedLastFree hard tag)
        (MarkedTowerRefinedPassHard hard tag) (MarkedTowerRefinedLastHard hard tag)) MandatoryTarget) where
  forward edges := ⟨fun a t => edges.val ((markedTowerRefinedShooterSplit hard tag).backward a) t,by
    constructor
    · intro t
      obtain ⟨a,hit⟩ := edges.property.1 t
      exact ⟨(markedTowerRefinedShooterSplit hard tag).forward a,by simpa only [LabelIso.left_inverse] using hit⟩
    · intro a required
      exact edges.property.2 _ ((marked_tower_refined_shooter_split_ENTIRE_mandatory hard tag a).mpr required)⟩
  backward edges := ⟨fun a t => edges.val ((markedTowerRefinedShooterSplit hard tag).forward a) t,by
    constructor
    · intro t
      obtain ⟨a,hit⟩ := edges.property.1 t
      exact ⟨(markedTowerRefinedShooterSplit hard tag).backward a,by simpa only [LabelIso.right_inverse] using hit⟩
    · intro a required
      apply edges.property.2 _
      apply (marked_tower_refined_shooter_split_ENTIRE_mandatory hard tag _).mp
      simpa only [LabelIso.left_inverse] using required⟩
  left_inverse := by intro edges; apply Subtype.ext; funext a t; simp only [LabelIso.left_inverse]
  right_inverse := by intro edges; apply Subtype.ext; funext a t; simp only [LabelIso.right_inverse]

noncomputable def markedTowerRefinedPassIndex (a : MarkedTowerRefinedPassFree hard tag) : Fin depth :=
  ⟨(tag a.val).val,by
    have bound := (tag a.val).isLt
    have ne : (tag a.val).val≠depth := fun same => a.property.2 (Fin.ext same)
    omega⟩

variable (pool : FiniteListing X) (degree : X → Nat)

noncomputable def markedTowerRefinedShooterPassWords : List (List Nat) :=
  (finListing depth).elements.map (fun i =>
    ((tagFiberListing (subtypeListing pool (fun a => ¬hard a ∧ tag a≠Fin.last depth))
      (markedTowerRefinedPassIndex hard tag) i).elements.map (fun a => degree a.val.val)))

noncomputable def markedTowerRefinedShooterLastWord : List Nat :=
  (subtypeListing pool (fun a => ¬hard a ∧ tag a=Fin.last depth)).elements.map (fun a => degree a.val)

/-- The actual full refined key on the original exiting-edge domain. -/
noncomputable def markedTowerRefinedShooterLiftKey (targets : FiniteListing T)
    (edges : ExitLiftEdges T X (fun a => tag a=Fin.last depth)) : MarkedTowerRefinedLiftKey :=
  markedTowerRefinedLiftPhysicalKey
    (subtypeListing pool (fun a => ¬hard a ∧ tag a≠Fin.last depth))
    (finListing depth) (markedTowerRefinedPassIndex hard tag) (fun a => degree a.val)
    (subtypeListing pool (fun a => ¬hard a ∧ tag a=Fin.last depth)) (fun a => degree a.val) targets
    ((exitLiftMatrixLabels targets MandatoryTarget).forward
      ((markedTowerRefinedShooterEdgesLabels hard tag).forward edges)).val

/-- Full signed source lift over the ACTUAL undivided physical shooter pool.
The four source counts are derived by classification; every exiting edge and
all ordered degree bins survive both inverse maps. -/
theorem marked_tower_refined_shooter_lift_ENTIRE_edges_consumer
    (targets : FiniteListing T) (consume : MarkedTowerRefinedLiftKey → Int) :
    weightedTableObservation (markedTowerRefinedLift targets.elements.length
      (markedTowerRefinedShooterPassWords hard tag pool degree)
      (subtypeListing pool (fun a => hard a ∧ tag a=Fin.last depth)).elements.length
      (subtypeListing pool (fun a => hard a ∧ tag a≠Fin.last depth)).elements.length
      (markedTowerRefinedShooterLastWord hard tag pool degree)) consume=
    ((exitLiftEdgesListing targets pool (fun a => tag a=Fin.last depth)).elements.map
      (fun edges => consume (markedTowerRefinedShooterLiftKey hard tag pool degree targets edges))).sum := by
  have physical := marked_tower_refined_lift_ENTIRE_exit_edges_consumer
    (subtypeListing pool (fun a => ¬hard a ∧ tag a≠Fin.last depth))
    (finListing depth) (markedTowerRefinedPassIndex hard tag) (fun a => degree a.val)
    (subtypeListing pool (fun a => ¬hard a ∧ tag a=Fin.last depth)) (fun a => degree a.val)
    (subtypeListing pool (fun a => hard a ∧ tag a≠Fin.last depth))
    (subtypeListing pool (fun a => hard a ∧ tag a=Fin.last depth)) targets consume
  refine physical.trans ?_
  exact (weighted_sum_relabel_integer _ _ (markedTowerRefinedShooterEdgesLabels hard tag) _ _ (fun _ => rfl)).symm


/-- Literal degree increments on each physical, unmarked shooter. -/
theorem marked_tower_refined_shooter_lift_ENTIRE_key_coordinates
    (targets : FiniteListing T) (edges : ExitLiftEdges T X (fun a => tag a=Fin.last depth)) :
    markedTowerRefinedShooterLiftKey hard tag pool degree targets edges=
      ((finListing depth).elements.map (fun i => sortedMassList
        ((tagFiberListing (subtypeListing pool (fun a => ¬hard a ∧ tag a≠Fin.last depth))
          (markedTowerRefinedPassIndex hard tag) i).elements.map
          (fun a => degree a.val.val+selectionSize targets.elements (edges.val a.val.val)))),
        sortedMassList ((subtypeListing pool (fun a => ¬hard a ∧ tag a=Fin.last depth)).elements.map
          (fun a => degree a.val+selectionSize targets.elements (edges.val a.val)))) := rfl

noncomputable def markedTowerRefinedHardPassIndex (a : MarkedTowerRefinedPassHard hard tag) : Fin depth :=
  ⟨(tag a.val).val,by
    have bound := (tag a.val).isLt
    have ne : (tag a.val).val≠depth := fun same => a.property.2 (Fin.ext same)
    omega⟩

noncomputable def markedTowerRefinedShooterHardPrefix : List Nat :=
  (finListing depth).elements.map (fun i =>
    (colorPopulationVector (subtypeListing pool (fun a => hard a ∧ tag a≠Fin.last depth))
      (markedTowerRefinedHardPassIndex hard tag) i).val)

/-- The complete physical signature has one coordinate per actual minimum
exit stratum, including the mandatory last coordinate. -/
noncomputable def markedTowerRefinedShooterHardVector : List Nat :=
  markedTowerRefinedShooterHardPrefix hard tag pool ++
    [(subtypeListing pool (fun a => hard a ∧ tag a=Fin.last depth)).elements.length]

noncomputable def markedTowerRefinedShooterFreeVector : List (List Nat) :=
  (markedTowerRefinedShooterPassWords hard tag pool degree).map sortedMassList ++
    [sortedMassList (markedTowerRefinedShooterLastWord hard tag pool degree)]

theorem marked_tower_refined_shooter_ENTIRE_source_slices :
    (markedTowerRefinedShooterHardVector hard tag pool).take depth=
      markedTowerRefinedShooterHardPrefix hard tag pool ∧
    (markedTowerRefinedShooterHardVector hard tag pool).getD depth 0=
      (subtypeListing pool (fun a => hard a ∧ tag a=Fin.last depth)).elements.length ∧
    (markedTowerRefinedShooterFreeVector hard tag pool degree).take depth=
      (markedTowerRefinedShooterPassWords hard tag pool degree).map sortedMassList ∧
    (markedTowerRefinedShooterFreeVector hard tag pool degree).getD depth []=
      sortedMassList (markedTowerRefinedShooterLastWord hard tag pool degree) := by
  have hlen : (markedTowerRefinedShooterHardPrefix hard tag pool).length=depth := by
    simp [markedTowerRefinedShooterHardPrefix,finListing]
  have olen : ((markedTowerRefinedShooterPassWords hard tag pool degree).map sortedMassList).length=depth := by
    simp [markedTowerRefinedShooterPassWords,finListing]
  have slices {A : Type} (xs : List A) (x fallback : A) :
      (xs++[x]).take xs.length=xs ∧ (xs++[x]).getD xs.length fallback=x := by
    simp [List.getD]
  have hs := slices (markedTowerRefinedShooterHardPrefix hard tag pool)
    (subtypeListing pool (fun a => hard a ∧ tag a=Fin.last depth)).elements.length 0
  have os := slices ((markedTowerRefinedShooterPassWords hard tag pool degree).map sortedMassList)
    (sortedMassList (markedTowerRefinedShooterLastWord hard tag pool degree)) []
  rw [hlen] at hs
  rw [olen] at os
  exact ⟨hs.1,hs.2,os⟩

theorem marked_tower_refined_shooter_ENTIRE_source_counts :
    (markedTowerRefinedShooterHardPrefix hard tag pool).sum=
      (subtypeListing pool (fun a => hard a ∧ tag a≠Fin.last depth)).elements.length ∧
    ((markedTowerRefinedShooterPassWords hard tag pool degree).map List.length).sum=
      (subtypeListing pool (fun a => ¬hard a ∧ tag a≠Fin.last depth)).elements.length := by
  constructor
  · exact color_population_vector_total _ (finListing depth) _
  · have total := color_population_vector_total
      (subtypeListing pool (fun a => ¬hard a ∧ tag a≠Fin.last depth))
      (finListing depth) (markedTowerRefinedPassIndex hard tag)
    simpa only [markedTowerRefinedShooterPassWords,List.map_map,Function.comp_def,List.length_map,colorPopulationVector] using total

theorem marked_tower_refined_shooter_ENTIRE_source_nonempty :
    0<(markedTowerRefinedShooterHardPrefix hard tag pool).sum+
      (((markedTowerRefinedShooterPassWords hard tag pool degree).map sortedMassList).map List.length).sum ↔
      ∃ a,tag a≠Fin.last depth := by
  have counts := marked_tower_refined_shooter_ENTIRE_source_counts hard tag pool degree
  have sortedLength : (((markedTowerRefinedShooterPassWords hard tag pool degree).map sortedMassList).map List.length)=
      (markedTowerRefinedShooterPassWords hard tag pool degree).map List.length := by
    simp only [List.map_map,Function.comp_def,sorted_mass_list_length]
  rw [sortedLength,counts.1,counts.2,selection_size_listing,selection_size_listing]
  rw [Nat.add_pos_iff_pos_or_pos,selection_size_positive_iff_exists,selection_size_positive_iff_exists]
  constructor
  · rintro (⟨a,_,hit⟩|⟨a,_,hit⟩) <;> exact ⟨a,hit⟩
  · rintro ⟨a,hit⟩
    by_cases color : hard a
    · exact Or.inl ⟨a,color,hit⟩
    · exact Or.inr ⟨a,color,hit⟩

/-- Every hard-vector prefix coordinate is the actual physical marked
shooter count in that minimum-exit stratum. -/
theorem marked_tower_refined_shooter_ENTIRE_hard_prefix_coordinates (i : Fin depth) :
    (colorPopulationVector (subtypeListing pool (fun a => hard a ∧ tag a≠Fin.last depth))
      (markedTowerRefinedHardPassIndex hard tag) i).val=
      (subtypeListing pool (fun a => hard a ∧ tag a=i.castSucc)).elements.length := by
  let labels : LabelIso
      {a : MarkedTowerRefinedPassHard hard tag // markedTowerRefinedHardPassIndex hard tag a=i}
      {a : X // hard a ∧ tag a=i.castSucc} := {
    forward := fun a => ⟨a.val.val,a.val.property.1,Fin.ext (congrArg (fun j : Fin depth => j.val) a.property)⟩
    backward := fun a => ⟨⟨a.val,a.property.1,by
      intro last
      have bound := i.isLt
      have same : i.val=depth := congrArg Fin.val (a.property.2.symm.trans last)
      omega⟩,Fin.ext (congrArg (fun j : Fin (depth+1) => j.val) a.property.2)⟩
    left_inverse := by intro a; rfl
    right_inverse := by intro a; rfl }
  exact bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

/-- The full hard word is the literal original-pool stratum census, rather
than an independently supplied signature or an assumed grammar. -/
theorem marked_tower_refined_shooter_ENTIRE_hard_vector_coordinates :
    markedTowerRefinedShooterHardVector hard tag pool=
      (finListing (depth+1)).elements.map
        (fun i => (subtypeListing pool (fun a => hard a ∧ tag a=i)).elements.length) := by
  change _=(List.finRange (depth+1)).map _
  rw [List.finRange_succ_last,List.map_append,List.map_map]
  apply congrArg (fun earlier : List Nat => earlier++[_])
  apply List.map_congr_left
  intro i _
  exact marked_tower_refined_shooter_ENTIRE_hard_prefix_coordinates hard tag pool i

end RefinedShooterSplit

/-- Sorting the source's input degree bins retains the whole signed output
consumer, including cancellation and the empty-target boundary. -/
theorem marked_tower_refined_lift_ENTIRE_sorted_inputs
    (targets : Nat) (bins : List (List Nat)) (hardMandatory hardFree : Nat)
    (mandatory : List Nat) (consume : MarkedTowerRefinedLiftKey → Int) :
    weightedTableObservation (markedTowerRefinedLift targets (bins.map sortedMassList)
      hardMandatory hardFree (sortedMassList mandatory)) consume=
    weightedTableObservation (markedTowerRefinedLift targets bins hardMandatory hardFree mandatory) consume := by
  rw [marked_tower_refined_lift_ENTIRE_signed_loop,marked_tower_refined_lift_ENTIRE_signed_loop]
  apply int_prefix_sum_congr
  intro v _
  rw [marked_tower_refined_degree_lift_pass_bins_ENTIRE_sorted_input,
    marked_tower_refined_degree_lift_ENTIRE_permutation (sorted_mass_list_permutation mandatory)]


abbrev MarkedTowerRefinedSourceSignature := List Nat × List (List Nat) × List Nat

/-- One literal _ttd_child_options dictionary branch. The called W dictionary
is an explicit argument; no recursive W correctness is presupposed here. -/
noncomputable def markedTowerRefinedChildOptionAt (targets depth : Nat) (flag : Bool)
    (signature : MarkedTowerRefinedSourceSignature) : FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  let hp := signature.1.take depth
  let op := signature.2.1.take depth
  let ac := hp.sum+(op.map List.length).sum
  if decide (0<ac)=flag then
    weightedTablePushforward (fun lifted => (hp,lifted.1,sortedMassList (signature.2.2++lifted.2)))
      (weightedTableRemoveZeros (markedTowerRefinedLift targets op
        (signature.1.getD depth 0) hp.sum (signature.2.1.getD depth [])))
  else []

noncomputable def markedTowerRefinedChildOptionsFromTable (targets depth : Nat) (flag : Bool)
    (sub : FiniteWeightedTable MarkedTowerRefinedSourceSignature) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce (weightedTableBind sub (markedTowerRefinedChildOptionAt targets depth flag))

theorem marked_tower_refined_child_options_ENTIRE_consumer
    (targets depth : Nat) (flag : Bool) (sub : FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedChildOptionsFromTable targets depth flag sub) consume=
      weightedTableObservation sub (fun signature =>
        weightedTableObservation (markedTowerRefinedChildOptionAt targets depth flag signature) consume) := by
  rw [markedTowerRefinedChildOptionsFromTable,weighted_table_coalesce_observation,weighted_table_bind_observation]

section RefinedActualFixedChildSource
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) (depth : Nat)
variable (tag : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Fin (depth+1))
variable (degree : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Nat)

/-- Each source key is read from the actual independent source columns through
both previously proved source/edge maps. Physical marks supply the hard color. -/
noncomputable def markedTowerFiniteRefinedChildSourceKey
    (source : {source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q fat depth //
      source.val.2=tag}) : MarkedTowerRefinedLiftKey :=
  markedTowerRefinedShooterLiftKey (fun a => marks a.val.val) tag
    (markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat) degree
    (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
    ((markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel vertices frame marks ret outer children q fat depth tag).forward source).val

/-- The full tracked source fiber, with the literal native return-bit guard.
The independent physical child/source stock is used, retaining every degree bin. -/
theorem marked_tower_finite_refined_ENTIRE_fixed_child_source_consumer
    (consume : MarkedTowerRefinedLiftKey → Int) :
    let pool := markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat
    let targets := markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q
    let hard := fun a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat => marks a.val.val
    (if ((∃ a,tag a≠Fin.last depth) ↔ levelActualReturnShot outer.val (ret.map frame.owner) q=true) then
      weightedTableObservation (markedTowerRefinedLift targets.elements.length
        (markedTowerRefinedShooterPassWords hard tag pool degree)
        (subtypeListing pool (fun a => hard a ∧ tag a=Fin.last depth)).elements.length
        (subtypeListing pool (fun a => hard a ∧ tag a≠Fin.last depth)).elements.length
        (markedTowerRefinedShooterLastWord hard tag pool degree)) consume else 0)=
      ((markedTowerFiniteRoutedCellFixedTagListing fuel vertices frame marks ret outer children q fat depth tag).elements.map
        (fun source => consume (markedTowerFiniteRefinedChildSourceKey fuel vertices frame marks ret outer children q fat depth tag degree source))).sum := by
  dsimp only
  let pool := markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat
  let targets := markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q
  let hard := fun a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat => marks a.val.val
  let allowed := (∃ a,tag a≠Fin.last depth) ↔ levelActualReturnShot outer.val (ret.map frame.owner) q=true
  let labels := markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel vertices frame marks ret outer children q fat depth tag
  have relabel := weighted_sum_relabel_integer
    (markedTowerFiniteRoutedCellFixedTagListing fuel vertices frame marks ret outer children q fat depth tag)
    (subtypeListing (exitLiftEdgesListing targets pool (fun a => tag a=Fin.last depth)) (fun _ => allowed)) labels
    (fun source => consume (markedTowerFiniteRefinedChildSourceKey fuel vertices frame marks ret outer children q fat depth tag degree source))
    (fun edges => consume (markedTowerRefinedShooterLiftKey hard tag pool degree targets edges.val)) (fun _ => rfl)
  have masked := weighted_subtype_sum_integer
    (exitLiftEdgesListing targets pool (fun a => tag a=Fin.last depth)) (fun _ => allowed)
    (fun edges => consume (markedTowerRefinedShooterLiftKey hard tag pool degree targets edges))
  have relabel := relabel.trans masked
  have lift := marked_tower_refined_shooter_lift_ENTIRE_edges_consumer hard tag pool degree targets consume
  change (if allowed then weightedTableObservation (markedTowerRefinedLift targets.elements.length
    (markedTowerRefinedShooterPassWords hard tag pool degree)
    (subtypeListing pool (fun a => hard a ∧ tag a=Fin.last depth)).elements.length
    (subtypeListing pool (fun a => hard a ∧ tag a≠Fin.last depth)).elements.length
    (markedTowerRefinedShooterLastWord hard tag pool degree)) consume else 0)=_
  by_cases yes : allowed
  · simp only [yes,ite_true] at relabel ⊢
    exact lift.trans relabel.symm
  · simp only [yes,ite_false] at relabel ⊢
    exact (relabel.trans (sum_map_zero_integer _)).symm

/-- One exact physical W-signature contracts through the literal source
child_options branch to the ENTIRE independent native source-column stock.
This includes the actual return guard, hard prefix, sorted settled union,
zero-lift skip and all output collisions. -/
theorem marked_tower_finite_refined_ENTIRE_child_option_actual_source
    (settled : List Nat) (consume : MarkedTowerRefinedSourceSignature → Int) :
    let pool := markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat
    let targets := markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q
    let hard := fun a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat => marks a.val.val
    let hp := markedTowerRefinedShooterHardPrefix hard tag pool
    weightedTableObservation (markedTowerRefinedChildOptionAt targets.elements.length depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q)
      (markedTowerRefinedShooterHardVector hard tag pool,markedTowerRefinedShooterFreeVector hard tag pool degree,settled)) consume=
      ((markedTowerFiniteRoutedCellFixedTagListing fuel vertices frame marks ret outer children q fat depth tag).elements.map
        (fun source =>
          let lifted := markedTowerFiniteRefinedChildSourceKey fuel vertices frame marks ret outer children q fat depth tag degree source
          consume (hp,lifted.1,sortedMassList (settled++lifted.2)))).sum := by
  dsimp only
  let pool := markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat
  let targets := markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q
  let hard := fun a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat => marks a.val.val
  have slices := marked_tower_refined_shooter_ENTIRE_source_slices hard tag pool degree
  have counts := marked_tower_refined_shooter_ENTIRE_source_counts hard tag pool degree
  have nonempty := marked_tower_refined_shooter_ENTIRE_source_nonempty hard tag pool degree
  have guard : (decide (0<(markedTowerRefinedShooterHardPrefix hard tag pool).sum+
      (((markedTowerRefinedShooterPassWords hard tag pool degree).map sortedMassList).map List.length).sum)=
      levelActualReturnShot outer.val (ret.map frame.owner) q) ↔
      ((∃ a,tag a≠Fin.last depth) ↔ levelActualReturnShot outer.val (ret.map frame.owner) q=true) := by
    rw [←nonempty]
    cases levelActualReturnShot outer.val (ret.map frame.owner) q <;> simp
  change weightedTableObservation (markedTowerRefinedChildOptionAt targets.elements.length depth
    (levelActualReturnShot outer.val (ret.map frame.owner) q)
    (markedTowerRefinedShooterHardVector hard tag pool,markedTowerRefinedShooterFreeVector hard tag pool degree,settled)) consume=_
  unfold markedTowerRefinedChildOptionAt
  dsimp only
  rw [slices.1,slices.2.1,slices.2.2.1,slices.2.2.2]
  simp only [guard]
  have source := marked_tower_finite_refined_ENTIRE_fixed_child_source_consumer fuel vertices frame marks ret outer children q fat depth tag degree
    (fun lifted => consume (markedTowerRefinedShooterHardPrefix hard tag pool,lifted.1,sortedMassList (settled++lifted.2)))
  dsimp only at source
  by_cases allowed : (∃ a,tag a≠Fin.last depth) ↔ levelActualReturnShot outer.val (ret.map frame.owner) q=true
  · rw [ite_eq_left allowed,weighted_table_pushforward_observation,weighted_table_remove_zeros_observation,
      marked_tower_refined_lift_ENTIRE_sorted_inputs,counts.1]
    simpa only [allowed,ite_true] using source
  · simpa only [allowed,ite_false,weightedTableObservation,List.map_nil,List.sum_nil] using source

/-- Every complete child-options output fiber, including absent keys, counts
an actual independent physical source population and is therefore nonnegative. -/
theorem marked_tower_finite_refined_ENTIRE_child_option_actual_source_fiber
    (settled : List Nat) (wanted : MarkedTowerRefinedSourceSignature) :
    let pool := markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat
    let targets := markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q
    let hard := fun a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat => marks a.val.val
    weightedTableLookup (markedTowerRefinedChildOptionAt targets.elements.length depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q)
      (markedTowerRefinedShooterHardVector hard tag pool,markedTowerRefinedShooterFreeVector hard tag pool degree,settled)) wanted=
      (finiteCardinality ⟨subtypeListing
        (markedTowerFiniteRoutedCellFixedTagListing fuel vertices frame marks ret outer children q fat depth tag)
        (fun source =>
          let lifted := markedTowerFiniteRefinedChildSourceKey fuel vertices frame marks ret outer children q fat depth tag degree source
          (markedTowerRefinedShooterHardPrefix hard tag pool,lifted.1,sortedMassList (settled++lifted.2))=wanted)⟩ : Int) := by
  exact (marked_tower_finite_refined_ENTIRE_child_option_actual_source fuel vertices frame marks ret outer children q fat depth tag degree
    settled (fun key => if key=wanted then 1 else 0)).trans (finite_listing_indicator_count_integer _ _)

end RefinedActualFixedChildSource

/-- Actual partial degree, excluding only the child's fresh return, on the
finite recovered physical child. -/
noncomputable def markedTowerFiniteReturnedShooterPartialDegree {C : Type u}
    (fuel : Nat) (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (marks : C → Prop) (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q)
    (a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat) : Nat :=
  levelActualNonReturnDegree (optionListing (subtypeListing vertices (fun b => frame.owner b=q)))
    (markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat))
    (some none) (some a.val)

/-- The original graph determines its actual four shooter stocks, minimum
strata and partial degrees. Its literal child_options branch counts the whole
independent fixed-tag source fiber, retaining the actual source edges and both
source/edge inverses, without a supplied native grammar or graph equality. -/
theorem marked_tower_original_ancestor_refined_ENTIRE_child_option_source
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
    (settled : List Nat) (consume : MarkedTowerRefinedSourceSignature → Int) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let node := recovered.snd
    let fuel := 2*parent.vertices.elements.length
    let same := marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph state loopless accepted d ancestor positive
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    let q := markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame
    ∀ fat : MarkedTowerPhysicalCellFat frame q,
      let pool := markedTowerFiniteRootCellShootersListing fuel parent.vertices frame parent.marks contents.snd.fst.val q fat
      let tag := markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node same fat
      let hard := fun a : MarkedTowerFiniteReturnedShooters fuel parent.vertices frame parent.marks contents.snd.fst.val q fat => parent.marks a.val.val
      let degree := markedTowerFiniteReturnedShooterPartialDegree fuel parent.vertices frame parent.marks contents.snd.fst.val q fat
      let targets := markedTowerFiniteReturnedNonReturnTargetsListing frame parent.marks (some none) contents.fst q
      let routed := markedTowerFiniteAncestorChosenChildRoutedSources state d ancestor positive fuel frame node same fat
      let source : {source : MarkedTowerFiniteRoutedCellSources fuel parent.vertices frame parent.marks (some none) contents.fst contents.snd.fst.val q fat d // source.val.2=tag} := ⟨routed,rfl⟩
      let labels := markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel parent.vertices frame parent.marks (some none) contents.fst contents.snd.fst.val q fat d tag
      labels.backward (labels.forward source)=source ∧
      (∀ edges,labels.forward (labels.backward edges)=edges) ∧
      (∀ a,markedTowerFiniteAncestorNodeMinimum state d ancestor positive fuel frame node same a.val=some (tag a)) ∧
      (∀ a r,(labels.forward source).val.val a r ↔ (contents.snd.snd q).val a.val ⟨r.val,r.property.2⟩) ∧
      weightedTableObservation (markedTowerRefinedChildOptionAt targets.elements.length d
        (levelActualReturnShot contents.fst.val ((some none).map frame.owner) q)
        (markedTowerRefinedShooterHardVector hard tag pool,markedTowerRefinedShooterFreeVector hard tag pool degree,settled)) consume=
        ((markedTowerFiniteRoutedCellFixedTagListing fuel parent.vertices frame parent.marks (some none)
          contents.fst contents.snd.fst.val q fat d tag).elements.map (fun other =>
            let lifted := markedTowerFiniteRefinedChildSourceKey fuel parent.vertices frame parent.marks (some none)
              contents.fst contents.snd.fst.val q fat d tag degree other
            consume (markedTowerRefinedShooterHardPrefix hard tag pool,lifted.1,sortedMassList (settled++lifted.2)))).sum := by
  dsimp only
  intro fat
  refine ⟨LabelIso.left_inverse _ _,LabelIso.right_inverse _,?_,?_,?_⟩
  · intro a
    exact marked_tower_finite_ancestor_ENTIRE_actual_shooter_minimum_tag_spec state d ancestor positive _ _ _ _ fat a
  · intro a r
    rfl
  · exact marked_tower_finite_refined_ENTIRE_child_option_actual_source _ _ _ _ _ _ _ _ _ _ _ _ settled consume

end ReducibleFlow.Formal


/-! FR547: complete physical child signatures and actual parent degrees. -/

namespace ReducibleFlow.Formal
open Classical
universe u w

section RefinedCompletePhysicalChild
variable {V : Type u} {T : Type w} {depth : Nat}
variable (marks shoot : V → Prop) (tag : {v : V // shoot v} → Fin (depth+1))

abbrev MarkedTowerRefinedPhysicalSettled :=
  {v : V // ¬marks v ∧ ∀ hit : shoot v, tag ⟨v,hit⟩=Fin.last depth}

/-- The settled child pool consists of precisely the original nonshooters and
last-stratum shooters. The two maps retain the actual physical vertex. -/
noncomputable def markedTowerRefinedPhysicalSettledLabels :
    LabelIso (MarkedTowerRefinedPhysicalSettled marks shoot tag)
      ({v : V // ¬marks v ∧ ¬shoot v} ⊕
        MarkedTowerRefinedLastFree (fun a : {v : V // shoot v} => marks a.val) tag) where
  forward a := if hit : shoot a.val then .inr ⟨⟨a.val,hit⟩,a.property.1,a.property.2 hit⟩
    else .inl ⟨a.val,a.property.1,hit⟩
  backward a := match a with
    | .inl a => ⟨a.val,a.property.1,fun hit => False.elim (a.property.2 hit)⟩
    | .inr a => ⟨a.val.val,a.property.1,fun _ => a.property.2⟩
  left_inverse := by intro a; by_cases hit : shoot a.val <;> simp only [hit,dite_true,dite_false]
  right_inverse := by
    intro a
    rcases a with a|a
    · simp only [dite_eq_right a.property.2]
    · simp only [dite_eq_left a.val.property]

variable (vertices : FiniteListing V) (degree : V → Nat)

noncomputable def markedTowerRefinedPhysicalPriorSettledWord : List Nat :=
  sortedMassList ((subtypeListing vertices (fun v => ¬marks v ∧ ¬shoot v)).elements.map (fun a => degree a.val))

/-- Extend the actual physical degree by precisely its chosen source edges.
A nonshooter has no such edge. -/
noncomputable def markedTowerRefinedPhysicalExtendedDegree
    (targets : FiniteListing T)
    (edges : ExitLiftEdges T {v : V // shoot v} (fun a => tag a=Fin.last depth)) (v : V) : Nat :=
  degree v + if hit : shoot v then selectionSize targets.elements (edges.val ⟨v,hit⟩) else 0

noncomputable def markedTowerRefinedPhysicalChildSignature
    (targets : FiniteListing T)
    (edges : ExitLiftEdges T {v : V // shoot v} (fun a => tag a=Fin.last depth)) :
    MarkedTowerRefinedSourceSignature :=
  ((finListing depth).elements.map (fun i =>
      (subtypeListing vertices (fun v => marks v ∧ ∃ hit : shoot v,tag ⟨v,hit⟩=i.castSucc)).elements.length),
    (finListing depth).elements.map (fun i => sortedMassList
      ((subtypeListing vertices (fun v => ¬marks v ∧ ∃ hit : shoot v,tag ⟨v,hit⟩=i.castSucc)).elements.map
        (fun a => markedTowerRefinedPhysicalExtendedDegree shoot tag degree targets edges a.val))),
    sortedMassList ((subtypeListing vertices (fun v => ¬marks v ∧
      ∀ hit : shoot v,tag ⟨v,hit⟩=Fin.last depth)).elements.map
        (fun a => markedTowerRefinedPhysicalExtendedDegree shoot tag degree targets edges a.val)))

noncomputable def markedTowerRefinedPhysicalPassLabels (i : Fin depth) :
    LabelIso
      {a : MarkedTowerRefinedPassFree (fun a : {v : V // shoot v} => marks a.val) tag //
        markedTowerRefinedPassIndex (fun a => marks a.val) tag a=i}
      {v : V // ¬marks v ∧ ∃ hit : shoot v,tag ⟨v,hit⟩=i.castSucc} where
  forward a := ⟨a.val.val.val,a.val.property.1,a.val.val.property,
    Fin.ext (congrArg (fun j : Fin depth => j.val) a.property)⟩
  backward a := ⟨⟨⟨a.val,a.property.2.choose⟩,a.property.1,by
    intro last
    have same : i.val=depth := congrArg Fin.val (a.property.2.choose_spec.symm.trans last)
    have bound := i.isLt
    omega⟩,Fin.ext (congrArg (fun j : Fin (depth+1) => j.val) a.property.2.choose_spec)⟩
  left_inverse := by intro a; rfl
  right_inverse := by intro a; rfl

/-- Every ordered open degree bin is read on the full physical vertex pool. -/
theorem marked_tower_refined_ENTIRE_complete_child_open_coordinates
    (targets : FiniteListing T)
    (edges : ExitLiftEdges T {v : V // shoot v} (fun a => tag a=Fin.last depth)) :
    (markedTowerRefinedShooterLiftKey (fun a : {v : V // shoot v} => marks a.val) tag
      (subtypeListing vertices shoot) (fun a => degree a.val) targets edges).1=
      (markedTowerRefinedPhysicalChildSignature marks shoot tag vertices degree targets edges).2.1 := by
  rw [marked_tower_refined_shooter_lift_ENTIRE_key_coordinates]
  apply List.map_congr_left
  intro i _
  apply sorted_mass_permutation_equal
  let labels := markedTowerRefinedPhysicalPassLabels marks shoot tag i
  have perm := (label_iso_listing_permutation
    (tagFiberListing (subtypeListing (subtypeListing vertices shoot)
      (fun a => ¬marks a.val ∧ tag a≠Fin.last depth))
      (markedTowerRefinedPassIndex (fun a : {v : V // shoot v} => marks a.val) tag) i)
    (subtypeListing vertices (fun v => ¬marks v ∧ ∃ hit : shoot v,tag ⟨v,hit⟩=i.castSucc)) labels).map
      (fun a => markedTowerRefinedPhysicalExtendedDegree shoot tag degree targets edges a.val)
  simp only [List.map_map,Function.comp_def] at perm
  have coords : ∀ a : {a : MarkedTowerRefinedPassFree (fun a : {v : V // shoot v} => marks a.val) tag //
      markedTowerRefinedPassIndex (fun a : {v : V // shoot v} => marks a.val) tag a=i},
      markedTowerRefinedPhysicalExtendedDegree shoot tag degree targets edges (labels.forward a).val=
      degree a.val.val.val+selectionSize targets.elements (edges.val a.val.val) := by
    intro a
    exact dite_eq_left a.val.val.property |> congrArg (fun n => degree a.val.val.val+n)
  have same := List.map_congr_left (l :=
    (tagFiberListing (subtypeListing (subtypeListing vertices shoot)
      (fun a => ¬marks a.val ∧ tag a≠Fin.last depth))
      (markedTowerRefinedPassIndex (fun a : {v : V // shoot v} => marks a.val) tag) i).elements)
    (fun a _ => coords a)
  exact (List.Perm.of_eq same.symm).trans perm

/-- Every settled physical vertex occurs once, including unmarked entries.
Sorting is independent of the two complete listings and their order. -/
theorem marked_tower_refined_ENTIRE_complete_child_settled_coordinates
    (targets : FiniteListing T)
    (edges : ExitLiftEdges T {v : V // shoot v} (fun a => tag a=Fin.last depth)) :
    sortedMassList (markedTowerRefinedPhysicalPriorSettledWord marks shoot vertices degree ++
      (markedTowerRefinedShooterLiftKey (fun a : {v : V // shoot v} => marks a.val) tag
        (subtypeListing vertices shoot) (fun a => degree a.val) targets edges).2)=
      (markedTowerRefinedPhysicalChildSignature marks shoot tag vertices degree targets edges).2.2 := by
  rw [marked_tower_refined_shooter_lift_ENTIRE_key_coordinates]
  change sortedMassList (sortedMassList _++sortedMassList _)=_
  rw [marked_tower_refined_degree_lift_ENTIRE_sort_left,marked_tower_refined_degree_lift_ENTIRE_sort_right]
  apply sorted_mass_permutation_equal
  let first := subtypeListing vertices (fun v => ¬marks v ∧ ¬shoot v)
  let last := subtypeListing (subtypeListing vertices shoot) (fun a => ¬marks a.val ∧ tag a=Fin.last depth)
  let labels := markedTowerRefinedPhysicalSettledLabels marks shoot tag
  have perm := (label_iso_listing_permutation
    (subtypeListing vertices (fun v => ¬marks v ∧ ∀ hit : shoot v,tag ⟨v,hit⟩=Fin.last depth))
    (sumListing first last) labels).map
      (fun a => match a with
        | .inl a => degree a.val
        | .inr a => degree a.val.val+selectionSize targets.elements (edges.val a.val))
  have coords : ∀ a : MarkedTowerRefinedPhysicalSettled marks shoot tag,
      (match labels.forward a with
        | .inl a => degree a.val
        | .inr a => degree a.val.val+selectionSize targets.elements (edges.val a.val))=
      markedTowerRefinedPhysicalExtendedDegree shoot tag degree targets edges a.val := by
    intro a
    dsimp only [labels,markedTowerRefinedPhysicalSettledLabels,markedTowerRefinedPhysicalExtendedDegree]
    by_cases hit : shoot a.val <;> simp only [hit,dite_true,dite_false,Nat.add_zero]
  simp only [List.map_map,Function.comp_def] at perm
  have left := List.map_congr_left (l :=
    (subtypeListing vertices (fun v => ¬marks v ∧ ∀ hit : shoot v,tag ⟨v,hit⟩=Fin.last depth)).elements)
    (fun a _ => coords a)
  have joined := (List.Perm.of_eq left.symm).trans perm
  simpa only [sumListing,List.map_append,List.map_map,Function.comp_def] using joined.symm

/-- Hard coordinates also count actual physical vertices, with no supplied
histogram or grammar assumption. -/
theorem marked_tower_refined_ENTIRE_complete_child_hard_coordinates :
    markedTowerRefinedShooterHardPrefix (fun a : {v : V // shoot v} => marks a.val) tag
      (subtypeListing vertices shoot)=
      (finListing depth).elements.map (fun i =>
        (subtypeListing vertices (fun v => marks v ∧ ∃ hit : shoot v,tag ⟨v,hit⟩=i.castSucc)).elements.length) := by
  apply List.map_congr_left
  intro i _
  rw [marked_tower_refined_shooter_ENTIRE_hard_prefix_coordinates]
  let labels : LabelIso
      {a : {v : V // shoot v} // marks a.val ∧ tag a=i.castSucc}
      {v : V // marks v ∧ ∃ hit : shoot v,tag ⟨v,hit⟩=i.castSucc} := {
    forward := fun a => ⟨a.val.val,a.property.1,a.val.property,a.property.2⟩
    backward := fun a => ⟨⟨a.val,a.property.2.choose⟩,a.property.1,a.property.2.choose_spec⟩
    left_inverse := by intro a; rfl
    right_inverse := by intro a; rfl }
  exact bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

/-- Join the literal child contraction's three coordinates to the complete
physical signature, with the incoming settled word derived from all nonshooters. -/
theorem marked_tower_refined_ENTIRE_complete_child_signature
    (targets : FiniteListing T)
    (edges : ExitLiftEdges T {v : V // shoot v} (fun a => tag a=Fin.last depth)) :
    (markedTowerRefinedShooterHardPrefix (fun a : {v : V // shoot v} => marks a.val) tag (subtypeListing vertices shoot),
      (markedTowerRefinedShooterLiftKey (fun a : {v : V // shoot v} => marks a.val) tag
        (subtypeListing vertices shoot) (fun a => degree a.val) targets edges).1,
      sortedMassList (markedTowerRefinedPhysicalPriorSettledWord marks shoot vertices degree ++
        (markedTowerRefinedShooterLiftKey (fun a : {v : V // shoot v} => marks a.val) tag
          (subtypeListing vertices shoot) (fun a => degree a.val) targets edges).2))=
      markedTowerRefinedPhysicalChildSignature marks shoot tag vertices degree targets edges := by
  exact Prod.ext (marked_tower_refined_ENTIRE_complete_child_hard_coordinates marks shoot tag vertices)
    (Prod.ext (marked_tower_refined_ENTIRE_complete_child_open_coordinates marks shoot tag vertices degree targets edges)
      (marked_tower_refined_ENTIRE_complete_child_settled_coordinates marks shoot tag vertices degree targets edges))

end RefinedCompletePhysicalChild

section FiniteCompletePhysicalChild
variable {C : Type u}
variable (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks)
variable (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) (depth : Nat)
variable (tag : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Fin (depth+1))

/-- Partial degree for EVERY returned-child physical vertex, including its
entry and nonshooters. Only the fresh return is excluded. -/
noncomputable def markedTowerFiniteReturnedBodyPartialDegree
    (a : SelfcoreTowerCell frame.owner q) : Nat :=
  levelActualNonReturnDegree (optionListing (subtypeListing vertices (fun b => frame.owner b=q)))
    (markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat))
    (some none) (some a)

/-- The complete incoming child signature is derived from the actual graph:
physical marked shooter counts, ordered unmarked shooter bins, and ALL already
settled unmarked nonshooters. No dictionary correctness is assumed. -/
noncomputable def markedTowerFiniteRefinedChildInputSignature : MarkedTowerRefinedSourceSignature :=
  let pool := markedTowerFiniteRootCellShootersListing fuel vertices frame marks children q fat
  let hard := fun a : MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat => marks a.val.val
  let shoot := fun a : SelfcoreTowerCell frame.owner q =>
    markedTowerPhysicalTreeRelation (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none
  let degree := markedTowerFiniteReturnedBodyPartialDegree fuel vertices frame marks children q fat
  (markedTowerRefinedShooterHardVector hard tag pool,
    markedTowerRefinedShooterFreeVector hard tag pool (fun a => degree a.val),
    markedTowerRefinedPhysicalPriorSettledWord (fun a => marks a.val) shoot
      (subtypeListing vertices (fun a => frame.owner a=q)) degree)

/-- The outgoing signature is measured directly on the complete physical
child, with its actual independent source-column edge increments. -/
noncomputable def markedTowerFiniteRefinedChildCompleteSourceSignature
    (source : {source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret outer children q fat depth //
      source.val.2=tag}) : MarkedTowerRefinedSourceSignature :=
  markedTowerRefinedPhysicalChildSignature (fun a => marks a.val)
    (fun a => markedTowerPhysicalTreeRelation
      (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none)
    tag (subtypeListing vertices (fun a => frame.owner a=q))
    (markedTowerFiniteReturnedBodyPartialDegree fuel vertices frame marks children q fat)
    (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
    ((markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel vertices frame marks ret outer children q fat depth tag).forward source).val

/-- One literal native child_options branch equals the ENTIRE independent
source stock measured by its complete physical signature. The incoming settled
word is the actual graph's nonshooters, rather than an extra supplied argument. -/
theorem marked_tower_finite_refined_ENTIRE_complete_child_source_consumer
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedChildOptionAt
      (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q).elements.length depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q)
      (markedTowerFiniteRefinedChildInputSignature fuel vertices frame marks children q fat depth tag)) consume=
      ((markedTowerFiniteRoutedCellFixedTagListing fuel vertices frame marks ret outer children q fat depth tag).elements.map
        (fun source => consume (markedTowerFiniteRefinedChildCompleteSourceSignature
          fuel vertices frame marks ret outer children q fat depth tag source))).sum := by
  let shoot := fun a : SelfcoreTowerCell frame.owner q => markedTowerPhysicalTreeRelation
    (markedTowerFiniteRootDecodedChildren fuel vertices frame marks children q fat) (some a) none
  let degree := markedTowerFiniteReturnedBodyPartialDegree fuel vertices frame marks children q fat
  let settled := markedTowerRefinedPhysicalPriorSettledWord (fun a => marks a.val) shoot
    (subtypeListing vertices (fun a => frame.owner a=q)) degree
  refine (marked_tower_finite_refined_ENTIRE_child_option_actual_source fuel vertices frame marks ret outer children q fat depth tag
    (fun a => degree a.val) settled consume).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro source _
  apply congrArg consume
  exact marked_tower_refined_ENTIRE_complete_child_signature (fun a => marks a.val) shoot tag
    (subtypeListing vertices (fun a => frame.owner a=q)) degree
    (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q)
    ((markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel vertices frame marks ret outer children q fat depth tag).forward source).val

/-- Every complete physical child signature fiber is an exact nonnegative
cardinality, including keys absent from the literal source dictionary. -/
theorem marked_tower_finite_refined_ENTIRE_complete_child_source_fiber
    (wanted : MarkedTowerRefinedSourceSignature) :
    weightedTableLookup (markedTowerRefinedChildOptionAt
      (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q).elements.length depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q)
      (markedTowerFiniteRefinedChildInputSignature fuel vertices frame marks children q fat depth tag)) wanted=
      (finiteCardinality ⟨subtypeListing
        (markedTowerFiniteRoutedCellFixedTagListing fuel vertices frame marks ret outer children q fat depth tag)
        (fun source => markedTowerFiniteRefinedChildCompleteSourceSignature
          fuel vertices frame marks ret outer children q fat depth tag source=wanted)⟩ : Int) := by
  exact (marked_tower_finite_refined_ENTIRE_complete_child_source_consumer fuel vertices frame marks ret outer children q fat depth tag
    (fun key => if key=wanted then 1 else 0)).trans (finite_listing_indicator_count_integer _ _)

end FiniteCompletePhysicalChild

/-- Complete physical signatures at the ACTUAL canonical original ancestor:
all nonshooters and the unmarked entry are included, while canonical minimum
exit tags and each original source edge are retained through both inverse maps. -/
theorem marked_tower_original_ancestor_refined_ENTIRE_complete_child_source
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let node := recovered.snd
    let fuel := 2*parent.vertices.elements.length
    let same := marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph state loopless accepted d ancestor positive
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    let q := markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame
    ∀ fat : MarkedTowerPhysicalCellFat frame q,
      let tag := markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node same fat
      let targets := markedTowerFiniteReturnedNonReturnTargetsListing frame parent.marks (some none) contents.fst q
      let routed := markedTowerFiniteAncestorChosenChildRoutedSources state d ancestor positive fuel frame node same fat
      let source : {source : MarkedTowerFiniteRoutedCellSources fuel parent.vertices frame parent.marks (some none) contents.fst contents.snd.fst.val q fat d // source.val.2=tag} := ⟨routed,rfl⟩
      let labels := markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel parent.vertices frame parent.marks (some none) contents.fst contents.snd.fst.val q fat d tag
      labels.backward (labels.forward source)=source ∧
      (∀ edges,labels.forward (labels.backward edges)=edges) ∧
      (∀ a,markedTowerFiniteAncestorNodeMinimum state d ancestor positive fuel frame node same a.val=some (tag a)) ∧
      (∀ a r,(labels.forward source).val.val a r ↔ (contents.snd.snd q).val a.val ⟨r.val,r.property.2⟩) ∧
      weightedTableObservation (markedTowerRefinedChildOptionAt targets.elements.length d
        (levelActualReturnShot contents.fst.val ((some none).map frame.owner) q)
        (markedTowerFiniteRefinedChildInputSignature fuel parent.vertices frame parent.marks contents.snd.fst.val q fat d tag)) consume=
        ((markedTowerFiniteRoutedCellFixedTagListing fuel parent.vertices frame parent.marks (some none)
          contents.fst contents.snd.fst.val q fat d tag).elements.map (fun other =>
            consume (markedTowerFiniteRefinedChildCompleteSourceSignature fuel parent.vertices frame parent.marks (some none)
              contents.fst contents.snd.fst.val q fat d tag other))).sum := by
  dsimp only
  intro fat
  refine ⟨LabelIso.left_inverse _ _,LabelIso.right_inverse _,?_,?_,?_⟩
  · intro a
    exact marked_tower_finite_ancestor_ENTIRE_actual_shooter_minimum_tag_spec state d ancestor positive _ _ _ _ fat a
  · intro a r
    rfl
  · exact marked_tower_finite_refined_ENTIRE_complete_child_source_consumer _ _ _ _ _ _ _ _ _ _ _ consume


/-- Internal physical targets are exactly the returned child's targets other
than its fresh return; both maps preserve the actual target vertex. -/
theorem marked_tower_physical_ENTIRE_child_internal_partial_degree
    {C : Type u} (vertices : FiniteListing C) (frame : MarkedTowerPhysicalLevelFrame C)
    (children : ∀ q,MarkedTowerPhysicalCellFat frame q →
      MarkedTowerPhysicalTreeCode (Option (SelfcoreTowerCell frame.owner q)))
    (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q)
    (a : SelfcoreTowerCell frame.owner q) :
    graphOutDegree vertices (markedTowerPhysicalTreeInternal frame children) a.val=
      levelActualNonReturnDegree (optionListing (subtypeListing vertices (fun b => frame.owner b=q)))
        (markedTowerPhysicalTreeRelation (children q fat)) (some none) (some a) := by
  rw [graph_outdegree_row_count]
  unfold levelActualNonReturnDegree
  rw [←selection_size_listing]
  let labels : LabelIso
      {b : C // markedTowerPhysicalTreeInternal frame children a.val b}
      {b : Option (SelfcoreTowerCell frame.owner q) // some none≠some b ∧
        markedTowerPhysicalTreeRelation (children q fat) (some a) b} := {
    forward := fun b =>
      let same : frame.owner b.val=q := by
        obtain ⟨r,ha,hb,_,_⟩ := b.property
        exact hb.trans (ha.symm.trans a.property)
      ⟨some ⟨b.val,same⟩,⟨(by intro impossible; cases impossible),
        (marked_tower_physical_tree_internal_ALL_cell_edges frame children q fat a ⟨b.val,same⟩).mp b.property⟩⟩
    backward := fun b => match b with
      | ⟨none,h⟩ => False.elim (h.1 rfl)
      | ⟨some b,h⟩ => ⟨b.val,(marked_tower_physical_tree_internal_ALL_cell_edges frame children q fat a b).mpr h.2⟩
    left_inverse := by intro b; rfl
    right_inverse := by
      rintro ⟨b,h⟩
      cases b with
      | none => exact False.elim (h.1 rfl)
      | some b => rfl }
  exact bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

section FiniteCompleteActualParentDegrees
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (header : C) (marks : C → Prop) (ret : Option C)
variable (node : {node : MarkedTowerFiniteNativeRecursiveNodeContents fuel vertices frame marks ret //
  MarkedTowerFiniteNativeRecursiveNodeCompatible fuel vertices frame header marks ret node})
variable (root : frame.entry frame.root=header)
variable (q : frame.quotient) (fat : MarkedTowerPhysicalCellFat frame q) (depth : Nat)
variable (tag : MarkedTowerFiniteReturnedShooters fuel vertices frame marks node.val.snd.2 q fat → Fin (depth+1))
variable (source : {source : MarkedTowerFiniteRoutedCellSources fuel vertices frame marks ret node.val.fst node.val.snd.2 q fat depth //
  source.val.2=tag})
variable (same : source.val.val.1=
  ((markedTowerFiniteReturnedLiftContentsLabels fuel vertices frame marks ret header root).forward node).snd.snd q)

include same in
/-- The actual assembled-parent nonreturn degree is the recovered child's
partial degree plus exactly the selected nonreturn source edges, for EVERY
child vertex. Nonshooters contribute zero; the unmarked entry is retained. -/
theorem marked_tower_finite_refined_ENTIRE_complete_child_actual_parent_degree
    (a : SelfcoreTowerCell frame.owner q) (outside : ret.map frame.owner≠some q) :
    markedTowerRefinedPhysicalExtendedDegree
      (fun a => markedTowerPhysicalTreeRelation
        (markedTowerFiniteRootDecodedChildren fuel vertices frame marks node.val.snd.2 q fat) (some a) none)
      tag (markedTowerFiniteReturnedBodyPartialDegree fuel vertices frame marks node.val.snd.2 q fat)
      (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret node.val.fst q)
      ((markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel vertices frame marks ret node.val.fst node.val.snd.2 q fat depth tag).forward source).val a=
    levelActualNonReturnDegree vertices
      (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
        (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node.val))) ret a.val := by
  let actual := markedTowerPhysicalNativeContentsFrame frame marks (ret.map frame.owner) node.val.fst
  let children := markedTowerFiniteRootDecodedChildren fuel vertices frame marks node.val.snd.2
  have accepted := marked_tower_finite_native_ENTIRE_recursive_node_accepted fuel vertices frame header marks ret node.val node.property
  let data := markedTowerPhysicalTreeInflationData vertices actual node.val.snd.1 children accepted.2.1
  have pins := marked_tower_physical_native_ENTIRE_return_coordinates actual node.val.snd.1 children marks ret accepted.1
  have out : ret.map frame.owner≠some (frame.owner a.val) := by simpa only [a.property] using outside
  have degree := marked_tower_physical_ENTIRE_refined_inflatable_slot vertices actual node.val.snd.1 children accepted.2.1
    (ret.map frame.owner) a.val out
  have parent := congrArg Prod.fst degree
  change levelActualNonReturnDegree vertices
    (markedTowerPhysicalTreeRelation (markedTowerFiniteNativePhysicalContentsDecode fuel vertices frame marks ret
      (markedTowerFiniteNativeRecursiveNodePhysicalContents fuel vertices frame marks ret node.val)))
    ((ret.map frame.owner).map frame.entry) a.val=markedTowerInflationNonReturnDegree vertices frame.vertices data (ret.map frame.owner) a.val at parent
  have pin : (ret.map frame.owner).map frame.entry=ret := pins.1
  rw [pin] at parent
  apply Eq.trans ?_ parent.symm
  change markedTowerRefinedPhysicalExtendedDegree _ _ _ _ _ a=
    graphOutDegree vertices (markedTowerPhysicalTreeInternal actual children) a.val+
      selectionSize frame.vertices.elements (fun r => ret.map frame.owner≠some r ∧ data.outgoing a.val r)
  rw [marked_tower_physical_ENTIRE_child_internal_partial_degree vertices actual children q fat a]
  apply congrArg (fun extra => markedTowerFiniteReturnedBodyPartialDegree fuel vertices frame marks node.val.snd.2 q fat a+extra)
  let targets := markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret node.val.fst q
  let edges := ((markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel vertices frame marks ret node.val.fst node.val.snd.2 q fat depth tag).forward source).val
  have support : ∀ r,data.outgoing a.val r → node.val.fst.val q r := by
    intro r shot
    have supported := data.outgoing_supported a.val r shot
    change node.val.fst.val (frame.owner a.val) r at supported
    exact a.property ▸ supported
  have row : ∀ r : MarkedTowerFiniteReturnedSourceTargets frame marks ret node.val.fst q,
      source.val.val.1.val a r ↔ data.outgoing a.val r.val := by
    intro r
    have roweq := congrArg (fun cell : MarkedTowerFiniteReturnedCellSources fuel vertices frame marks ret node.val.fst node.val.snd.2 q => cell.val a r) same
    change source.val.val.1.val a r=(node.val.snd.1 ⟨(q,r.val),r.property⟩).val a at roweq
    apply (Iff.of_eq roweq).trans
    constructor
    · intro hit
      exact ⟨⟨(q,r.val),r.property⟩,a.property,rfl,hit⟩
    · rintro ⟨⟨⟨s,t⟩,arc⟩,ha,equal,hit⟩
      have owner : s=q := ha.symm.trans a.property
      subst s
      change t=r.val at equal
      subst t
      exact hit
  change (if hit : markedTowerPhysicalTreeRelation (children q fat) (some a) none then
    selectionSize targets.elements (edges.val ⟨a,hit⟩) else 0)=_
  by_cases hit : markedTowerPhysicalTreeRelation (children q fat) (some a) none
  · rw [dite_eq_left hit,←selection_size_listing,←selection_size_listing]
    let labels : LabelIso
        {r : MarkedTowerFiniteReturnedNonReturnTargets frame marks ret node.val.fst q // edges.val ⟨a,hit⟩ r}
        {r : frame.quotient // ret.map frame.owner≠some r ∧ data.outgoing a.val r} := {
      forward := fun r => ⟨r.val.val,r.val.property.1,(row ⟨r.val.val,r.val.property.2⟩).mp r.property⟩
      backward := fun r => ⟨⟨r.val,r.property.1,support r.val r.property.2⟩,
        (row ⟨r.val,support r.val r.property.2⟩).mpr r.property.2⟩
      left_inverse := by intro r; rfl
      right_inverse := by intro r; rfl }
    exact bijection_listing_length _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse
  · rw [dite_eq_right hit]
    symm
    apply (selection_size_zero_iff_absent frame.vertices _).mpr
    intro r selected
    exact hit ((source.val.val.1.property.2 fat a).mp
      ⟨⟨r,support r selected.2⟩,(row _).mpr selected.2⟩)

end FiniteCompleteActualParentDegrees

/-- A complete physical signature read directly from its degree function.
Open and settled words partition the unmarked physical child by actual exits. -/
noncomputable def markedTowerRefinedPhysicalStratumSignature
    {V : Type u} {depth : Nat} (marks shoot : V → Prop)
    (tag : {v : V // shoot v} → Fin (depth+1)) (vertices : FiniteListing V)
    (degree : V → Nat) : MarkedTowerRefinedSourceSignature :=
  ((finListing depth).elements.map (fun i =>
      (subtypeListing vertices (fun v => marks v ∧ ∃ hit : shoot v,tag ⟨v,hit⟩=i.castSucc)).elements.length),
    (finListing depth).elements.map (fun i => sortedMassList
      ((subtypeListing vertices (fun v => ¬marks v ∧ ∃ hit : shoot v,tag ⟨v,hit⟩=i.castSucc)).elements.map
        (fun a => degree a.val))),
    sortedMassList ((subtypeListing vertices (fun v => ¬marks v ∧
      ∀ hit : shoot v,tag ⟨v,hit⟩=Fin.last depth)).elements.map (fun a => degree a.val)))

/-- At the original canonical ancestor the selected source key reads the
ACTUAL parent's degree at every physical child vertex. No equality of graphs,
return-slot exclusion, signature, grammar or source rows is a supplied premise. -/
theorem marked_tower_original_ancestor_refined_ENTIRE_complete_child_actual_degree_signature
    (state : MarkedStrongState.{u}) (loopless : Loopless state.relation)
    (accepted : state.AllMarksValid ∧ CoreSelfcoreShape state)
    (d : Nat) (ancestor : TowerPhysicalAncestorFrame state (d+1)) (positive : 0<d) :
    let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
    let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
    let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
    let node := recovered.snd
    let fuel := 2*parent.vertices.elements.length
    let same := marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph state loopless accepted d ancestor positive
    let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
    let q := markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame
    ∀ fat : MarkedTowerPhysicalCellFat frame q,
      let shoot := fun a : SelfcoreTowerCell frame.owner q => markedTowerPhysicalTreeRelation
        (markedTowerFiniteRootDecodedChildren fuel parent.vertices frame parent.marks contents.snd.fst.val q fat) (some a) none
      let tag := markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node same fat
      let routed := markedTowerFiniteAncestorChosenChildRoutedSources state d ancestor positive fuel frame node same fat
      let source : {source : MarkedTowerFiniteRoutedCellSources fuel parent.vertices frame parent.marks (some none) contents.fst contents.snd.fst.val q fat d // source.val.2=tag} := ⟨routed,rfl⟩
      markedTowerFiniteRefinedChildCompleteSourceSignature fuel parent.vertices frame parent.marks (some none)
        contents.fst contents.snd.fst.val q fat d tag source=
      markedTowerRefinedPhysicalStratumSignature (fun a => parent.marks a.val) shoot tag
        (subtypeListing parent.vertices (fun a => frame.owner a=q))
        (fun a => levelActualNonReturnDegree parent.vertices parent.relation (some none) a.val) := by
  dsimp only
  intro fat
  let parent := MarkedTowerOriginalAncestorNumericParent state d ancestor positive
  let recovered := markedTowerOriginalAncestorFiniteRecursiveRecovery state loopless accepted d ancestor positive
  let frame := markedTowerFiniteEntryShapeFrame parent.vertices recovered.fst.val
  let node := recovered.snd
  let fuel := 2*parent.vertices.elements.length
  let graph := marked_tower_original_ancestor_ENTIRE_finite_recursive_recovery_actual_graph state loopless accepted d ancestor positive
  let contents := markedTowerFiniteAncestorNodeLiftContents state d ancestor positive fuel frame node
  let q := markedTowerFiniteAncestorNodeChildSlot state d ancestor positive frame
  let shoot := fun a : SelfcoreTowerCell frame.owner q => markedTowerPhysicalTreeRelation
    (markedTowerFiniteRootDecodedChildren fuel parent.vertices frame parent.marks contents.snd.fst.val q fat) (some a) none
  let tag := markedTowerFiniteAncestorChosenChildFullExitTag state d ancestor positive fuel frame node graph fat
  let routed := markedTowerFiniteAncestorChosenChildRoutedSources state d ancestor positive fuel frame node graph fat
  let source : {source : MarkedTowerFiniteRoutedCellSources fuel parent.vertices frame parent.marks (some none) contents.fst contents.snd.fst.val q fat d // source.val.2=tag} := ⟨routed,rfl⟩
  have outside : (some none).map frame.owner≠some q := by
    intro same
    have owner : frame.owner none=q := Option.some.inj same
    have inside := (marked_tower_finite_ancestor_ENTIRE_actual_child_cell state d ancestor positive fuel frame node graph none).mpr owner
    exact inside
  have degrees : markedTowerRefinedPhysicalExtendedDegree shoot tag
      (markedTowerFiniteReturnedBodyPartialDegree fuel parent.vertices frame parent.marks contents.snd.fst.val q fat)
      (markedTowerFiniteReturnedNonReturnTargetsListing frame parent.marks (some none) contents.fst q)
      ((markedTowerFiniteRoutedCellFixedTagEdgesLabels fuel parent.vertices frame parent.marks (some none)
        contents.fst contents.snd.fst.val q fat d tag).forward source).val=
      (fun a => levelActualNonReturnDegree parent.vertices parent.relation (some none) a.val) := by
    funext a
    exact (marked_tower_finite_refined_ENTIRE_complete_child_actual_parent_degree fuel parent.vertices frame parent.header parent.marks
      (some none) node node.property.1 q fat d tag source rfl a outside).trans
      (congrArg (fun E => levelActualNonReturnDegree parent.vertices E (some none) a.val) graph)
  exact congrArg (markedTowerRefinedPhysicalStratumSignature (fun a => parent.marks a.val) shoot tag
    (subtypeListing parent.vertices (fun a => frame.owner a=q))) degrees

end ReducibleFlow.Formal


/-! FR548: complete all-sibling source census and exact ordered-children DP quotient. -/

set_option autoImplicit false

namespace ReducibleFlow.Formal
open Classical
universe u w z

/-- The complete key carried by the literal ordered-children DP. -/
abbrev MarkedTowerRefinedChildrenState := Nat × Nat × Nat × MarkedTowerRefinedSourceSignature

abbrev MarkedTowerRefinedWDictionaryTable :=
  Nat → Nat → Bool → Nat → FiniteWeightedTable MarkedTowerRefinedSourceSignature

def markedTowerRefinedChildrenZero (depth : Nat) : MarkedTowerRefinedSourceSignature :=
  (List.replicate depth 0,List.replicate depth [],[])

/-- Literal ordered coordinate sums and sorted unions; bins keep their
ancestor indices rather than being sorted as an outer word. -/
def markedTowerRefinedChildrenMerge (depth : Nat)
    (acc added : MarkedTowerRefinedSourceSignature) : MarkedTowerRefinedSourceSignature :=
  ((List.range depth).map (fun i => acc.1.getD i 0+added.1.getD i 0),
    (List.range depth).map (fun i => sortedMassList (acc.2.1.getD i []++added.2.1.getD i [])),
    sortedMassList (acc.2.2++added.2.2))

noncomputable def markedTowerRefinedChildrenRowOptions
    (childW : MarkedTowerRefinedWDictionaryTable) (depth : Nat)
    (row : MarkedTowerNumericChildRow) (input : Nat × Bool) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  markedTowerRefinedChildOptionsFromTable input.1 depth input.2
    (childW row.1 row.2.1 row.2.2 (depth+1))

def markedTowerRefinedChildrenLabelFactor (free proper : Nat) (row : MarkedTowerNumericChildRow) : Nat :=
  Binomial free (row.1-row.2.1)*Binomial proper row.2.1*(if row.2.2 then row.2.1 else 1)

def markedTowerRefinedChildrenAdvance (depth : Nat) (row : MarkedTowerNumericChildRow)
    (state : MarkedTowerRefinedChildrenState) (added : MarkedTowerRefinedSourceSignature) :
    MarkedTowerRefinedChildrenState :=
  (state.1-row.1,state.2.1-row.2.1,state.2.2.1-(row.1-row.2.1),
    markedTowerRefinedChildrenMerge depth state.2.2.2 added)

/-- One actual source-loop row, retaining its explicit free-pool guard,
zero label-factor skip, signed option coefficients and remaining pools. -/
noncomputable def markedTowerRefinedChildrenRowTransition
    (childW : MarkedTowerRefinedWDictionaryTable) (depth : Nat)
    (input : Nat × Bool) (state : MarkedTowerRefinedChildrenState)
    (row : MarkedTowerNumericChildRow) : FiniteWeightedTable MarkedTowerRefinedChildrenState :=
  if state.2.2.1<row.1-row.2.1 then [] else
    let labels := markedTowerRefinedChildrenLabelFactor state.2.2.1 state.2.1 row
    if labels=0 then [] else
      weightedTableScale (labels : Int) (weightedTablePushforward
        (markedTowerRefinedChildrenAdvance depth row state)
        (markedTowerRefinedChildrenRowOptions childW depth row input))

noncomputable def markedTowerRefinedChildrenTransition
    (childW : MarkedTowerRefinedWDictionaryTable) (depth : Nat)
    (input : Nat × Bool) (state : MarkedTowerRefinedChildrenState) :
    FiniteWeightedTable MarkedTowerRefinedChildrenState :=
  (List.range' 2 (state.1-1)).flatMap (fun size =>
    (List.range' 1 (min state.2.1 size)).flatMap (fun marks =>
      boolListing.elements.flatMap (fun em =>
        markedTowerRefinedChildrenRowTransition childW depth input state (size,marks,em))))

/-- The literal states/nxt dictionaries: collisions are coalesced after
EVERY ordered slot, including collisions of the remaining pools. -/
noncomputable def markedTowerRefinedChildrenDP
    (childW : MarkedTowerRefinedWDictionaryTable) (depth : Nat) :
    List (Nat × Bool) → FiniteWeightedTable MarkedTowerRefinedChildrenState →
      FiniteWeightedTable MarkedTowerRefinedChildrenState
  | [],states => states
  | input::inputs,states => markedTowerRefinedChildrenDP childW depth inputs
      (weightedTableCoalesce (weightedTableBind states (markedTowerRefinedChildrenTransition childW depth input)))

/-- Independent ordered derivations. Repeated states remain separate and
each branch coefficient is multiplied before any dictionary quotient. -/
noncomputable def markedTowerRefinedChildrenDerivations
    (childW : MarkedTowerRefinedWDictionaryTable) (depth : Nat) :
    List (Nat × Bool) → MarkedTowerRefinedChildrenState →
      FiniteWeightedTable MarkedTowerRefinedChildrenState
  | [],state => [(state,1)]
  | input::inputs,state => weightedTableBind
      (markedTowerRefinedChildrenTransition childW depth input state)
      (markedTowerRefinedChildrenDerivations childW depth inputs)

theorem marked_tower_refined_children_DP_ENTIRE_derivation_quotient
    (childW : MarkedTowerRefinedWDictionaryTable) (depth : Nat) (inputs : List (Nat × Bool))
    (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (consume : MarkedTowerRefinedChildrenState → Int) :
    weightedTableObservation (markedTowerRefinedChildrenDP childW depth inputs states) consume=
      weightedTableObservation states (fun state => weightedTableObservation
        (markedTowerRefinedChildrenDerivations childW depth inputs state) consume) := by
  induction inputs generalizing states with
  | nil =>
    simp only [markedTowerRefinedChildrenDP,markedTowerRefinedChildrenDerivations,
      weightedTableObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.one_mul,Int.add_zero]
  | cons input inputs ih =>
    rw [markedTowerRefinedChildrenDP,ih,weighted_table_coalesce_observation,weighted_table_bind_observation]
    apply weighted_table_observation_congr
    intro state
    exact (weighted_table_bind_observation _ _ _).symm

noncomputable def markedTowerRefinedChildrenFinal
    (states : FiniteWeightedTable MarkedTowerRefinedChildrenState) :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  weightedTableCoalesce (weightedTableBind states (fun state =>
    if state.1=0 ∧ state.2.1=0 then [(state.2.2.2,1)] else []))

noncomputable def markedTowerRefinedChildrenDictionary
    (childW : MarkedTowerRefinedWDictionaryTable) (depth : Nat) (inputs : List (Nat × Bool))
    (size proper free : Nat) : FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  markedTowerRefinedChildrenFinal (markedTowerRefinedChildrenDP childW depth inputs
    [((size,proper,free,markedTowerRefinedChildrenZero depth),1)])

theorem marked_tower_refined_children_final_ENTIRE_consumer
    (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedChildrenFinal states) consume=
      weightedTableObservation states (fun state =>
        if state.1=0 ∧ state.2.1=0 then consume state.2.2.2 else 0) := by
  rw [markedTowerRefinedChildrenFinal,weighted_table_coalesce_observation,weighted_table_bind_observation]
  apply weighted_table_observation_congr
  intro state
  split <;> simp only [weightedTableObservation,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Int.one_mul,Int.add_zero]

/-- All orders, signed coefficients and absent output keys are retained.
The final free-pool coordinate is deliberately not required to vanish. -/
theorem marked_tower_refined_children_ENTIRE_ordered_derivations
    (childW : MarkedTowerRefinedWDictionaryTable) (depth : Nat) (inputs : List (Nat × Bool))
    (size proper free : Nat) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedChildrenDictionary childW depth inputs size proper free) consume=
      weightedTableObservation (markedTowerRefinedChildrenDerivations childW depth inputs
        (size,proper,free,markedTowerRefinedChildrenZero depth))
        (fun state => if state.1=0 ∧ state.2.1=0 then consume state.2.2.2 else 0) := by
  rw [markedTowerRefinedChildrenDictionary,marked_tower_refined_children_final_ENTIRE_consumer,
    marked_tower_refined_children_DP_ENTIRE_derivation_quotient]
  simp only [weightedTableObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.one_mul,Int.add_zero]

theorem marked_tower_refined_children_ENTIRE_empty_slots
    (childW : MarkedTowerRefinedWDictionaryTable) (depth size proper free : Nat)
    (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedChildrenDictionary childW depth [] size proper free) consume=
      if size=0 ∧ proper=0 then consume (markedTowerRefinedChildrenZero depth) else 0 := by
  rw [marked_tower_refined_children_ENTIRE_ordered_derivations]
  simp only [markedTowerRefinedChildrenDerivations,weightedTableObservation,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,Int.one_mul,Int.add_zero]

section RefinedChildrenPhysicalLabels
variable {F : Type u} {M : Type w}

abbrev MarkedTowerRefinedChildrenEntryChoice (em : Bool) (selected : M → Prop) : Type w :=
  match em with | false => PUnit | true => {m : M // selected m}

noncomputable def markedTowerRefinedChildrenEntryChoiceListing
    (marked : FiniteListing M) (em : Bool) (selected : M → Prop) :
    FiniteListing (MarkedTowerRefinedChildrenEntryChoice em selected) :=
  match em with
  | false => ⟨[PUnit.unit],by simp,by intro a; cases a; simp⟩
  | true => subtypeListing marked selected

/-- Actual independent subsets of the remaining free and marked labels,
and, for a marked entry, an actual selected marked label. -/
abbrev MarkedTowerRefinedChildrenLabelChoices
    (free : FiniteListing F) (marked : FiniteListing M) (row : MarkedTowerNumericChildRow) :=
  {chosen : F → Prop // selectionSize free.elements chosen=row.1-row.2.1} ×
    (Σ chosen : {chosen : M → Prop // selectionSize marked.elements chosen=row.2.1},
      MarkedTowerRefinedChildrenEntryChoice row.2.2 chosen.val)

noncomputable def markedTowerRefinedChildrenLabelChoicesListing
    (free : FiniteListing F) (marked : FiniteListing M) (row : MarkedTowerNumericChildRow) :
    FiniteListing (MarkedTowerRefinedChildrenLabelChoices free marked row) :=
  productListing (subsetSizeListing free (row.1-row.2.1))
    (sigmaListing (subsetSizeListing marked row.2.1)
      (fun chosen => markedTowerRefinedChildrenEntryChoiceListing marked row.2.2 chosen.val))

theorem marked_tower_refined_children_ENTIRE_label_choices_count
    (free : FiniteListing F) (marked : FiniteListing M) (row : MarkedTowerNumericChildRow) :
    finiteCardinality ⟨markedTowerRefinedChildrenLabelChoicesListing free marked row⟩=
      markedTowerRefinedChildrenLabelFactor free.elements.length marked.elements.length row := by
  let selected := subsetSizeListing marked row.2.1
  have entries : ∀ chosen : {chosen : M → Prop // selectionSize marked.elements chosen=row.2.1},
      finiteCardinality ⟨markedTowerRefinedChildrenEntryChoiceListing marked row.2.2 chosen.val⟩=
        (if row.2.2 then row.2.1 else 1) := by
    intro chosen
    cases em : row.2.2 with
    | false =>
      rw [cardinality_from_listing _ (markedTowerRefinedChildrenEntryChoiceListing marked false chosen.val)]
      rfl
    | true =>
      change finiteCardinality ⟨subtypeListing marked chosen.val⟩=row.2.1
      rw [cardinality_from_listing _ (subtypeListing marked chosen.val),selection_size_listing]
      exact chosen.property
  have inner := cardinality_sigma selected
    (fun chosen => ⟨markedTowerRefinedChildrenEntryChoiceListing marked row.2.2 chosen.val⟩)
    ⟨sigmaListing selected (fun chosen => markedTowerRefinedChildrenEntryChoiceListing marked row.2.2 chosen.val)⟩
  rw [congrArg List.sum (List.map_congr_left (fun chosen _ => entries chosen)),sum_map_constant,
    ←cardinality_from_listing ⟨selected⟩ selected,finite_subset_size_count] at inner
  rw [markedTowerRefinedChildrenLabelChoicesListing,
    cardinality_product ⟨subsetSizeListing free (row.1-row.2.1)⟩
      ⟨sigmaListing selected (fun chosen => markedTowerRefinedChildrenEntryChoiceListing marked row.2.2 chosen.val)⟩,
    finite_subset_size_count,inner]
  exact (Nat.mul_assoc _ _ _).symm

/-- A row's binomial/entry coefficient is the exact count of genuine
independent label subsets and selected marked entries, not a formal weight. -/
theorem marked_tower_refined_children_ENTIRE_label_source_product
    {S : Type z} (free : FiniteListing F) (marked : FiniteListing M)
    (row : MarkedTowerNumericChildRow) (sources : FiniteListing S) (weight : S → Int) :
    ((markedTowerRefinedChildrenLabelFactor free.elements.length marked.elements.length row : Nat) : Int)*
      (sources.elements.map weight).sum=
      ((productListing (markedTowerRefinedChildrenLabelChoicesListing free marked row) sources).elements.map
        (fun choice => weight choice.2)).sum := by
  rw [weighted_product_sum_integer]
  change _=((markedTowerRefinedChildrenLabelChoicesListing free marked row).elements.map
    (fun _ => (sources.elements.map weight).sum)).sum
  rw [finite_listing_constant_integer,
    marked_tower_refined_children_ENTIRE_label_choices_count,Int.mul_comm]

end RefinedChildrenPhysicalLabels

/-- The row retains all source option collisions and the literal skip
guards, even with signed coefficients. -/
theorem marked_tower_refined_children_row_ENTIRE_consumer
    (childW : MarkedTowerRefinedWDictionaryTable) (depth : Nat) (input : Nat × Bool)
    (state : MarkedTowerRefinedChildrenState) (row : MarkedTowerNumericChildRow)
    (consume : MarkedTowerRefinedChildrenState → Int) :
    weightedTableObservation (markedTowerRefinedChildrenRowTransition childW depth input state row) consume=
      if state.2.2.1<row.1-row.2.1 then 0 else
        (markedTowerRefinedChildrenLabelFactor state.2.2.1 state.2.1 row : Int)*
          weightedTableObservation (markedTowerRefinedChildrenRowOptions childW depth row input)
            (fun added => consume (markedTowerRefinedChildrenAdvance depth row state added)) := by
  unfold markedTowerRefinedChildrenRowTransition
  split
  · rfl
  · dsimp only
    split
    · rename_i zero
      rw [zero,Int.natCast_zero,Int.zero_mul]; rfl
    · rw [weighted_table_scale_observation,weighted_table_pushforward_observation]

theorem marked_tower_refined_children_DP_ENTIRE_branch_replacement
    (first second : MarkedTowerRefinedWDictionaryTable) (depth : Nat)
    (same : ∀ row input consume,
      weightedTableObservation (markedTowerRefinedChildrenRowOptions first depth row input) consume=
      weightedTableObservation (markedTowerRefinedChildrenRowOptions second depth row input) consume)
    (inputs : List (Nat × Bool)) (states : FiniteWeightedTable MarkedTowerRefinedChildrenState)
    (consume : MarkedTowerRefinedChildrenState → Int) :
    weightedTableObservation (markedTowerRefinedChildrenDP first depth inputs states) consume=
      weightedTableObservation (markedTowerRefinedChildrenDP second depth inputs states) consume := by
  have transition : ∀ input state consume,
      weightedTableObservation (markedTowerRefinedChildrenTransition first depth input state) consume=
      weightedTableObservation (markedTowerRefinedChildrenTransition second depth input state) consume := by
    intro input state consume
    unfold markedTowerRefinedChildrenTransition
    simp only [weightedTableObservation,flat_map_weight_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro size _
    apply congrArg List.sum
    apply List.map_congr_left
    intro marks _
    apply congrArg List.sum
    apply List.map_congr_left
    intro em _
    change weightedTableObservation (markedTowerRefinedChildrenRowTransition first depth input state (size,marks,em)) consume=
      weightedTableObservation (markedTowerRefinedChildrenRowTransition second depth input state (size,marks,em)) consume
    rw [marked_tower_refined_children_row_ENTIRE_consumer,marked_tower_refined_children_row_ENTIRE_consumer,
      same]
  induction inputs generalizing states consume with
  | nil => rfl
  | cons input inputs ih =>
    rw [markedTowerRefinedChildrenDP,markedTowerRefinedChildrenDP,ih,
      marked_tower_refined_children_DP_ENTIRE_derivation_quotient,
      marked_tower_refined_children_DP_ENTIRE_derivation_quotient,
      weighted_table_coalesce_observation,weighted_table_coalesce_observation,
      weighted_table_bind_observation,weighted_table_bind_observation]
    apply weighted_table_observation_congr
    intro state
    exact transition input state _

/-- Contract a prescribed ordered sibling schedule. This is the same merge
used in the dynamic state transition, with every slot table independent. -/
noncomputable def markedTowerRefinedChildrenSiblingFold (depth : Nat) :
    (n : Nat) → (Fin n → FiniteWeightedTable MarkedTowerRefinedSourceSignature) →
      MarkedTowerRefinedSourceSignature → FiniteWeightedTable MarkedTowerRefinedSourceSignature
  | 0,_,acc => [(acc,1)]
  | n+1,options,acc => weightedTableCoalesce (weightedTableBind (options 0) (fun added =>
      markedTowerRefinedChildrenSiblingFold depth n (fun i => options i.succ)
        (markedTowerRefinedChildrenMerge depth acc added)))

def markedTowerRefinedChildrenSiblingSignature (depth : Nat) :
    (n : Nat) → (Fin n → MarkedTowerRefinedSourceSignature) →
      MarkedTowerRefinedSourceSignature → MarkedTowerRefinedSourceSignature
  | 0,_,acc => acc
  | n+1,keys,acc => markedTowerRefinedChildrenSiblingSignature depth n (fun i => keys i.succ)
      (markedTowerRefinedChildrenMerge depth acc (keys 0))

/-- Simultaneous contraction equals the ENTIRE independent dependent
product of slot populations, under every signed output consumer. -/
theorem marked_tower_refined_children_siblings_ENTIRE_independent_product
    (depth n : Nat) (S : Fin n → Type u) (stocks : ∀ i,FiniteListing (S i))
    (key : ∀ i,S i → MarkedTowerRefinedSourceSignature)
    (options : Fin n → FiniteWeightedTable MarkedTowerRefinedSourceSignature)
    (exactSlot : ∀ i consume,weightedTableObservation (options i) consume=
      ((stocks i).elements.map (fun source => consume (key i source))).sum)
    (acc : MarkedTowerRefinedSourceSignature) (consume : MarkedTowerRefinedSourceSignature → Int) :
    weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth n options acc) consume=
      ((generalPiListing (finListing n) stocks).elements.map (fun sources =>
        consume (markedTowerRefinedChildrenSiblingSignature depth n (fun i => key i (sources i)) acc))).sum := by
  induction n generalizing acc with
  | zero =>
    have one : finiteCardinality ⟨generalPiListing (finListing 0) stocks⟩=1 := by
      rw [cardinality_pi_general (finListing 0) (fun i => ⟨stocks i⟩)]
      rfl
    simp only [markedTowerRefinedChildrenSiblingFold,markedTowerRefinedChildrenSiblingSignature,
      weightedTableObservation,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.one_mul,Int.add_zero]
    rw [finite_listing_constant_integer,one,Int.natCast_one,Int.mul_one]
  | succ n ih =>
    rw [markedTowerRefinedChildrenSiblingFold,weighted_table_coalesce_observation,
      weighted_table_bind_observation,exactSlot]
    have tail : ∀ first : S 0,
        weightedTableObservation (markedTowerRefinedChildrenSiblingFold depth n (fun i => options i.succ)
          (markedTowerRefinedChildrenMerge depth acc (key 0 first))) consume=
        ((generalPiListing (finListing n) (fun i => stocks i.succ)).elements.map (fun rest =>
          consume (markedTowerRefinedChildrenSiblingSignature depth n
            (fun i => key i.succ (rest i)) (markedTowerRefinedChildrenMerge depth acc (key 0 first))))).sum := by
      intro first
      exact ih (fun i => S i.succ) (fun i => stocks i.succ) (fun i => key i.succ)
        (fun i => options i.succ) (fun i => exactSlot i.succ) _
    rw [congrArg List.sum (List.map_congr_left (fun first _ => tail first))]
    let labels : LabelIso (S 0 × (∀ i : Fin n,S i.succ)) (∀ i : Fin (n+1),S i) := {
      forward := fun pair => Fin.cases pair.1 pair.2
      backward := fun f => (f 0,fun i => f i.succ)
      left_inverse := by intro pair; rfl
      right_inverse := by
        intro f
        funext i
        refine Fin.cases rfl (fun _ => rfl) i }
    have reindex := weighted_sum_relabel_integer
      (productListing (stocks 0) (generalPiListing (finListing n) (fun i => stocks i.succ)))
      (generalPiListing (finListing (n+1)) stocks) labels
      (fun pair => consume (markedTowerRefinedChildrenSiblingSignature depth n
        (fun i => key i.succ (pair.2 i)) (markedTowerRefinedChildrenMerge depth acc (key 0 pair.1))))
      (fun sources => consume (markedTowerRefinedChildrenSiblingSignature depth (n+1) (fun i => key i (sources i)) acc))
      (fun _ => rfl)
    exact (weighted_product_sum_integer _ _ _).symm.trans reindex

section RefinedCompletePhysicalSiblings
variable {C : Type u} (fuel : Nat) (vertices : FiniteListing C)
variable (frame : MarkedTowerPhysicalLevelFrame C) (marks : C → Prop) (ret : Option C)
variable (outer : MarkedTowerPhysicalNativeOuter frame marks (ret.map frame.owner))
variable (children : MarkedTowerFiniteNativeRecursiveChildren fuel vertices frame marks) (depth : Nat)
variable (tag : ∀ q (fat : MarkedTowerPhysicalCellFat frame q),
  MarkedTowerFiniteReturnedShooters fuel vertices frame marks children q fat → Fin (depth+1))

/-- All actual fat child slots occur once, in the existing quotient roster.
Each slot reads its complete recovered-child graph signature. -/
noncomputable def markedTowerFiniteRefinedALLChildSourceDictionary :
    FiniteWeightedTable MarkedTowerRefinedSourceSignature :=
  let roster := subtypeListing frame.vertices (MarkedTowerPhysicalCellFat frame)
  let slots := listingLabelIso roster
  markedTowerRefinedChildrenSiblingFold depth roster.elements.length (fun i =>
    let q := slots.backward i
    markedTowerRefinedChildOptionAt
      (markedTowerFiniteReturnedNonReturnTargetsListing frame marks ret outer q.val).elements.length depth
      (levelActualReturnShot outer.val (ret.map frame.owner) q.val)
      (markedTowerFiniteRefinedChildInputSignature fuel vertices frame marks children q.val q.property
        depth (tag q.val q.property))) (markedTowerRefinedChildrenZero depth)

end RefinedCompletePhysicalSiblings
end ReducibleFlow.Formal
