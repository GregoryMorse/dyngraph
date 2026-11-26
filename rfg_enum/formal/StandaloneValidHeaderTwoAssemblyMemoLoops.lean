module
public import StandaloneValidHeaderTwoAssemblyMemoState

@[expose] public section

/-! Actual nested helper-call frequencies of the nonrecursive two-root
assembler. Root-a query per right choice, root-b query per root-a row,
ordinary cached assembly query per root-row pair, BEFORE suffix writes. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderTwoAssemblyMemoRightBlocks (first : Nat × Int) (multiplicity : Int) (rest : List Nat) :
    FiniteWeightedTable Nat → FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey → StandaloneValidHeaderTwoAssemblyHelpers →
    FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey × StandaloneValidHeaderTwoAssemblyHelpers
  | [], entries, helpers => (entries, helpers)
  | second :: blocks, entries, helpers =>
    let child := standaloneValidHeaderAssemblySourceQuery rest helpers.snd
    let writes := child.fst.map (fun suffix =>
      ((min first.fst second.fst, max first.fst second.fst, suffix.fst), multiplicity * first.snd * second.snd * suffix.snd))
    standaloneValidHeaderTwoAssemblyMemoRightBlocks first multiplicity rest blocks (entries ++ writes) (helpers.fst, child.snd)

theorem standalone_valid_header_two_assembly_memo_right_blocks_models (first : Nat × Int) (multiplicity : Int) (rest : List Nat)
    (blocks : FiniteWeightedTable Nat) (entries : FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey)
    (helpers : StandaloneValidHeaderTwoAssemblyHelpers) (models : StandaloneValidHeaderTwoAssemblyHelpersModels helpers) :
    (standaloneValidHeaderTwoAssemblyMemoRightBlocks first multiplicity rest blocks entries helpers).fst =
      entries ++ blocks.flatMap (fun second => (standaloneValidHeaderAssemblies rest).map (fun suffix =>
        ((min first.fst second.fst, max first.fst second.fst, suffix.fst), multiplicity * first.snd * second.snd * suffix.snd))) ∧
    StandaloneValidHeaderTwoAssemblyHelpersModels
      (standaloneValidHeaderTwoAssemblyMemoRightBlocks first multiplicity rest blocks entries helpers).snd := by
  induction blocks generalizing entries helpers with
  | nil => exact ⟨(List.append_nil entries).symm, models⟩
  | cons second blocks ih =>
    have child := standalone_valid_header_assembly_source_query_models rest helpers.snd models.2
    have later := ih (entries ++ (standaloneValidHeaderAssemblySourceQuery rest helpers.snd).fst.map (fun suffix =>
      ((min first.fst second.fst, max first.fst second.fst, suffix.fst), multiplicity * first.snd * second.snd * suffix.snd)))
      (helpers.fst, (standaloneValidHeaderAssemblySourceQuery rest helpers.snd).snd) ⟨models.1, child.2⟩
    constructor
    · change (standaloneValidHeaderTwoAssemblyMemoRightBlocks first multiplicity rest blocks _ _).fst = _
      rw [later.1, child.1, List.flatMap_cons, List.append_assoc]
    · exact later.2

def standaloneValidHeaderTwoAssemblyMemoLeftBlocks (b : Nat) (right rest : List Nat) (multiplicity : Int) :
    FiniteWeightedTable Nat → FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey → StandaloneValidHeaderTwoAssemblyHelpers →
    FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey × StandaloneValidHeaderTwoAssemblyHelpers
  | [], entries, helpers => (entries, helpers)
  | first :: blocks, entries, helpers =>
    let second := standaloneValidHeaderRootBlockSourceQuery b right helpers.fst
    let inner := standaloneValidHeaderTwoAssemblyMemoRightBlocks first multiplicity rest second.fst entries (second.snd, helpers.snd)
    standaloneValidHeaderTwoAssemblyMemoLeftBlocks b right rest multiplicity blocks inner.fst inner.snd

theorem standalone_valid_header_two_assembly_memo_left_blocks_models (b : Nat) (right rest : List Nat) (multiplicity : Int)
    (blocks : FiniteWeightedTable Nat) (entries : FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey)
    (helpers : StandaloneValidHeaderTwoAssemblyHelpers) (models : StandaloneValidHeaderTwoAssemblyHelpersModels helpers) :
    (standaloneValidHeaderTwoAssemblyMemoLeftBlocks b right rest multiplicity blocks entries helpers).fst =
      entries ++ blocks.flatMap (fun first => (standaloneValidHeaderRootBlockRow b right).flatMap (fun second =>
        (standaloneValidHeaderAssemblies rest).map (fun suffix =>
          ((min first.fst second.fst, max first.fst second.fst, suffix.fst), multiplicity * first.snd * second.snd * suffix.snd)))) ∧
    StandaloneValidHeaderTwoAssemblyHelpersModels
      (standaloneValidHeaderTwoAssemblyMemoLeftBlocks b right rest multiplicity blocks entries helpers).snd := by
  induction blocks generalizing entries helpers with
  | nil => exact ⟨(List.append_nil entries).symm, models⟩
  | cons first blocks ih =>
    have second := standalone_valid_header_root_block_source_query_models b right helpers.fst models.1
    have inner := standalone_valid_header_two_assembly_memo_right_blocks_models first multiplicity rest
      (standaloneValidHeaderRootBlockSourceQuery b right helpers.fst).fst entries
      ((standaloneValidHeaderRootBlockSourceQuery b right helpers.fst).snd, helpers.snd) ⟨second.2, models.2⟩
    have later := ih (standaloneValidHeaderTwoAssemblyMemoRightBlocks first multiplicity rest
      (standaloneValidHeaderRootBlockSourceQuery b right helpers.fst).fst entries
      ((standaloneValidHeaderRootBlockSourceQuery b right helpers.fst).snd, helpers.snd)).fst _ inner.2
    constructor
    · change (standaloneValidHeaderTwoAssemblyMemoLeftBlocks b right rest multiplicity blocks _ _).fst = _
      rw [later.1, inner.1, second.1, List.flatMap_cons, List.append_assoc]
    · exact later.2

def standaloneValidHeaderTwoAssemblyMemoRightChoices (a b : Nat) (left : List Nat × List Nat × Nat) :
    List (List Nat × List Nat × Nat) → FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey → StandaloneValidHeaderTwoAssemblyHelpers →
    FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey × StandaloneValidHeaderTwoAssemblyHelpers
  | [], entries, helpers => (entries, helpers)
  | right :: choices, entries, helpers =>
    let first := standaloneValidHeaderRootBlockSourceQuery a left.fst helpers.fst
    let inner := standaloneValidHeaderTwoAssemblyMemoLeftBlocks b right.fst right.snd.fst
      ((left.snd.snd : Int) * (right.snd.snd : Int)) first.fst entries (first.snd, helpers.snd)
    standaloneValidHeaderTwoAssemblyMemoRightChoices a b left choices inner.fst inner.snd

theorem standalone_valid_header_two_assembly_memo_right_choices_models (a b : Nat) (left : List Nat × List Nat × Nat)
    (choices : List (List Nat × List Nat × Nat)) (entries : FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey)
    (helpers : StandaloneValidHeaderTwoAssemblyHelpers) (models : StandaloneValidHeaderTwoAssemblyHelpersModels helpers) :
    (standaloneValidHeaderTwoAssemblyMemoRightChoices a b left choices entries helpers).fst =
      entries ++ choices.flatMap (fun right => (standaloneValidHeaderRootBlockRow a left.fst).flatMap (fun first =>
        (standaloneValidHeaderRootBlockRow b right.fst).flatMap (fun second =>
          (standaloneValidHeaderAssemblies right.snd.fst).map (fun suffix =>
            ((min first.fst second.fst, max first.fst second.fst, suffix.fst),
              (left.snd.snd : Int) * (right.snd.snd : Int) * first.snd * second.snd * suffix.snd))))) ∧
    StandaloneValidHeaderTwoAssemblyHelpersModels
      (standaloneValidHeaderTwoAssemblyMemoRightChoices a b left choices entries helpers).snd := by
  induction choices generalizing entries helpers with
  | nil => exact ⟨(List.append_nil entries).symm, models⟩
  | cons right choices ih =>
    have first := standalone_valid_header_root_block_source_query_models a left.fst helpers.fst models.1
    have inner := standalone_valid_header_two_assembly_memo_left_blocks_models b right.fst right.snd.fst
      ((left.snd.snd : Int) * (right.snd.snd : Int)) (standaloneValidHeaderRootBlockSourceQuery a left.fst helpers.fst).fst entries
      ((standaloneValidHeaderRootBlockSourceQuery a left.fst helpers.fst).snd, helpers.snd) ⟨first.2, models.2⟩
    have later := ih (standaloneValidHeaderTwoAssemblyMemoLeftBlocks b right.fst right.snd.fst
      ((left.snd.snd : Int) * (right.snd.snd : Int)) (standaloneValidHeaderRootBlockSourceQuery a left.fst helpers.fst).fst entries
      ((standaloneValidHeaderRootBlockSourceQuery a left.fst helpers.fst).snd, helpers.snd)).fst _ inner.2
    constructor
    · change (standaloneValidHeaderTwoAssemblyMemoRightChoices a b left choices _ _).fst = _
      rw [later.1, inner.1, first.1, List.flatMap_cons, List.append_assoc]
    · exact later.2

def standaloneValidHeaderTwoAssemblyMemoLeftChoices (a b : Nat) : List (List Nat × List Nat × Nat) →
    FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey → StandaloneValidHeaderTwoAssemblyHelpers →
    FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey × StandaloneValidHeaderTwoAssemblyHelpers
  | [], entries, helpers => (entries, helpers)
  | left :: choices, entries, helpers =>
    let inner := standaloneValidHeaderTwoAssemblyMemoRightChoices a b left (standaloneValidHeaderSubsetPairs left.snd.fst) entries helpers
    standaloneValidHeaderTwoAssemblyMemoLeftChoices a b choices inner.fst inner.snd

theorem standalone_valid_header_two_assembly_memo_left_choices_models (a b : Nat)
    (choices : List (List Nat × List Nat × Nat)) (entries : FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey)
    (helpers : StandaloneValidHeaderTwoAssemblyHelpers) (models : StandaloneValidHeaderTwoAssemblyHelpersModels helpers) :
    (standaloneValidHeaderTwoAssemblyMemoLeftChoices a b choices entries helpers).fst = entries ++ choices.flatMap (fun left =>
      (standaloneValidHeaderSubsetPairs left.snd.fst).flatMap (fun right =>
        (standaloneValidHeaderRootBlockRow a left.fst).flatMap (fun first =>
          (standaloneValidHeaderRootBlockRow b right.fst).flatMap (fun second =>
            (standaloneValidHeaderAssemblies right.snd.fst).map (fun suffix =>
              ((min first.fst second.fst, max first.fst second.fst, suffix.fst),
                (left.snd.snd : Int) * (right.snd.snd : Int) * first.snd * second.snd * suffix.snd)))))) ∧
    StandaloneValidHeaderTwoAssemblyHelpersModels (standaloneValidHeaderTwoAssemblyMemoLeftChoices a b choices entries helpers).snd := by
  induction choices generalizing entries helpers with
  | nil => exact ⟨(List.append_nil entries).symm, models⟩
  | cons left choices ih =>
    have inner := standalone_valid_header_two_assembly_memo_right_choices_models a b left
      (standaloneValidHeaderSubsetPairs left.snd.fst) entries helpers models
    have later := ih (standaloneValidHeaderTwoAssemblyMemoRightChoices a b left
      (standaloneValidHeaderSubsetPairs left.snd.fst) entries helpers).fst _ inner.2
    constructor
    · change (standaloneValidHeaderTwoAssemblyMemoLeftChoices a b choices _ _).fst = _
      rw [later.1, inner.1, List.flatMap_cons, List.append_assoc]
    · exact later.2

def standaloneValidHeaderTwoAssemblyMemoFresh (key : StandaloneValidHeaderTwoAssemblyKey)
    (helpers : StandaloneValidHeaderTwoAssemblyHelpers) :
    FiniteWeightedTable StandaloneValidHeaderTwoAssemblyKey × StandaloneValidHeaderTwoAssemblyHelpers :=
  let result := standaloneValidHeaderTwoAssemblyMemoLeftChoices key.fst key.snd.fst
    (standaloneValidHeaderSubsetPairs key.snd.snd) [] helpers
  (standaloneValidHeaderCounterFinish (fun x y => if x.fst = y.fst then
    if x.snd.fst = y.snd.fst then compare x.snd.snd y.snd.snd != .gt
    else decide (x.snd.fst ≤ y.snd.fst) else decide (x.fst ≤ y.fst)) result.fst, result.snd)

theorem standalone_valid_header_two_assembly_memo_fresh_models (key : StandaloneValidHeaderTwoAssemblyKey)
    (helpers : StandaloneValidHeaderTwoAssemblyHelpers) (models : StandaloneValidHeaderTwoAssemblyHelpersModels helpers) :
    (standaloneValidHeaderTwoAssemblyMemoFresh key helpers).fst = standaloneValidHeaderTwoAssemblyTable key ∧
      StandaloneValidHeaderTwoAssemblyHelpersModels (standaloneValidHeaderTwoAssemblyMemoFresh key helpers).snd := by
  have result := standalone_valid_header_two_assembly_memo_left_choices_models key.fst key.snd.fst
    (standaloneValidHeaderSubsetPairs key.snd.snd) [] helpers models
  constructor
  · unfold standaloneValidHeaderTwoAssemblyMemoFresh
    dsimp only
    rw [result.1, List.nil_append]
    rfl
  · exact result.2

end ReducibleFlow.Formal

