module

public import LNF.Reducible.SourceRebuildVisitedEvolution
public import LNF.Reducible.SourceCallerSeedEdges
import LNF.Reducible.SourceCallerSeedKeyOrder

public section

/-! The root singleton argument is allocated, then actual registration/seed
    dictionary keys and actual setup determine allsources. No semantic-only
    AFTER row is assumed. This binds argument preparation, not a whole caller. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRedSeqRegistration_seedRealKeys {V : Type u}
    {origin initialized registered after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {nodes : List V} {edges : List (V × V)} {label : Option V → Int} {root : V}
    (live : StorageLive origin) (rootLabel : label (some root) = 1)
    (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout (nodes.map (fun node => label (some node))) initialized registered)
    (seed : SourceCallerSeedEdges label layout edges registered after) :
    ∃ entries keys, after.heap layout.successors = some (.dictionary entries keys) ∧
      (∀ key, key ∈ keys ↔ entries key ≠ none) ∧
      ∀ key, key ∈ keys ↔ ∃ node : V, (node ∈ nodes ∨ node = root) ∧ label (some node) = key := by
  obtain ⟨entries,keys,typed,order,coverage⟩ := sourceRedSeqStateRegistration_seedKeyOrder live init registration seed
  refine ⟨entries,keys,typed,order,?_⟩
  intro key
  rw [coverage]
  constructor
  · rintro (member | same)
    · obtain ⟨node,member,equal⟩ := List.mem_map.mp member
      exact ⟨node,Or.inl member,equal⟩
    · exact ⟨root,Or.inr rfl,rootLabel.trans same.symm⟩
  · rintro ⟨node,member,equal⟩
    rcases member with member | rfl
    · exact Or.inl (List.mem_map.mpr ⟨node,member,equal⟩)
    · exact Or.inr (equal.symm.trans rootLabel)

theorem sourceRebuildSetup_rootListContents {before after : OwnedHeap}
    {sources graph allsources stack visited : Nat} {sourceValues : List Value}
    {entries : Int → Option Value} {keys : List Int}
    (sourceTyped : before.heap sources = some (.array sourceValues))
    (dictionaryTyped : before.heap graph = some (.dictionary entries keys))
    (run : SourceRebuildSetupRun sources graph allsources stack visited before after) :
    after.heap allsources = some (.array
      (sourceValues ++ (keys.filter (fun key => !decide (.integer key ∈ sourceValues))).map Value.integer)) := by
  cases run with
  | setup sourceRead graphRead filterList concatenate initialTuple initialStack initialVisited =>
    have sourceSame := Object.array.inj (Option.some.inj (sourceRead.symm.trans sourceTyped))
    obtain ⟨entrySame,keySame⟩ := Object.dictionary.inj (Option.some.inj (graphRead.symm.trans dictionaryTyped))
    have typed := (allocateOwned_new_role concatenate).2
    have first := allocateOwned_existingObjects initialTuple _ _ typed
    have second := allocateOwned_existingObjects initialStack _ _ (first.trans typed)
    have third := allocateOwned_existingObjects initialVisited _ _ (second.trans (first.trans typed))
    simpa only [sourceSame,keySame] using third.trans (second.trans (first.trans typed))

theorem sourceRedSeqRegistration_rootEnumerationLabels {V : Type u}
    {origin initialized registered seeded sourced after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {nodes : List V} {edges : List (V × V)} {label : Option V → Int} {root : V}
    {sources allsources stack visited : Nat}
    (live : StorageLive origin) (rootLabel : label (some root) = 1)
    (virtualLabel : label none = 0) (injective : Function.Injective label)
    (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout (nodes.map (fun node => label (some node))) initialized registered)
    (seed : SourceCallerSeedEdges label layout edges registered seeded)
    (sourceArgument : allocateOwned seeded sources (.privateStorage 7) (.array [.integer (label (some root))]) = some sourced)
    (setup : SourceRebuildSetupRun sources layout.successors allsources stack visited sourced after) :
    ∃ values : List Value, after.heap allsources = some (.array values) ∧
      (∀ value ∈ values, ∃ node : V, value = .integer (label (some node))) ∧
      (∀ key, .integer key ∈ values ↔ ∃ node : V, (node ∈ nodes ∨ node = root) ∧ label (some node) = key) ∧
      .integer 0 ∉ values := by
  obtain ⟨entries,keys,typed,order,coverage⟩ := sourceRedSeqRegistration_seedRealKeys live rootLabel init registration seed
  have sourceTyped := (allocateOwned_new_role sourceArgument).2
  have graphTyped := (allocateOwned_existingObjects sourceArgument _ _ typed).trans typed
  have combined := sourceRebuildSetup_rootListContents sourceTyped graphTyped setup
  refine ⟨_,combined,?_,?_,?_⟩
  · intro value member
    rcases List.mem_append.mp member with original | filtered
    · have same : value = .integer (label (some root)) := by simpa using original
      exact ⟨root,same⟩
    · obtain ⟨key,member,equal⟩ := List.mem_map.mp filtered
      obtain ⟨node,scope,labelSame⟩ := (coverage key).mp (List.mem_filter.mp member).1
      exact ⟨node,equal.symm.trans (congrArg Value.integer labelSame.symm)⟩
  · intro key
    by_cases rootKey : key = label (some root)
    · constructor
      · intro member
        exact ⟨root,Or.inr rfl,rootKey.symm⟩
      · intro member
        simp [rootKey]
    · have memberIff : .integer key ∈
          ([Value.integer (label (some root))] ++
            (keys.filter (fun key => !decide (Value.integer key ∈ [Value.integer (label (some root))]))).map Value.integer) ↔ key ∈ keys := by
        simp [List.mem_append,List.mem_map,List.mem_filter,rootKey]
      exact memberIff.trans (coverage key)
  · intro zeroMember
    have rootNonzero : (0 : Int) ≠ label (some root) := by simp [rootLabel]
    have keyMember : 0 ∈ keys := by
      simpa [List.mem_append,List.mem_map,List.mem_filter,rootNonzero] using zeroMember
    obtain ⟨node,scope,same⟩ := (coverage 0).mp keyMember
    have impossible := injective (same.trans virtualLabel.symm)
    cases impossible

private theorem realEncoding {V : Type u} {label : Option V → Int} (values : List Value)
    (real : ∀ value ∈ values, ∃ node : V, value = .integer (label (some node))) :
    ∃ nodes : List V, encodeNodes (fun node => label (some node)) nodes = values := by
  induction values with
  | nil => exact ⟨[],rfl⟩
  | cons value rest ih =>
    obtain ⟨node,equal⟩ := real value (by simp)
    obtain ⟨nodes,encoded⟩ := ih (fun value member => real value (by simp [member]))
    exact ⟨node :: nodes,by simp [encodeNodes,← equal,← encoded]⟩

theorem sourceRebuildNativeRootNext_realLabel {V : Type u} {heap after : Heap}
    {label : Option V → Int} {allsources : Nat} {cursor : Value} {localIndex : Nat}
    {values : List Value} {nativeNode : Int}
    (typed : heap allsources = some (.array values))
    (real : ∀ value ∈ values, ∃ node : V, value = .integer (label (some node)))
    (source : readSubscript heap cursor (.integer 0) = some (.reference allsources))
    (run : SourceRebuildNextRun none cursor localIndex heap (some nativeNode) after) :
    ∃ node : V, label (some node) = nativeNode := by
  obtain ⟨nodes,encoded⟩ := realEncoding values real
  have zero : SourceRebuildNextRun none cursor 0 heap (some nativeNode) after := by
    cases run with
    | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
      exact .nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance
    | sortedYield mode => cases mode
  obtain ⟨node,member,same⟩ := sourceRebuildNativeNext_decoded
    (label := fun node => label (some node)) (nodes := nodes) source
    (by simp [sourceRebuildIterable,typed,encoded]) zero
  exact ⟨node,same⟩

end LNF.Reducible.DfsD3
