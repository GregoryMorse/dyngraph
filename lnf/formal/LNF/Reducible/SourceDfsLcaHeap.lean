module

public import LNF.Reducible.SourceDfsInitialAttachment

public section

/-! Literal LCA collection/seek parent reads, including None and short-circuit
    root guards. Private set membership is represented by its insertion trace;
    duplicates do not change membership, and no set order/cost is claimed.
    A returned node and abstract read walk are derived, never input certificates. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def encodeNodes (label : N → Int) (nodes : List N) : List Value :=
  nodes.map (fun node => .integer (label node))

theorem encodeNodes_member (label : N → Int) (injective : Function.Injective label)
    (node : N) (nodes : List N) : .integer (label node) ∈ encodeNodes label nodes ↔ node ∈ nodes := by
  constructor
  · intro member
    obtain ⟨other, before, same⟩ := List.mem_map.mp member
    have equal : other = node := injective (Value.integer.inj same)
    simpa [equal] using before
  · intro member
    exact List.mem_map.mpr ⟨node, member, rfl⟩

structure TreeRootMemory {parent : N → Option N} {heap : Heap}
    (memory : TreeParentMemory parent heap) (root : N) : Prop where
  rootRead : readAttribute heap memory.tree "virtual_root" = some (.integer (memory.label root))
  nilOnlyRoot : ∀ node, parent node = none → node = root

inductive HeapTreeLcaCollectRun (heap : Heap) (tree : Value) : Value → List Value → List Value → Prop where
  | nil (path : List Value) : HeapTreeLcaCollectRun heap tree .none path path
  | step {current dictionary next : Value} {path result : List Value}
      (nonnull : current ≠ .none)
      (field : readAttribute heap tree "pred" = some dictionary)
      (read : readSubscript heap dictionary current = some next)
      (rest : HeapTreeLcaCollectRun heap tree next (current :: path) result) :
      HeapTreeLcaCollectRun heap tree current path result

inductive HeapTreeLcaSeekRun (heap : Heap) (tree : Value) (path : List Value) : Value → Value → Prop where
  | member (current : Value) (inside : current ∈ path) : HeapTreeLcaSeekRun heap tree path current current
  | root (current : Value) (outside : current ∉ path)
      (field : readAttribute heap tree "virtual_root" = some current) :
      HeapTreeLcaSeekRun heap tree path current current
  | step {current virtualRoot dictionary next result : Value} (outside : current ∉ path)
      (rootRead : readAttribute heap tree "virtual_root" = some virtualRoot)
      (nonRoot : current ≠ virtualRoot)
      (field : readAttribute heap tree "pred" = some dictionary)
      (read : readSubscript heap dictionary current = some next)
      (rest : HeapTreeLcaSeekRun heap tree path next result) :
      HeapTreeLcaSeekRun heap tree path current result

inductive HeapTreeLcaRun (heap : Heap) (tree source target result : Value) : Prop where
  | execute {path : List Value} (collect : HeapTreeLcaCollectRun heap tree target [] path)
      (seek : HeapTreeLcaSeekRun heap tree path source result) : HeapTreeLcaRun heap tree source target result

theorem treeLcaCollectRun_heap {parent : N → Option N} {heap : Heap}
    (memory : TreeParentMemory parent heap) {node : Option N} {before after : List N}
    (run : TreeLcaCollectRun parent node before after) :
    HeapTreeLcaCollectRun heap memory.tree (sourceNodeValue memory.label node)
      (encodeNodes memory.label before) (encodeNodes memory.label after) := by
  induction run with
  | nil path => exact .nil _
  | @step node path result rest ih =>
    exact .step (by intro impossible; cases impossible) memory.attributeRead (memory.reads node)
      (by simpa [sourceNodeValue, encodeNodes] using ih)

theorem heapTreeLcaCollectRun_parent {parent : N → Option N} {heap : Heap}
    (memory : TreeParentMemory parent heap) {node : Option N} {before : List N} {after : List Value}
    (run : HeapTreeLcaCollectRun heap memory.tree (sourceNodeValue memory.label node)
      (encodeNodes memory.label before) after) :
    ∃ nodes, after = encodeNodes memory.label nodes ∧ TreeLcaCollectRun parent node before nodes := by
  have general : ∀ value path result, HeapTreeLcaCollectRun heap memory.tree value path result →
      ∀ node before, value = sourceNodeValue memory.label node → path = encodeNodes memory.label before →
        ∃ nodes, result = encodeNodes memory.label nodes ∧ TreeLcaCollectRun parent node before nodes := by
    intro value path result execution
    induction execution with
    | nil path =>
      intro node before same paths
      cases node with
      | none => exact ⟨before, paths, .nil _⟩
      | some node => cases same
    | @step value dictionary next path result nonnull field read rest ih =>
      intro node before same paths
      cases node with
      | none => exact False.elim (nonnull same)
      | some node =>
        have dictionaryEqual : dictionary = memory.dictionary :=
          Option.some.inj (field.symm.trans memory.attributeRead)
        subst dictionary
        have nextEqual : next = sourceNodeValue memory.label (parent node) := by
          rw [same] at read
          exact Option.some.inj (read.symm.trans (memory.reads node))
        obtain ⟨nodes, output, abstractRun⟩ := ih (parent node) (node :: before) nextEqual
          (by simp [same, paths, sourceNodeValue, encodeNodes])
        exact ⟨nodes, output, .step abstractRun⟩
  exact general _ _ _ run node before rfl rfl

theorem treeLcaSeekRun_heap {parent : N → Option N} {heap : Heap}
    (memory : TreeParentMemory parent heap) {root : N} (rootMemory : TreeRootMemory memory root)
    {path : List N} {node result : N} (run : TreeLcaSeekRun parent root path node result) :
    HeapTreeLcaSeekRun heap memory.tree (encodeNodes memory.label path)
      (.integer (memory.label node)) (.integer (memory.label result)) := by
  induction run with
  | stop node stopped =>
    by_cases inside : node ∈ path
    · exact .member _ ((encodeNodes_member _ memory.label_injective node path).mpr inside)
    · have same : node = root := stopped.resolve_left inside
      exact .root _
        (by intro member; exact inside ((encodeNodes_member _ memory.label_injective _ _).mp member))
        (by simpa [same] using rootMemory.rootRead)
  | @step node previous result outside nonRoot read rest ih =>
    apply HeapTreeLcaSeekRun.step (virtualRoot := .integer (memory.label root)) (dictionary := memory.dictionary)
    · intro member; exact outside ((encodeNodes_member _ memory.label_injective _ _).mp member)
    · exact rootMemory.rootRead
    · intro same; exact nonRoot (memory.label_injective (Value.integer.inj same))
    · exact memory.attributeRead
    · simpa [read, sourceNodeValue] using memory.reads node
    · exact ih

theorem heapTreeLcaSeekRun_parent {parent : N → Option N} {heap : Heap}
    (memory : TreeParentMemory parent heap) {root : N} (rootMemory : TreeRootMemory memory root)
    {path : List N} {node : N} {result : Value}
    (run : HeapTreeLcaSeekRun heap memory.tree (encodeNodes memory.label path)
      (.integer (memory.label node)) result) :
    ∃ finish, result = .integer (memory.label finish) ∧ TreeLcaSeekRun parent root path node finish := by
  have general : ∀ value result, HeapTreeLcaSeekRun heap memory.tree (encodeNodes memory.label path) value result →
      ∀ node, value = .integer (memory.label node) →
        ∃ finish, result = .integer (memory.label finish) ∧ TreeLcaSeekRun parent root path node finish := by
    intro value result execution
    induction execution with
    | member current inside =>
      intro node same
      refine ⟨node, same, .stop node (Or.inl ?_)⟩
      rw [same] at inside
      exact (encodeNodes_member _ memory.label_injective _ _).mp inside
    | root current outside field =>
      intro node same
      have equalValue : Value.integer (memory.label node) = Value.integer (memory.label root) := by
        rw [same] at field
        exact Option.some.inj (field.symm.trans rootMemory.rootRead)
      exact ⟨node, same, .stop node (Or.inr (memory.label_injective (Value.integer.inj equalValue)))⟩
    | @step current virtualRoot dictionary next result outside rootRead nonRoot field read rest ih =>
      intro node same
      have rootEqual : virtualRoot = .integer (memory.label root) :=
        Option.some.inj (rootRead.symm.trans rootMemory.rootRead)
      have nodeNotRoot : node ≠ root := by intro equal; exact nonRoot (by simp [same, rootEqual, equal])
      have dictionaryEqual : dictionary = memory.dictionary := Option.some.inj (field.symm.trans memory.attributeRead)
      subst dictionary
      have nextEqual : next = sourceNodeValue memory.label (parent node) := by
        rw [same] at read
        exact Option.some.inj (read.symm.trans (memory.reads node))
      cases parentRead : parent node with
      | none => exact False.elim (nodeNotRoot (rootMemory.nilOnlyRoot node parentRead))
      | some previous =>
        have encodedNext : next = .integer (memory.label previous) := by simpa [parentRead, sourceNodeValue] using nextEqual
        obtain ⟨finish, resultEqual, abstractRun⟩ := ih previous encodedNext
        refine ⟨finish, resultEqual, .step ?_ nodeNotRoot parentRead abstractRun⟩
        intro member
        exact outside (by rw [same]; exact (encodeNodes_member _ memory.label_injective _ _).mpr member)
  exact general _ _ run node rfl

theorem heapTreeLcaRun_parent {parent : N → Option N} {heap : Heap}
    (memory : TreeParentMemory parent heap) {root : N} (rootMemory : TreeRootMemory memory root)
    (source target : N) (result : Value)
    (run : HeapTreeLcaRun heap memory.tree (.integer (memory.label source)) (.integer (memory.label target)) result) :
    ∃ path finish, result = .integer (memory.label finish) ∧
      TreeLcaCollectRun parent (some target) [] path ∧ TreeLcaSeekRun parent root path source finish := by
  cases run with
  | execute collect seek =>
    obtain ⟨path, pathEqual, abstractCollect⟩ := heapTreeLcaCollectRun_parent memory (node := some target) (before := [])
      (by simpa [sourceNodeValue, encodeNodes] using collect)
    rw [pathEqual] at seek
    obtain ⟨finish, resultEqual, abstractSeek⟩ := heapTreeLcaSeekRun_parent memory rootMemory seek
    exact ⟨path, finish, resultEqual, abstractCollect, abstractSeek⟩

variable {V : Type u}

theorem jungleRootMemory {J : Jungle V} {heap : Heap} (memory : JungleMemory J heap)
    (rootNil : memory.parents (memory.label none) = some .none) :
    TreeRootMemory (jungleParentMemory memory rootNil) none where
  rootRead := by simp [jungleParentMemory, readAttribute, memory.tree_heap, memory.tree_root]
  nilOnlyRoot := by intro node nil; cases node <;> simp_all [jungleSourceParent]

theorem jungle_lcaCollect_exists (J : Jungle V) (current : Option V) (before : List (Option V)) :
    ∃ after, TreeLcaCollectRun (jungleSourceParent J) (some current) before after := by
  cases current with
  | none => exact ⟨none :: before, .step (.nil _)⟩
  | some node =>
    obtain ⟨after, run⟩ := jungle_lcaCollect_exists J (J.parent node) (some node :: before)
    exact ⟨after, .step run⟩
termination_by J.pre current
decreasing_by exact J.parent_strict node

theorem jungle_lcaSeek_exists [DecidableEq V] (J : Jungle V) (path : List (Option V)) (current : Option V) :
    ∃ result, TreeLcaSeekRun (jungleSourceParent J) none path current result := by
  by_cases inside : current ∈ path
  · exact ⟨current, .stop current (Or.inl inside)⟩
  · cases current with
    | none => exact ⟨none, .stop none (Or.inr rfl)⟩
    | some node =>
      obtain ⟨result, run⟩ := jungle_lcaSeek_exists J path (J.parent node)
      exact ⟨result, .step inside (by intro impossible; cases impossible) rfl run⟩
termination_by J.pre current
decreasing_by exact J.parent_strict node

theorem jungle_heapLcaRun_exists [DecidableEq V] {J : Jungle V} {heap : Heap}
    (memory : JungleMemory J heap) (rootNil : memory.parents (memory.label none) = some .none)
    (source target : Option V) :
    ∃ result, HeapTreeLcaRun heap (.reference memory.treeAddress) (.integer (memory.label source))
      (.integer (memory.label target)) (.integer (memory.label result)) := by
  obtain ⟨path, collect⟩ := jungle_lcaCollect_exists J target []
  obtain ⟨result, seek⟩ := jungle_lcaSeek_exists J path source
  exact ⟨result, .execute
    (treeLcaCollectRun_heap (jungleParentMemory memory rootNil) collect)
    (treeLcaSeekRun_heap (jungleParentMemory memory rootNil) (jungleRootMemory memory rootNil) seek)⟩

theorem initialAttached_actualLca_guard [DecidableEq V] {J : Jungle V} {heap detached after : Heap}
    (memory : JungleMemory J heap) (x y : V)
    (rootNil : memory.parents (memory.label none) = some .none)
    (typed : LevelDictionaryTyped heap (.reference memory.treeAddress))
    (forwardCross : J.post (some x) < J.pre (some y)) (result : Value)
    (lca : HeapTreeLcaRun heap (.reference memory.treeAddress) (.integer (memory.label (some x)))
      (.integer (memory.label (some y))) result)
    (remove : TreeRemoveWriteRun heap (.reference memory.treeAddress) (memory.label (J.parent y))
      (memory.label (some y)) (memory.label none) detached)
    (add : TreeAddWriteRun detached (.reference memory.treeAddress) (memory.label (some x))
      (memory.label (some y)) (memory.label none) after) :
    ∃ root, result = .integer (memory.label root) ∧
      HeapTreeAncestorRun after (.reference memory.treeAddress) (.integer (memory.label (some y))) result false := by
  obtain ⟨path, root, output, collect, seek⟩ := heapTreeLcaRun_parent
    (jungleParentMemory memory rootNil) (jungleRootMemory memory rootNil) (some x) (some y) result lca
  exact ⟨root, output, by rw [output]; exact initialAttached_graphGuard_false memory x y rootNil typed forwardCross remove add path root seek⟩

end LNF.Reducible.DfsD3
