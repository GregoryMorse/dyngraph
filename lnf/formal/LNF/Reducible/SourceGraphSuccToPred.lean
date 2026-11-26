module

public import LNF.Reducible.SourceGraphPredBirthProgram

public section

/-! Source succ_to_pred: fresh pred dictionary/set births, then the literal
outer dictionary order and each frozen successor table's memory-order yields.
Normal output adjacency and incoming histories are DERIVED; final tables or
completed per-node histories are not certificates. Set-call errors retain the
same executed prefix and outgoing receiver frames. Successful object/dictionary
allocation, stable keys and ordinary dictionary enumeration are API inputs;
native allocation failure, lazy error-prefix iterator charges, heap/refcounts,
hash/type/vendor and full machine/caller runtime remain separate obligations.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def sourceGraphOutgoingTables (state : SourceGraphSetState V) (node : V) : List (PythonSetSlot V) :=
  (sourceSetStoredReturned (sourceGraphSetObservedRecord state true node).outcome).array.entries.map sourceSetProbeSlot

omit [DecidableEq V] in
theorem sourceGraphOutgoingTables_keys (state : SourceGraphSetState V) (node : V) :
    pythonSetKeys (sourceGraphOutgoingTables state node) = sourceGraphSetKeys state true node :=
  sourceGraphSetObservedRecord_keys state true node

omit [DecidableEq V] in
theorem sourceGraphOutgoingTables_iterator (state : SourceGraphSetState V) (node : V) :
    (pythonSetFullScan (sourceGraphOutgoingTables state node)).keys = sourceGraphSetKeys state true node ∧
    (pythonSetFullScan (sourceGraphOutgoingTables state node)).inspected = (sourceGraphOutgoingTables state node).length ∧
    (pythonSetFullScan (sourceGraphOutgoingTables state node)).calls = (sourceGraphSetKeys state true node).length + 1 := by
  have scan := pythonSetFullScan_value (sourceGraphOutgoingTables state node)
  rw [sourceGraphOutgoingTables_keys] at scan
  exact ⟨scan.1, scan.2.1, scan.2.2.1⟩

omit [DecidableEq V] in
theorem sourceGraphSuccEdges_iterator_order (vertices : List V) (state : SourceGraphSetState V) :
    sourceGraphSuccEdges vertices state = vertices.flatMap fun node =>
      (pythonSetFullScan (sourceGraphOutgoingTables state node)).keys.map fun target => (node, target) := by
  apply congrArg (List.flatMap · vertices)
  funext node
  rw [(sourceGraphOutgoingTables_iterator state node).1]

@[expose] def SourceGraphSuccDictionaryKeys (state : SourceGraphSetState V) (vertices : List V) : Prop :=
  vertices.Nodup ∧ ∀ node, node ∈ vertices ↔ (state.refs true node).isSome = true

@[expose] def SourceGraphSuccToPredRun (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (vertices : List V) (receivers identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    (state result : SourceGraphSetState V) (failed : Bool) : Prop :=
  SourceGraphSuccDictionaryKeys state vertices ∧ ∃ born,
    SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphPredBirthEvents vertices receivers) (sourceGraphPredDictionaryInit state) born false ∧
    SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphPredAddEvents (sourceGraphSuccEdges vertices state) identity malloc) born result failed

theorem sourceGraphSuccToPredRun_exists (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (word : ∀ cached, hashWord cached < 2 ^ 64) (objectValue : Nat → V)
    (vertices : List V) (receivers identity : V → Nat) (objects : ∀ node, objectValue (identity node) = node)
    (malloc : V → V → Nat → Option Nat) (state : SourceGraphSetState V) (dictionary : SourceGraphSuccDictionaryKeys state vertices)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (ready : SourceGraphSetStateReady state)
    (distinct : ∀ a b, a ∈ vertices → b ∈ vertices → receivers a = receivers b → a = b)
    (fresh : ∀ node, node ∈ vertices → state.store (receivers node) = none)
    (closed : ∀ a b, a ∈ vertices → b ∈ sourceGraphSetKeys state true a → b ∈ vertices) :
    ∃ result failed, SourceGraphSuccToPredRun elementBytes hash hashWord objectValue vertices receivers identity malloc state result failed := by
  have initValid := sourceGraphPredDictionaryInit_valid elementBytes hash hashWord objectValue state valid
  have birth := sourceGraphPredBirthRun_exists elementBytes hash hashWord objectValue vertices receivers dictionary.1 distinct (sourceGraphPredDictionaryInit state) fresh
  have bornValid := sourceGraphSetRun_valid _ pointerBytes _ _ _ birth initValid
  have bornReady := sourceGraphSetRun_ready _ _ _ _ birth rfl (sourceGraphPredDictionaryInit_ready state ready)
  have registered : ∀ edge, edge ∈ sourceGraphSuccEdges vertices state → ∃ id,
      (sourceGraphPredBirthState receivers vertices (sourceGraphPredDictionaryInit state)).refs false edge.2 = some id := by
    intro edge included
    have components := (sourceGraphSuccEdges_membership vertices state edge.1 edge.2).mp included
    have targetIn := closed edge.1 edge.2 components.1 components.2
    exact ⟨receivers edge.2, by simp [sourceGraphPredBirthState_refs, targetIn]⟩
  obtain ⟨result, failed, calls⟩ := sourceGraphPredAddRun_exists elementBytes pointerBytes hash hashWord word objectValue (sourceGraphSuccEdges vertices state) identity objects malloc _ bornValid bornReady registered
  exact ⟨result, failed, dictionary, _, birth, calls⟩

theorem sourceGraphSuccToPredRun_valid (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (vertices : List V) (receivers identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {state result : SourceGraphSetState V} {failed : Bool}
    (run : SourceGraphSuccToPredRun elementBytes hash hashWord objectValue vertices receivers identity malloc state result failed)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) : SourceGraphSetStateValid elementBytes hash hashWord objectValue result := by
  obtain ⟨dictionary, born, birth, calls⟩ := run
  exact sourceGraphSetRun_valid _ pointerBytes _ _ _ calls
    (sourceGraphSetRun_valid _ pointerBytes _ _ _ birth (sourceGraphPredDictionaryInit_valid _ _ _ _ state valid))

theorem sourceGraphSuccToPredRun_ready (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (vertices : List V) (receivers identity : V → Nat) (malloc : V → V → Nat → Option Nat) {state result : SourceGraphSetState V}
    (run : SourceGraphSuccToPredRun elementBytes hash hashWord objectValue vertices receivers identity malloc state result false)
    (ready : SourceGraphSetStateReady state) : SourceGraphSetStateReady result := by
  obtain ⟨dictionary, born, birth, calls⟩ := run
  exact sourceGraphSetRun_ready _ _ _ _ calls rfl (sourceGraphSetRun_ready _ _ _ _ birth rfl (sourceGraphPredDictionaryInit_ready state ready))

theorem sourceGraphSuccToPredRun_membership (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (vertices : List V) (receivers identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {state result : SourceGraphSetState V}
    (run : SourceGraphSuccToPredRun elementBytes hash hashWord objectValue vertices receivers identity malloc state result false)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (node key : V) :
    key ∈ sourceGraphSetKeys result false node ↔ key ∈ vertices ∧ node ∈ sourceGraphSetKeys state true key := by
  obtain ⟨dictionary, born, birth, calls⟩ := run
  have bornValid := sourceGraphSetRun_valid _ pointerBytes _ _ _ birth (sourceGraphPredDictionaryInit_valid _ _ _ _ state valid)
  rw [sourceGraphPredAddRun_membership _ pointerBytes _ _ _ (sourceGraphSuccEdges vertices state) identity malloc calls bornValid node key,
    sourceGraphPredBirthRun_empty _ pointerBytes _ _ _ vertices receivers birth valid node]
  simp only [List.not_mem_nil, false_or, sourceGraphSuccEdges_membership]

theorem sourceGraphSuccToPredRun_outgoing_records (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (vertices : List V) (receivers identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {state result : SourceGraphSetState V} {failed : Bool}
    (run : SourceGraphSuccToPredRun elementBytes hash hashWord objectValue vertices receivers identity malloc state result failed)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (node : V) :
    sourceGraphSetObservedRecord result true node = sourceGraphSetObservedRecord state true node := by
  obtain ⟨dictionary, born, birth, calls⟩ := run
  have initValid := sourceGraphPredDictionaryInit_valid _ _ _ _ state valid
  rw [sourceGraphPredAddRun_outgoing_records _ pointerBytes _ _ _ _ identity malloc calls (sourceGraphSetRun_valid _ pointerBytes _ _ _ birth initValid) node,
    sourceGraphPredBirthRun_observed _ pointerBytes _ _ _ vertices receivers birth initValid true node]
  simp [sourceGraphSetObservedRecord, sourceGraphPredDictionaryInit]

theorem sourceGraphSuccToPredRun_incoming_history (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (vertices : List V) (receivers identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {state result : SourceGraphSetState V}
    (run : SourceGraphSuccToPredRun elementBytes hash hashWord objectValue vertices receivers identity malloc state result false)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (ready : SourceGraphSetStateReady state) :
    SourceSetHistoryRepresentation (sourceGraphIncomingTables result) (sourceGraphIncomingBranches result) :=
  sourceGraphSetState_incoming_history _ pointerBytes _ _ _ result (sourceGraphSuccToPredRun_valid _ pointerBytes _ _ _ _ _ _ _ run valid)
    (sourceGraphSuccToPredRun_ready _ _ _ _ _ _ _ _ run ready)

theorem sourceGraphSuccToPredRun_capacity_sum (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (vertices : List V) (receivers identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {state result : SourceGraphSetState V}
    (run : SourceGraphSuccToPredRun elementBytes hash hashWord objectValue vertices receivers identity malloc state result false)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (ready : SourceGraphSetStateReady state) :
    vertexWeightSum (sourceSetCapacity (sourceGraphIncomingTables result)) vertices ≤ sourceSetHistoricalCapacityBound vertices (sourceGraphIncomingBranches result) :=
  sourceSetHistoryRepresentation_sum vertices _ _ (sourceGraphSuccToPredRun_incoming_history _ pointerBytes _ _ _ _ _ _ _ run valid ready)

theorem sourceGraphSetState_keys_nodup (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (state : SourceGraphSetState V) (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (ready : SourceGraphSetStateReady state)
    (role : Bool) (node : V) : (sourceGraphSetKeys state role node).Nodup := by
  rw [← sourceGraphSetObservedRecord_keys]
  have recordValid := sourceGraphSetObservedRecord_valid _ _ _ _ state valid role node
  obtain ⟨stored, finished⟩ := sourceGraphSetObservedRecord_ready state ready role node
  rw [finished]
  exact (recordValid.2 stored finished).2.2.2.2.2

theorem sourceGraphSuccToPredRun_incoming_representation (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (vertices : List V) (receivers identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {state result : SourceGraphSetState V}
    (run : SourceGraphSuccToPredRun elementBytes hash hashWord objectValue vertices receivers identity malloc state result false)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (ready : SourceGraphSetStateReady state) (I : CollectInputs V)
    (graph : ∀ source target, I.edge source target = true ↔ source ∈ vertices ∧ target ∈ sourceGraphSetKeys state true source) :
    SourceIncomingSetTables I (sourceGraphIncomingTables result) := by
  refine ⟨?_, ?_⟩
  · intro node
    rw [sourceSetIncoming, sourceGraphIncomingTables_keys]
    exact sourceGraphSetState_keys_nodup _ _ _ _ result (sourceGraphSuccToPredRun_valid _ pointerBytes _ _ _ _ _ _ _ run valid)
      (sourceGraphSuccToPredRun_ready _ _ _ _ _ _ _ _ run ready) false node
  · intro node source
    rw [sourceSetIncoming, sourceGraphIncomingTables_keys]
    exact (sourceGraphSuccToPredRun_membership _ pointerBytes _ _ _ _ _ _ _ run valid node source).trans (graph source node).symm

theorem sourceGraphSuccToPred_from_lifetime_exists (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (word : ∀ cached, hashWord cached < 2 ^ 64) (objectValue : Nat → V)
    {A : Type} (externalRefs : A → Option Nat) {events : List (SourceGraphLifetimeEvent V)} {state : SourceGraphSetState V}
    (previous : SourceGraphLifetimeRun elementBytes hash hashWord objectValue externalRefs events sourceGraphSetEmpty state false)
    (vertices : List V) (receivers identity : V → Nat) (objects : ∀ node, objectValue (identity node) = node) (malloc : V → V → Nat → Option Nat)
    (dictionary : SourceGraphSuccDictionaryKeys state vertices)
    (distinct : ∀ a b, a ∈ vertices → b ∈ vertices → receivers a = receivers b → a = b)
    (fresh : ∀ node, node ∈ vertices → state.store (receivers node) = none)
    (closed : ∀ a b, a ∈ vertices → b ∈ sourceGraphSetKeys state true a → b ∈ vertices) :
    ∃ result failed, SourceGraphSuccToPredRun elementBytes hash hashWord objectValue vertices receivers identity malloc state result failed := by
  have valid := sourceGraphLifetimeRun_from_empty _ pointerBytes _ _ _ _ previous
  have ready : SourceGraphSetStateReady state := by
    apply sourceGraphLifetimeRun_ready _ _ _ _ _ previous rfl
    intro receiver record impossible
    cases impossible
  exact sourceGraphSuccToPredRun_exists _ pointerBytes _ _ word _ vertices receivers identity objects malloc state dictionary valid ready distinct fresh closed

theorem sourceGraphSuccToPred_from_lifetime_tables (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {A : Type} (externalRefs : A → Option Nat) {events : List (SourceGraphLifetimeEvent V)} {state result : SourceGraphSetState V}
    (previous : SourceGraphLifetimeRun elementBytes hash hashWord objectValue externalRefs events sourceGraphSetEmpty state false)
    (vertices : List V) (receivers identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    (run : SourceGraphSuccToPredRun elementBytes hash hashWord objectValue vertices receivers identity malloc state result false)
    (I : CollectInputs V) (graph : ∀ source target, I.edge source target = true ↔ source ∈ vertices ∧ target ∈ sourceGraphSetKeys state true source) :
    SourceIncomingSetTables I (sourceGraphIncomingTables result) ∧ SourceSetHistoryRepresentation (sourceGraphIncomingTables result) (sourceGraphIncomingBranches result) := by
  have valid := sourceGraphLifetimeRun_from_empty _ pointerBytes _ _ _ _ previous
  have ready : SourceGraphSetStateReady state := by
    apply sourceGraphLifetimeRun_ready _ _ _ _ _ previous rfl
    intro receiver record impossible
    cases impossible
  exact ⟨sourceGraphSuccToPredRun_incoming_representation _ pointerBytes _ _ _ _ _ _ _ run valid ready I graph,
    sourceGraphSuccToPredRun_incoming_history _ pointerBytes _ _ _ _ _ _ _ run valid ready⟩

end LNF.Reducible
