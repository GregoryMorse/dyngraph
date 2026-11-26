module

public import LNF.Reducible.SourceGraphSetPruning

@[expose] public section

/-! The literal pred[y].add(x) receiver sequence. Calls are in the supplied
source iteration order; no successor-order sorting or alternate container is
introduced. Complete existence retains an allocation-error prefix. All outgoing
object records are framed, deriving frozen source tables for nested iteration.
Normal incoming membership follows from the SAME calls, not a final relation
certificate. Native dictionary/object/hash/refcount/runtime remains separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

def sourceGraphPredAddEvents (edges : List (V × V)) (identity : V → Nat) (malloc : V → V → Nat → Option Nat) : List (SourceGraphSetEvent V) :=
  edges.map fun edge => .call false edge.2 ⟨true, edge.1, identity edge.1, malloc edge.1 edge.2⟩

theorem sourceGraphSetStep_observed_frame (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {state result : SourceGraphSetState V} {role : Bool} {node : V} {request : SourceSetRequest V} {failed : Bool}
    (step : SourceGraphSetStep elementBytes hash hashWord objectValue (.call role node request) state result failed)
    (unique : SourceGraphSetRefsUnique state) (otherRole : Bool) (otherNode : V) (distinct : (otherRole, otherNode) ≠ (role, node)) :
    sourceGraphSetObservedRecord result otherRole otherNode = sourceGraphSetObservedRecord state otherRole otherNode := by
  cases step with
  | call state role node receiver record request before after branch cost reference found ready object call =>
    cases otherRef : state.refs otherRole otherNode with
    | none => simp [sourceGraphSetObservedRecord, sourceGraphSetWrite, otherRef]
    | some other =>
      have different : other ≠ receiver := by
        intro same
        subst other
        have equality := unique otherRole otherNode role node receiver otherRef reference
        exact distinct (Prod.ext equality.1 equality.2)
      simp [sourceGraphSetObservedRecord, sourceGraphSetWrite, sourceSetObjectWrite, otherRef, different]

theorem sourceGraphPredAddStep_membership (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (a b : V) (identity : Nat) (malloc : Nat → Option Nat) {state result : SourceGraphSetState V}
    (step : SourceGraphSetStep elementBytes hash hashWord objectValue (.call false b ⟨true, a, identity, malloc⟩) state result false)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (node key : V) :
    key ∈ sourceGraphSetKeys result false node ↔ (key = a ∧ node = b) ∨ key ∈ sourceGraphSetKeys state false node := by
  by_cases same : node = b
  · subst node
    simpa using sourceGraphSetStep_call_membership elementBytes hash hashWord objectValue step rfl valid key
  · have framed := sourceGraphSetStep_call_frame elementBytes hash hashWord objectValue step valid.2.2 false node
      (by intro impossible; exact same (congrArg Prod.snd impossible))
    rw [framed]
    simp [same]

theorem sourceGraphPredAddRun_exists (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (word : ∀ cached, hashWord cached < 2 ^ 64) (objectValue : Nat → V)
    (edges : List (V × V)) (identity : V → Nat) (objects : ∀ node, objectValue (identity node) = node) (malloc : V → V → Nat → Option Nat)
    (state : SourceGraphSetState V) (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (ready : SourceGraphSetStateReady state)
    (registered : ∀ edge, edge ∈ edges → ∃ receiver, state.refs false edge.2 = some receiver) :
    ∃ result failed, SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphPredAddEvents edges identity malloc) state result failed := by
  induction edges generalizing state with
  | nil => exact ⟨state, false, .done state⟩
  | cons edge rest ih =>
    obtain ⟨receiver, reference⟩ := registered edge (List.mem_cons_self)
    obtain ⟨middle, firstFailed, first⟩ := sourceGraphSetStep_call_exists elementBytes pointerBytes hash hashWord word objectValue state valid ready false edge.2 receiver reference
      ⟨true, edge.1, identity edge.1, malloc edge.1 edge.2⟩ (objects edge.1)
    cases firstFailed with
    | true => exact ⟨middle, true, .error first⟩
    | false =>
      have middleValid := sourceGraphSetStep_valid _ pointerBytes _ _ _ first valid
      have middleReady := sourceGraphSetStep_ready _ _ _ _ first rfl ready
      have middleRegistered : ∀ later, later ∈ rest → ∃ id, middle.refs false later.2 = some id := by
        intro later included
        obtain ⟨id, found⟩ := registered later (List.mem_cons_of_mem edge included)
        exact ⟨id, by rw [sourceGraphSetStep_call_refs _ _ _ _ first]; exact found⟩
      obtain ⟨result, failed, tail⟩ := ih middle middleValid middleReady middleRegistered
      exact ⟨result, failed, .next first tail⟩

theorem sourceGraphPredAddRun_refs (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (edges : List (V × V)) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {state result : SourceGraphSetState V} {failed : Bool}
    (run : SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphPredAddEvents edges identity malloc) state result failed) : result.refs = state.refs := by
  induction edges generalizing state result with
  | nil => cases run with | done => rfl
  | cons edge rest ih =>
    cases run with
    | next first tail => exact (ih tail).trans (sourceGraphSetStep_call_refs _ _ _ _ first)
    | error first => exact sourceGraphSetStep_call_refs _ _ _ _ first

theorem sourceGraphPredAddRun_outgoing_records (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (edges : List (V × V)) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {state result : SourceGraphSetState V} {failed : Bool}
    (run : SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphPredAddEvents edges identity malloc) state result failed)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (node : V) :
    sourceGraphSetObservedRecord result true node = sourceGraphSetObservedRecord state true node := by
  induction edges generalizing state result with
  | nil => cases run with | done => rfl
  | cons edge rest ih =>
    cases run with
    | next first tail =>
      have framed := sourceGraphSetStep_observed_frame _ _ _ _ first valid.2.2 true node (by intro impossible; cases congrArg Prod.fst impossible)
      exact (ih tail (sourceGraphSetStep_valid _ pointerBytes _ _ _ first valid)).trans framed
    | error first => exact sourceGraphSetStep_observed_frame _ _ _ _ first valid.2.2 true node (by intro impossible; cases congrArg Prod.fst impossible)

theorem sourceGraphPredAddRun_membership (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (edges : List (V × V)) (identity : V → Nat) (malloc : V → V → Nat → Option Nat)
    {state result : SourceGraphSetState V}
    (run : SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphPredAddEvents edges identity malloc) state result false)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (node key : V) :
    key ∈ sourceGraphSetKeys result false node ↔ key ∈ sourceGraphSetKeys state false node ∨ (key, node) ∈ edges := by
  induction edges generalizing state result with
  | nil => cases run with | done => simp
  | cons edge rest ih =>
    cases run with
    | next first tail =>
      rw [ih tail (sourceGraphSetStep_valid _ pointerBytes _ _ _ first valid),
        sourceGraphPredAddStep_membership _ _ _ _ edge.1 edge.2 _ _ first valid node key]
      cases edge
      simp only [List.mem_cons, Prod.mk.injEq, or_assoc, or_comm, or_left_comm]

def sourceGraphSuccEdges (vertices : List V) (state : SourceGraphSetState V) : List (V × V) :=
  vertices.flatMap fun node => (sourceGraphSetKeys state true node).map fun target => (node, target)

omit [DecidableEq V] in
theorem sourceGraphSuccEdges_membership (vertices : List V) (state : SourceGraphSetState V) (a b : V) :
    (a, b) ∈ sourceGraphSuccEdges vertices state ↔ a ∈ vertices ∧ b ∈ sourceGraphSetKeys state true a := by
  constructor
  · intro included
    obtain ⟨node, nodeIn, rowIn⟩ := List.mem_flatMap.mp included
    obtain ⟨target, targetIn, pair⟩ := List.mem_map.mp rowIn
    cases pair
    exact ⟨nodeIn, targetIn⟩
  · intro included
    exact List.mem_flatMap.mpr ⟨a, included.1, List.mem_map.mpr ⟨b, included.2, rfl⟩⟩

omit [DecidableEq V] in
theorem sourceGraphSuccEdges_length (vertices : List V) (state : SourceGraphSetState V) :
    (sourceGraphSuccEdges vertices state).length = vertexWeightSum (fun node => (sourceGraphSetKeys state true node).length) vertices := by
  induction vertices with
  | nil => rfl
  | cons node rest ih => simpa [sourceGraphSuccEdges, vertexWeightSum] using ih

end LNF.Reducible
