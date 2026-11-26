module

public import LNF.Reducible.SourceNativeSetRegistryCall

public section

/-! Finite shared-registry calls use the SAME current heap/records and
primitive responses. Readiness and separation are derived after each normal
call; allocation error stops before another request with its real write. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

structure NativeSetRegistryRequest (V : Type u) where
  object : Nat
  request : NativeSetReceiverRequest V

inductive NativeSetRegistryOutcome (V : Type u) where
  | finished (registry : NativeSetRegistry V)
  | memoryError (before after : NativeSetRegistry V)

def nativeSetRegistryPrefix : NativeSetRegistryOutcome V → NativeSetRegistry V
  | .finished registry | .memoryError registry _ => registry

def nativeSetRegistryReturned : NativeSetRegistryOutcome V → NativeSetRegistry V
  | .finished registry | .memoryError _ registry => registry

def nativeSetRegistryFailed : NativeSetRegistryOutcome V → Bool
  | .finished _ => false
  | .memoryError _ _ => true

inductive NativeSetRegistryRun (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) :
    List (NativeSetRegistryRequest V) → NativeSetRegistry V → List PythonSetMutationBranch → NativeSetRegistryOutcome V → List SourceSetCallCost → Prop where
  | done (registry : NativeSetRegistry V) : NativeSetRegistryRun dummy objectValue scratch hash [] registry [] (.finished registry) []
  | next {request : NativeSetRegistryRequest V} {rest : List (NativeSetRegistryRequest V)} {registry : NativeSetRegistry V}
      {result : NativeSetResizeDriverResult V} {branch : PythonSetMutationBranch} {cost : SourceSetCallCost} {branches : List PythonSetMutationBranch}
      {outcome : NativeSetRegistryOutcome V} {costs : List SourceSetCallCost} :
      NativeSetRegistryCall dummy objectValue scratch hash request.object request.request registry (some branch) result cost →
      NativeSetRegistryRun dummy objectValue scratch hash rest (nativeSetRegistryWrite registry request.object result) branches outcome costs →
      NativeSetRegistryRun dummy objectValue scratch hash (request :: rest) registry (branch :: branches) outcome (cost :: costs)
  | memoryError {request : NativeSetRegistryRequest V} {rest : List (NativeSetRegistryRequest V)} {registry : NativeSetRegistry V}
      {result : NativeSetResizeDriverResult V} {cost : SourceSetCallCost} :
      NativeSetRegistryCall dummy objectValue scratch hash request.object request.request registry none result cost →
      NativeSetRegistryRun dummy objectValue scratch hash (request :: rest) registry [] (.memoryError registry (nativeSetRegistryWrite registry request.object result)) [cost]

theorem nativeSetRegistryRun_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64) (objectValue : Nat → V)
    (scratch : Nat) (hash : V → Int) (requests : List (NativeSetRegistryRequest V))
    (valid : ∀ request, request ∈ requests → NativeSetReceiverRequestValid dummy objectValue hash request.request)
    (registry : NativeSetRegistry V) (ready : NativeSetRegistryReady dummy objectValue scratch registry)
    (registered : ∀ request, request ∈ requests → (registry.records request.object).isSome = true) :
    ∃ branches outcome costs, NativeSetRegistryRun dummy objectValue scratch hash requests registry branches outcome costs := by
  induction requests generalizing registry with
  | nil => exact ⟨[], .finished registry, [], .done registry⟩
  | cons request rest ih =>
    cases found : registry.records request.object with
    | none =>
      have present := registered request List.mem_cons_self
      rw [found] at present
      cases present
    | some record =>
      rcases record with ⟨table, state⟩
      obtain ⟨answer, result, cost, call, separated, normal, peers⟩ := nativeSetRegistryCall_exists dummy dummyPositive dummyBound objectValue scratch hash registry ready
        request.object table state found request.request (valid request List.mem_cons_self)
      cases answer with
      | none => exact ⟨[], .memoryError registry (nativeSetRegistryWrite registry request.object result), [cost], .memoryError call⟩
      | some branch =>
        have after := normal branch rfl
        have remaining : ∀ next, next ∈ rest → ((nativeSetRegistryWrite registry request.object result).records next.object).isSome = true := by
          intro next present
          rw [nativeSetRegistryWrite_domain registry request.object table state found result next.object]
          exact registered next (List.mem_cons_of_mem request present)
        obtain ⟨branches, outcome, costs, tail⟩ := ih (fun next present => valid next (List.mem_cons_of_mem request present)) _ after remaining
        exact ⟨branch :: branches, outcome, cost :: costs, .next call tail⟩

theorem nativeSetRegistryRun_prefix_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    {requests : List (NativeSetRegistryRequest V)} {registry : NativeSetRegistry V} {branches : List PythonSetMutationBranch}
    {outcome : NativeSetRegistryOutcome V} {costs : List SourceSetCallCost}
    (run : NativeSetRegistryRun dummy objectValue scratch hash requests registry branches outcome costs) :
    NativeSetRegistryReady dummy objectValue scratch registry → NativeSetRegistryReady dummy objectValue scratch (nativeSetRegistryPrefix outcome) := by
  induction run with
  | done | memoryError call => exact id
  | @next request rest registry result branch cost branches outcome costs call tail ih =>
    intro ready
    exact ih ((nativeSetRegistryCall_preserves dummy objectValue scratch hash request.object request.request registry call ready).2.1 branch rfl)

theorem nativeSetRegistryRun_returned_separated (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    {requests : List (NativeSetRegistryRequest V)} {registry : NativeSetRegistry V} {branches : List PythonSetMutationBranch}
    {outcome : NativeSetRegistryOutcome V} {costs : List SourceSetCallCost}
    (run : NativeSetRegistryRun dummy objectValue scratch hash requests registry branches outcome costs) :
    NativeSetRegistryReady dummy objectValue scratch registry → NativeSetRegistrySeparated scratch (nativeSetRegistryReturned outcome) := by
  induction run with
  | done => intro ready; exact ready.separated
  | @memoryError request rest registry result cost call =>
    intro ready
    exact (nativeSetRegistryCall_preserves dummy objectValue scratch hash request.object request.request registry call ready).1
  | @next request rest registry result branch cost branches outcome costs call tail ih =>
    intro ready
    exact ih ((nativeSetRegistryCall_preserves dummy objectValue scratch hash request.object request.request registry call ready).2.1 branch rfl)

theorem nativeSetRegistryRun_call_count (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    {requests : List (NativeSetRegistryRequest V)} {registry : NativeSetRegistry V} {branches : List PythonSetMutationBranch}
    {outcome : NativeSetRegistryOutcome V} {costs : List SourceSetCallCost}
    (run : NativeSetRegistryRun dummy objectValue scratch hash requests registry branches outcome costs) :
    costs.length = branches.length + if nativeSetRegistryFailed outcome then 1 else 0 := by
  induction run with
  | done | memoryError call => rfl
  | next call tail ih => simp only [List.length_cons]; omega

theorem nativeSetRegistryRun_calls_bounded (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    {requests : List (NativeSetRegistryRequest V)} {registry : NativeSetRegistry V} {branches : List PythonSetMutationBranch}
    {outcome : NativeSetRegistryOutcome V} {costs : List SourceSetCallCost}
    (run : NativeSetRegistryRun dummy objectValue scratch hash requests registry branches outcome costs) : costs.length ≤ requests.length := by
  induction run with
  | done => exact Nat.zero_le _
  | memoryError call => change 1 ≤ _ + 1; omega
  | next call tail ih => simp only [List.length_cons]; omega

end LNF.Reducible
