module
public import PaperRegistrationMean

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! D3 registration blocks: the source fold is the SAME raw API history.
One registration grows the node counter by at most two, the slot counter
by at most one and the registered count by at most one. No freshness of
the input list, next invariant or future numeric margin is assumed. -/
namespace DynamicLexBFS.PaperRegistrationBatchSource
open History CertificateHeap PaperGraphSupport

def apply : PaperStoredRegistration.State Nat → List Nat → PaperStoredRegistration.State Nat
  | state,[] => state
  | state,v::rest => apply (PaperEndpointRegistration.ensure state v).1 rest

def «universe» : List Nat → List Nat → List Nat
  | V,[] => V
  | V,v::rest => «universe» (includeVertex V v) rest

theorem machine_growth (state : LeafMachine.State Nat) (tip v : Nat) :
    let out := PaperStoredRegistration.register state tip v
    out.state.base.certificate.next≤state.base.certificate.next+2 ∧
      out.state.base.nextSlot≤state.base.nextSlot+1 := by
  cases found : state.base.certificate.heap tip with
  | none =>
    simp only [PaperStoredRegistration.register,found]
    constructor <;> omega
  | some node =>
    rcases node with ⟨parent,born,data⟩
    cases data with
    | branch kind time left right =>
      simp only [PaperStoredRegistration.register,found]
      constructor <;> omega
    | cell cell =>
      simp only [PaperStoredRegistration.register,found,PaperStoredRegistration.atCell]
      constructor <;> omega
    | done w time =>
      simp only [PaperStoredRegistration.register,found,PaperStoredRegistration.atRoot,CertificateRecord.fork]
      constructor <;> omega

theorem ensure_growth (state : PaperStoredRegistration.State Nat) (v : Nat) :
    let out := (PaperEndpointRegistration.ensure state v).1
    out.base.base.base.core.machine.base.certificate.next≤state.base.base.base.core.machine.base.certificate.next+2 ∧
      out.base.base.base.core.machine.base.nextSlot≤state.base.base.base.core.machine.base.nextSlot+1 ∧
      out.base.base.base.core.registered≤state.base.base.base.core.registered+1 := by
  have machine := machine_growth state.base.base.base.core.machine state.tip v
  unfold PaperEndpointRegistration.ensure
  split
  · dsimp only
    constructor
    · omega
    · constructor <;> omega
  · dsimp only [PaperStoredRegistration.grow]
    exact ⟨machine.1,machine.2,Nat.le_refl _⟩

theorem growth (state : PaperStoredRegistration.State Nat) (vertices : List Nat) :
    let out := apply state vertices
    out.base.base.base.core.machine.base.certificate.next≤state.base.base.base.core.machine.base.certificate.next+2*vertices.length ∧
      out.base.base.base.core.machine.base.nextSlot≤state.base.base.base.core.machine.base.nextSlot+vertices.length ∧
      out.base.base.base.core.registered≤state.base.base.base.core.registered+vertices.length := by
  induction vertices generalizing state with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | cons v rest ih =>
    have one := ensure_growth state v
    have tail := ih (PaperEndpointRegistration.ensure state v).1
    dsimp only [apply]
    simp only [List.length_cons,Nat.mul_succ]
    exact ⟨by omega,by omega,by omega⟩

theorem native (state : PaperStoredRegistration.State Nat) (vertices : List Nat) :
    PaperRegistrationDomain.outside (apply state vertices)=PaperRegistrationDomain.outside state := by
  induction vertices generalizing state with
  | nil => rfl
  | cons v rest ih =>
    exact (ih (PaperEndpointRegistration.ensure state v).1).trans (PaperRegistrationDomain.ensure_native state v)

theorem correct (E : Nat → Nat → Bool) (r : Nat) (V order vertices : List Nat)
    (state : PaperStoredRegistration.State Nat)
    (hm : PaperStoredRegistration.Model E r V order state) (hr : r∈V) (hn : V.Nodup) (hs : Support E V) :
    PaperStoredRegistration.Model E r («universe» V vertices) order (apply state vertices) := by
  induction vertices generalizing V state with
  | nil => exact hm
  | cons v rest ih =>
    have next := (PaperEndpointRegistration.ensure_correct E r V order state v hm hr hn hs).1
    exact ih (includeVertex V v) (PaperEndpointRegistration.ensure state v).1 next
      (include_subset V v hr) (include_unique V v hn) (support_mono E V _ hs (include_subset V v))

theorem universe_history (V vertices : List Nat) :
    «universe» V vertices=PaperStoredHistory.finalUniverse V (vertices.map PaperGrowingStored.Action.register) := by
  induction vertices generalizing V with
  | nil => rfl
  | cons v rest ih => exact ih (includeVertex V v)

theorem traced (E : Nat → Nat → Bool) (r : Nat) (V order vertices : List Nat)
    (graph : PaperGraphIndex.State Nat) (state : PaperStoredRegistration.State Nat)
    (hg : PaperGraphIndex.Model E graph)
    (hm : PaperStoredRegistration.Model E r V order state) (hr : r∈V) (hn : V.Nodup) (hs : Support E V) :
    ∃ words requests,PaperHistoryAccounting.Trace r E V ⟨graph,state⟩
      (vertices.map PaperGrowingStored.Action.register) ⟨graph,apply state vertices⟩ words requests vertices.length := by
  induction vertices generalizing V state with
  | nil => exact ⟨0,0,.nil ⟨hg,hm⟩⟩
  | cons v rest ih =>
    let next := (PaperEndpointRegistration.ensure state v).1
    have nextModel := (PaperEndpointRegistration.ensure_correct E r V order state v hm hr hn hs).1
    have root := include_subset V v hr
    have unique := include_unique V v hn
    have support := support_mono E V _ hs (include_subset V v)
    obtain ⟨words,requests,tail⟩ := ih (includeVertex V v) next nextModel root unique support
    have stepEq : (PaperGrowingStored.step (.register v) E r V order ⟨graph,state⟩ ⟨hg,hm⟩ hr hn hs).value=
        (⟨graph,next⟩ : PaperGrowingStored.State Nat) := by
      change (⟨graph,(PaperRegistrationProgram.ensure state v).value⟩ : PaperGrowingStored.State Nat)=_
      rw [(PaperRegistrationProgram.ensure_refines state v).1]
    have nextFull : PaperGrowingStored.Model E r (includeVertex V v) order
        (PaperGrowingStored.step (.register v) E r V order ⟨graph,state⟩ ⟨hg,hm⟩ hr hn hs).value := by
      rw [stepEq]
      exact ⟨hg,nextModel⟩
    rw [←stepEq] at tail
    have joined := PaperHistoryAccounting.Trace.cons ⟨hg,hm⟩ hr hn hs nextFull tail
    change PaperHistoryAccounting.Trace r E V ⟨graph,state⟩
      ((.register v)::rest.map PaperGrowingStored.Action.register) ⟨graph,apply next rest⟩ _ _ (1+rest.length) at joined
    rw [Nat.add_comm 1 rest.length] at joined
    exact ⟨_,_,joined⟩

end DynamicLexBFS.PaperRegistrationBatchSource
