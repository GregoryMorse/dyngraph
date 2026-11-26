module
public import PaperActiveCache
public import PaperGrowingSequence

@[expose] public section

/-! Closed constant-work isolated registration, including both certificate
cases and the actual indexed tracked-membership and endpoint guards. -/
namespace DynamicLexBFS.PaperRegistrationProgram
open PaperVerifierMeter IndexedCells
variable {α : Type} [DecidableEq α]

def member (state : IndexedCells.State α) (slot : Nat) (v : α) : Result (IndexedCells.State α) :=
  let linked := PaperRecordingLinks.insertBefore state.links (sentinel slot) (IndexedCells.member v)
  ⟨⟨linked.value,IndexedOwners.put state.owner v (some slot)⟩,linked.words+64,linked.requests+1⟩

theorem member_refines (state : IndexedCells.State α) (slot : Nat) (v : α) :
    (member state slot v).value=(PaperRegisterMembers.append state slot v).1 ∧ units (member state slot v) ≤ 256 := by
  have h := PaperRecordingLinks.insert_refines state.links (sentinel slot) (IndexedCells.member v)
  refine ⟨by simp only [member,h.1,PaperRegisterMembers.append],?_⟩
  simp only [member,units]; simp only [units] at h; omega

def partition (state : IndexedRefinement.State α) (slot : Nat) (v : α) : Result (IndexedRefinement.State α) :=
  let empty := PaperRecordingCells.emptyCell state.members slot
  let grown := member state.members slot v
  if empty.value then
    let outer := PaperRecordingLinks.insertBefore state.outer 0 slot
    ⟨⟨grown.value,outer.value⟩,empty.words+grown.words+outer.words+64,empty.requests+grown.requests+outer.requests⟩
  else ⟨⟨grown.value,state.outer⟩,empty.words+grown.words+64,empty.requests+grown.requests⟩

theorem partition_refines (state : IndexedRefinement.State α) (slot : Nat) (v : α) :
    (partition state slot v).value=(PaperRegistrationPartition.append state slot v).1 ∧
    units (partition state slot v) ≤ 1024 := by
  have he := PaperRecordingCells.empty_refines state.members slot
  have hm := member_refines state.members slot v
  have ho := PaperRecordingLinks.insert_refines state.outer 0 slot
  by_cases hb : IndexedCells.emptyCell state.members slot=true
  · refine ⟨by simp only [partition,he.1,hm.1,ho.1,ite_eq_left hb,PaperRegistrationPartition.append],?_⟩
    simp only [partition,he.1,ite_eq_left hb,units]; simp only [units] at he hm ho; omega
  · refine ⟨by simp only [partition,he.1,hm.1,ite_eq_right hb,PaperRegistrationPartition.append],?_⟩
    simp only [partition,he.1,ite_eq_right hb,units]; simp only [units] at he hm; omega

def atCell (state : LeafMachine.State α) (tip slot : Nat) (v : α) : Result (LeafMachine.State α × Nat) :=
  let grown := partition state.base.partition slot v
  ⟨(⟨{state.base with partition := grown.value},state.visited,state.done⟩,tip),grown.words+64,grown.requests⟩

theorem cell_refines (state : LeafMachine.State α) (tip slot : Nat) (v : α) :
    (atCell state tip slot v).value=((PaperStoredRegistration.atCell state tip slot v).state,tip) ∧
    units (atCell state tip slot v) ≤ 2048 := by
  have h := partition_refines state.base.partition slot v
  refine ⟨by simp only [atCell,h.1,PaperStoredRegistration.atCell],?_⟩
  simp only [atCell,units]; simp only [units] at h; omega

def atRoot (state : LeafMachine.State α) (tip : Nat) (w : α) (time : Nat) (v : α) : Result (LeafMachine.State α × Nat) :=
  let slot := state.base.nextSlot
  let grown := partition state.base.partition slot v
  let made := PaperRecordingStep.fork state.base.certificate tip .root 0 (.done w time) (.cell slot)
  ⟨(⟨⟨grown.value,made.value,
      CertificateCellMap.put state.base.cellNode slot (some (state.base.certificate.next+1)),slot+1⟩,
      state.visited,CertificateLeafMap.put state.done w state.base.certificate.next⟩,state.base.certificate.next+1),
    grown.words+made.words+128,grown.requests+made.requests+2⟩

theorem root_refines (state : LeafMachine.State α) (tip : Nat) (w : α) (time : Nat) (v : α) :
    (atRoot state tip w time v).value=((PaperStoredRegistration.atRoot state tip w time v).state,
      (PaperStoredRegistration.atRoot state tip w time v).tip) ∧ units (atRoot state tip w time v) ≤ 2048 := by
  have hg := partition_refines state.base.partition state.base.nextSlot v
  have hf := PaperRecordingStep.fork_refines state.base.certificate tip .root 0 (.done w time) (.cell state.base.nextSlot)
  refine ⟨by simp only [atRoot,hg.1,hf.1,PaperStoredRegistration.atRoot],?_⟩
  simp only [atRoot,units]; simp only [units] at hg hf; omega

def register (state : LeafMachine.State α) (tip : Nat) (v : α) : Result (LeafMachine.State α × Nat) :=
  match state.base.certificate.heap tip with
  | some ⟨_,_,.cell slot⟩ => let out := atCell state tip slot v; ⟨out.value,out.words+64,out.requests+1⟩
  | some ⟨_,_,.done w time⟩ => let out := atRoot state tip w time v; ⟨out.value,out.words+64,out.requests+1⟩
  | _ => ⟨(state,tip),64,1⟩

theorem register_refines (state : LeafMachine.State α) (tip : Nat) (v : α) :
    (register state tip v).value=((PaperStoredRegistration.register state tip v).state,
      (PaperStoredRegistration.register state tip v).tip) ∧ units (register state tip v) ≤ 4096 := by
  cases hn : state.base.certificate.heap tip with
  | none => exact ⟨by simp only [register,PaperStoredRegistration.register,hn],by simp only [register,hn,units]; omega⟩
  | some node =>
    rcases node with ⟨p,b,data⟩
    cases data with
    | branch k t l r => exact ⟨by simp only [register,PaperStoredRegistration.register,hn],by simp only [register,hn,units]; omega⟩
    | cell slot =>
      have h := cell_refines state tip slot v
      refine ⟨by simp only [register,PaperStoredRegistration.register,hn,h.1,PaperStoredRegistration.atCell],?_⟩
      simp only [register,hn,units]; simp only [units] at h; omega
    | done w t =>
      have h := root_refines state tip w t v
      refine ⟨by simp only [register,PaperStoredRegistration.register,hn,h.1],?_⟩
      simp only [register,hn,units]; simp only [units] at h; omega

def grow (state : PaperStoredRegistration.State α) (v : α) : Result (PaperStoredRegistration.State α) :=
  let out := register state.base.base.base.core.machine state.tip v
  let old := state.base.base.base.core
  let core := {old with machine := out.value.1,registered := old.registered+1}
  ⟨⟨{state.base with base := {state.base.base with base := {state.base.base.base with core := core}}},out.value.2⟩,
    out.words+128,out.requests⟩

theorem grow_refines (state : PaperStoredRegistration.State α) (v : α) :
    (grow state v).value=(PaperStoredRegistration.grow state v).1 ∧ units (grow state v) ≤ 8192 := by
  have h := register_refines state.base.base.base.core.machine state.tip v
  refine ⟨by simp only [grow,h.1,PaperStoredRegistration.grow],?_⟩
  simp only [grow,units]; simp only [units] at h; omega

def ensure (state : PaperStoredRegistration.State α) (v : α) : Result (PaperStoredRegistration.State α) :=
  let found := PaperCutPreparation.locate state.base.base.base.core.machine.base state.base.base.base.core.machine.done v
  if found.value.isSome then ⟨state,found.words+64,found.requests⟩ else
    let added := grow state v
    ⟨added.value,found.words+added.words+64,found.requests+added.requests⟩

theorem ensure_refines (state : PaperStoredRegistration.State α) (v : α) :
    (ensure state v).value=(PaperEndpointRegistration.ensure state v).1 ∧ units (ensure state v) ≤ 16384 := by
  have hl := PaperCutPreparation.locate_refines state.base.base.base.core.machine.base state.base.base.base.core.machine.done v
  have hg := grow_refines state v
  have ht : (PaperCutPreparation.locate state.base.base.base.core.machine.base state.base.base.base.core.machine.done v).value.isSome=
      PaperEndpointRegistration.tracked state.base.base.base.core.machine v := by rw [hl.1]; rfl
  by_cases hb : PaperEndpointRegistration.tracked state.base.base.base.core.machine v=true
  · refine ⟨by simp only [ensure,PaperEndpointRegistration.ensure,ht,ite_eq_left hb],?_⟩
    simp only [ensure,ht,ite_eq_left hb,units]; simp only [units] at hl; omega
  · refine ⟨by simp only [ensure,PaperEndpointRegistration.ensure,ht,ite_eq_right hb,hg.1],?_⟩
    simp only [ensure,ht,ite_eq_right hb,units]; simp only [units] at hl hg; omega

def prepare (ins : Bool) (state : PaperStoredRegistration.State α) (x y : α) : Result (PaperStoredRegistration.State α) :=
  if ins then
    let first := ensure state x
    let second := ensure first.value y
    ⟨second.value,first.words+second.words+64,first.requests+second.requests⟩
  else ⟨state,64,0⟩

theorem prepare_refines (ins : Bool) (state : PaperStoredRegistration.State α) (x y : α) :
    (prepare ins state x y).value=(PaperEndpointRegistration.prepare ins state x y).1 ∧
    units (prepare ins state x y) ≤ 65536 := by
  cases ins with
  | false => exact ⟨rfl,by change 64 ≤ 65536; decide⟩
  | true =>
    have h1 := ensure_refines state x
    have h2 := ensure_refines (PaperEndpointRegistration.ensure state x).1 y
    refine ⟨by simp only [prepare,ite_true,h1.1,h2.1,PaperEndpointRegistration.prepare],?_⟩
    simp only [prepare,ite_true,h1.1,units]; simp only [units] at h1 h2; omega

theorem grow_correct_client (E : α → α → Bool) (r : α) (V order : List α) (state : PaperStoredRegistration.State α) (v : α)
    (hm : PaperStoredRegistration.Model E r V order state) (hr : r ∈ V) (hn : V.Nodup)
    (hc : Completion.Closed E V) (hf : v ∉ V) :
    PaperStoredRegistration.Model E r (V++[v]) order (grow state v).value ∧ units (grow state v) ≤ 8192 := by
  have h := PaperStoredRegistration.grow_correct E r V order state v hm hr hn hc hf
  have he := grow_refines state v
  exact ⟨by rw [he.1]; exact h.1,he.2⟩

end DynamicLexBFS.PaperRegistrationProgram
