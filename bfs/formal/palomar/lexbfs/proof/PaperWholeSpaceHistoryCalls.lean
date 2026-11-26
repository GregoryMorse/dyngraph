module
public import PaperWholeSpaceStepDomain
public import PaperWholeSpaceInitializedEntry

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 2000000

/-! LEX:thm:correct and LEX:thm:complexity. Iterate the release-aware
action on its returned stores and account for its expected work with
one hash seed across the history. -/
namespace DynamicLexBFS.PaperWholeSpaceHistoryCalls
open PaperGrowingStored PaperVerifierMeter
open PaperRawHistoryModel (Witness Represented)
open PaperWholeSpaceDispatch (RegistrationSpace registrationsFor)

def run {width : Nat} (bits r : Nat) (seed : PaperAffineHash.Seed width) :
    List (Action Nat) → PaperRawEntryProgram.State → Result PaperRawEntryProgram.State
  | [],old => ⟨old,64,0⟩
  | action::rest,old =>
    let each := PaperWholeSpaceDispatch.step bits r action seed old
    let later := run bits r seed rest each.value
    ⟨later.value,units each+units later+64,0⟩

structure Entry {width : Nat} (bits : Nat) (E : Nat → Nat → Bool) (r : Nat) (V order : List Nat)
    (state : State Nat) (data : Witness) (bounds : Nat → Option Nat)
    (stores : PaperAffineHash.Seed width → PaperRawEntryProgram.State) : Prop where
  invariant : PaperWholeSpaceEntry.Invariant bits E r V order state data.records data.position bounds
  root : r∈V
  nodup : V.Nodup
  support : PaperGraphSupport.Support E V
  modeled : ∀ seed, Represented bits seed data (stores seed) state bounds
  keys : PaperWholeSpaceEntry.OnlyCertificate bits (data.records .certificate)

inductive Trace {width : Nat} (bits r : Nat) (bounds : Nat → Option Nat) :
    (Nat → Nat → Bool) → List Nat → List Nat → State Nat → Witness →
    (PaperAffineHash.Seed width → PaperRawEntryProgram.State) → List (Action Nat) → Nat → Prop where
  | nil {E V order state data stores} (current : Entry bits E r V order state data bounds stores) :
    Trace bits r bounds E V order state data stores [] 0
  | cons {E V order state data stores action rest work selected next returned}
      (current : Entry bits E r V order state data bounds stores)
      (registration : RegistrationSpace bits E V (registrationsFor action) state data stores)
      (mean : PaperAffineHash.mean (fun seed => units (PaperWholeSpaceDispatch.step bits r action seed (stores seed)))≤
        2305843009213693952*stepBudget action E V order state*PaperAffineHash.samples width)
      (later : Trace bits r bounds (nextGraph E action) (nextUniverse V action) selected next returned
        (fun seed => (PaperWholeSpaceDispatch.step bits r action seed (stores seed)).value) rest work) :
    Trace bits r bounds E V order state data stores (action::rest) (stepBudget action E V order state+work)

theorem step_entry {width : Nat} (bits r : Nat) (bounds : Nat → Option Nat)
    (E : Nat → Nat → Bool) (V order : List Nat) (state : State Nat)
    (data : Witness) (stores : PaperAffineHash.Seed width → PaperRawEntryProgram.State) (action : Action Nat)
    (current : Entry bits E r V order state data bounds stores)
    (domains : PaperRawEntryModel.Domains width bits action V order state data.records data.tree data.position) :
    let ran := fun seed => PaperWholeSpaceDispatch.step bits r action seed (stores seed)
    RegistrationSpace bits E V (registrationsFor action) state data stores ∧
    ∃ selected next returned,
      Entry bits (nextGraph E action) r (nextUniverse V action) selected next returned bounds
        (fun seed => (ran seed).value) ∧
      PaperAffineHash.mean (fun seed => units (ran seed))≤
        2305843009213693952*stepBudget action E V order state*PaperAffineHash.samples width := by
  obtain ⟨peak,order',state',data',inv,root,nodup,support,hold,keys,mean⟩ :=
    PaperWholeSpaceDispatch.step_with_domain bits action E r V order state current.root current.nodup
      current.support data bounds stores current.modeled current.invariant current.keys domains
  exact ⟨peak,order',state',data',⟨inv,root,nodup,support,hold,keys⟩,mean⟩

theorem run_correct_mean {width : Nat} {bits r : Nat} {bounds : Nat → Option Nat}
    {E : Nat → Nat → Bool} {V order : List Nat} {state : State Nat} {data : Witness}
    {stores : PaperAffineHash.Seed width → PaperRawEntryProgram.State} {actions : List (Action Nat)} {work : Nat}
    (trace : Trace bits r bounds E V order state data stores actions work) :
    (∃ selected next returned, Entry bits (PaperStoredHistory.finalGraph E actions) r
      (PaperStoredHistory.finalUniverse V actions) selected next returned bounds
      (fun seed => (run bits r seed actions (stores seed)).value)) ∧
    PaperAffineHash.mean (fun seed => units (run bits r seed actions (stores seed)))≤
      (2305843009213693952*work+64*(actions.length+1))*PaperAffineHash.samples width := by
  induction trace with
  | @nil E V order state data stores current =>
    refine ⟨⟨order,state,data,current⟩,?_⟩
    change PaperAffineHash.mean (fun _ : PaperAffineHash.Seed width => 64)≤64*PaperAffineHash.samples width
    rw [PaperAffineHash.mean_constant,Nat.mul_comm] <;> exact Nat.le_refl _
  | @cons E V order state data stores action rest work selected next returned current registration mean later ih =>
    let ran := fun seed => PaperWholeSpaceDispatch.step bits r action seed (stores seed)
    let after := fun seed => units (run bits r seed rest (ran seed).value)
    have total : (fun seed => units (run bits r seed (action::rest) (stores seed))) =
        (fun seed => units (ran seed)+after seed+64) := by
      funext seed
      exact Nat.add_zero _
    refine ⟨ih.1,?_⟩
    rw [total,PaperAffineHash.mean_add,PaperAffineHash.mean_add,PaperAffineHash.mean_constant,
      Nat.mul_comm (PaperAffineHash.samples width) 64]
    have each : PaperAffineHash.mean (fun seed => units (ran seed))≤
        2305843009213693952*stepBudget action E V order state*PaperAffineHash.samples width := mean
    have following : PaperAffineHash.mean after≤
        (2305843009213693952*work+64*(rest.length+1))*PaperAffineHash.samples width := ih.2
    apply Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add each following) _)
    rw [←Nat.add_mul,←Nat.add_mul]
    apply Nat.mul_le_mul_right
    simp only [List.length_cons,Nat.mul_add]
    omega

end DynamicLexBFS.PaperWholeSpaceHistoryCalls
