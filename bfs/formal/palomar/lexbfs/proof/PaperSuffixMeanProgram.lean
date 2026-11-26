module
public import PaperFirstHitSuffixFlags
public import PaperFirstHitFinish

@[expose] public section

/-! D2 / S04.expectation, necessary for LEX:thm:complexity and
LEX:complexity:probability. Compose existing executed dictionary clients for
the complete stored suffix and its second-pass scratch reset. No new table
encoding is introduced. Lists, record sets and counters in proofs are ghosts. -/
namespace DynamicLexBFS.PaperSuffixMeanProgram
open PaperFirstHitSuffixSource PaperFirstHitSuffixState PaperVerifierMeter

def step {width : Nat} (bits r T p : Nat) (seed : PaperAffineHash.Seed width) (old : State) : Result State :=
  let marked := mark bits true true p seed old
  let adjacent := read bits p seed marked.value
  let changed := row bits r T p adjacent.value.1 seed adjacent.value.2
  ⟨changed.value,units marked+units adjacent+units changed+128,0⟩

def run {width : Nat} (bits r T : Nat) : List Nat → PaperAffineHash.Seed width → State → Result State
  | [],_,old => ⟨old,64,0⟩
  | p::ps,seed,old =>
    let first := step bits r T p seed old
    let rest := run bits r T ps seed first.value
    ⟨rest.value,units first+units rest+128,0⟩

def clearStep {width : Nat} (bits p : Nat) (seed : PaperAffineHash.Seed width) (old : State) : Result State :=
  let marked := mark bits true false p seed old
  let adjacent := read bits p seed marked.value
  let changed := PaperFirstHitSuffixFlags.clearFlags bits adjacent.value.1 seed adjacent.value.2
  ⟨changed.value,units marked+units adjacent+units changed+128,0⟩

def clear {width : Nat} (bits : Nat) : List Nat → PaperAffineHash.Seed width → State → Result State
  | [],_,old => ⟨old,64,0⟩
  | p::ps,seed,old =>
    let first := clearStep bits p seed old
    let rest := clear bits ps seed first.value
    ⟨rest.value,units first+units rest+128,0⟩

def finish {width : Nat} (bits r T : Nat) (xs : List Nat) (seed : PaperAffineHash.Seed width) (old : State) : Result State :=
  let first := run bits r T xs seed old
  let reset := clear bits xs seed first.value
  ⟨reset.value,units first+units reset+128,0⟩

def toPass (state : Logical) : PaperFirstHitPass.State Nat := ⟨⟨state.tree,state.hit⟩,state.marked⟩

theorem source_pass (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (graph : CircularIndex.State Nat Nat)
    (xs : List Nat) (state : Logical) :
    toPass (PaperFirstHitSuffixSource.run r position T graph xs state)=
      (PaperFirstHitPass.run r position T graph xs (toPass state)).value := by
  induction xs generalizing state with
  | nil => rfl
  | cons p ps ih =>
    let marked := IndexedReach.mark state.marked p
    let first := PaperFirstHitPass.row r position T p (neighbors graph p) ⟨⟨state.tree,state.hit⟩,marked⟩
    have hr := PaperFirstHitPass.row_correct r position T p (neighbors graph p) ⟨⟨state.tree,state.hit⟩,marked⟩
    have hmark : first.value.marked=marked := hr.2.1
    have he : toPass (PaperFirstHitSuffixSource.step r position T graph p state)=first.value := by
      change ⟨(PaperFirstHit.row r position T (PaperPrefixView.view position T marked) p
        (neighbors graph p) ⟨state.tree,state.hit⟩).value,marked⟩=first.value
      rw [←hr.1]
      change (⟨first.value.fields,marked⟩ : PaperFirstHitPass.State Nat)=first.value
      rw [←hmark]
    change toPass (PaperFirstHitSuffixSource.run r position T graph ps
      (PaperFirstHitSuffixSource.step r position T graph p state))=_
    rw [ih,he]
    rfl

theorem source_clear (graph : CircularIndex.State Nat Nat) (xs : List Nat) (state : Logical) :
    toPass (PaperFirstHitSuffixFlags.clearSource graph xs state)=
      (PaperFirstHitReset.run graph xs (toPass state)).value := by
  induction xs generalizing state with
  | nil => rfl
  | cons p ps ih =>
    have hc : (PaperFirstHitReset.clearKeys (neighbors graph p) state.hit).value=
        PaperFirstHitSuffixFlags.eraseKeys state.hit (neighbors graph p) := by
      funext v
      rw [PaperFirstHitReset.clearKeys_value,PaperFirstHitSuffixFlags.eraseKeys_value]
    change toPass (PaperFirstHitSuffixFlags.clearSource graph ps
      (PaperFirstHitSuffixFlags.clearStep graph p state))=_
    rw [ih]
    dsimp only [neighbors] at hc
    simp only [PaperFirstHitReset.run,toPass,PaperFirstHitSuffixFlags.clearStep,neighbors]
    rw [hc]

theorem source_finish (r : Nat) (position : PositionStore.Store Nat) (T : Nat) (graph : CircularIndex.State Nat Nat)
    (xs : List Nat) (tree : CircularTree.State Nat) :
    toPass (PaperFirstHitSuffixFlags.clearSource graph xs
      (PaperFirstHitSuffixSource.run r position T graph xs ⟨tree,fun _ => false,fun _ => false⟩))=
      (PaperFirstHitFinish.run r position T graph xs tree).value := by
  rw [source_clear,source_pass]
  rfl

end DynamicLexBFS.PaperSuffixMeanProgram
