module
public import WordHashCommonROMReadOnly

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMPlanLoop
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonLoaderPlan (Op step execute)
open WordHashCommonROMRelation (Match)
open WordHashLookupPacket (word)

def checked (dataWidth : Nat) (state : State (layout dataWidth budget)) :=
  WordHashCommonMetadataMachine.execute (WordHashCommonROMLoop.check (layout dataWidth budget)) state

def next (dataWidth : Nat) (state : State (layout dataWidth budget)) :=
  WordHashCommonMetadataMachine.execute (WordHashCommonROMCycle.program (layout dataWidth budget)) (checked dataWidth state).1

theorem checked_match (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    Match dataWidth (checked dataWidth state).1 state :=
  WordHashCommonROMRelation.of_view (WordHashCommonROMLoop.check_view (layout dataWidth budget) state)

theorem checked_memory (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    (checked dataWidth state).1.core.memory=state.core.memory := by rfl

theorem checked_base (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    (checked dataWidth state).1.base=state.base := by rfl

theorem next_fuel (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    ((next dataWidth state).1.core.registers .fuel).val=(state.core.registers .fuel).val-1 := by
  rw [next,WordHashCommonROMCycle.cycle_fuel,checked,WordHashCommonROMLoop.check_fuel]

theorem profile_zero (dataWidth : Nat) (state : State (layout dataWidth budget))
    (zero : (state.core.registers .fuel).val=0) :
    WordHashCommonROMLoop.profile dataWidth budget state=((checked dataWidth state).1,2) := by
  rw [WordHashCommonROMLoop.profile]
  simp only [WordHashCommonROMLoop.check_fuel,zero,ite_true,WordHashCommonROMLoop.check_length]
  dsimp only [checked]

theorem profile_next (dataWidth : Nat) (state : State (layout dataWidth budget))
    (nonzero : (state.core.registers .fuel).val≠0) :
    WordHashCommonROMLoop.profile dataWidth budget state=
      ((WordHashCommonROMLoop.profile dataWidth budget (next dataWidth state).1).1,
        2+(next dataWidth state).2.length+(WordHashCommonROMLoop.profile dataWidth budget (next dataWidth state).1).2) := by
  rw [WordHashCommonROMLoop.profile]
  simp only [WordHashCommonROMLoop.check_fuel,ite_eq_right nonzero,WordHashCommonROMLoop.check_length]
  dsimp only [next,checked]

@[irreducible] def result (dataWidth : Nat) (state : State (layout dataWidth budget)) : State (layout dataWidth budget) :=
  (WordHashCommonROMLoop.profile dataWidth budget state).1

theorem result_eq (dataWidth : Nat) (state : State (layout dataWidth budget)) :
    result dataWidth state=(WordHashCommonROMLoop.profile dataWidth budget state).1 := by unfold result;rfl

theorem first_of_pair_eq {A B : Type} {before : A × B} {after : A} {charge : B}
    (h : before=(after,charge)) : before.1=after := by
  cases h
  rfl

theorem result_of_profile (dataWidth : Nat) (before after : State (layout dataWidth budget)) (charge : Nat)
    (h : WordHashCommonROMLoop.profile dataWidth budget before=
      ((WordHashCommonROMLoop.profile dataWidth budget after).1,charge)) :
    result dataWidth before=result dataWidth after := by
  unfold result
  exact first_of_pair_eq h

theorem result_zero (dataWidth : Nat) (state : State (layout dataWidth budget))
    (zero : (state.core.registers .fuel).val=0) : result dataWidth state=(checked dataWidth state).1 := by
  unfold result
  exact first_of_pair_eq (profile_zero dataWidth state zero)

theorem result_next (dataWidth : Nat) (state : State (layout dataWidth budget))
    (nonzero : (state.core.registers .fuel).val≠0) : result dataWidth state=result dataWidth (next dataWidth state).1 := by
  exact result_of_profile dataWidth state (next dataWidth state).1
    (2+(next dataWidth state).2.length+(WordHashCommonROMLoop.profile dataWidth budget (next dataWidth state).1).2)
    (profile_next dataWidth state nonzero)

theorem next_matches (dataWidth pc : Nat) (op : Op) (state : State (layout dataWidth budget))
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (stored : state.core.memory (WordHashCommonROMFetch.headerAddress dataWidth budget)=word (width (layout dataWidth budget)) pc)
    (loaded : WordHashCommonROMInstall.Loaded dataWidth budget state.core.memory pc op) :
    Match dataWidth (next dataWidth state).1 (step op state) ∧
    (next dataWidth state).1.core.memory (WordHashCommonROMFetch.headerAddress dataWidth budget)=
      word (width (layout dataWidth budget)) (pc+1) := by
  have hcbase : (checked dataWidth state).1.base=word (width (layout dataWidth budget)) (2^dataWidth) :=
    (checked_base dataWidth state).trans base
  have hcmem := checked_memory dataWidth state
  have hcstored : (checked dataWidth state).1.core.memory (WordHashCommonROMFetch.headerAddress dataWidth budget)=
      word (width (layout dataWidth budget)) pc := by rw [hcmem];exact stored
  have hcloaded : WordHashCommonROMInstall.Loaded dataWidth budget (checked dataWidth state).1.core.memory pc op := by
    rw [hcmem]
    exact loaded
  have hs:=WordHashCommonROMRelation.cycle_match dataWidth pc op (checked dataWidth state).1 hcbase hcstored hcloaded
  have ht:=WordHashCommonROMRelation.step_match op (checked dataWidth state).1 state (checked_match dataWidth state)
  have he:=WordHashCommonROMCycle.cycle_correct dataWidth budget pc op (checked dataWidth state).1 hcbase hcstored hcloaded
  have hmem : (next dataWidth state).1.core.memory=
      (WordHashCommonROMCounter.written dataWidth budget (step op (checked dataWidth state).1)
        (word (width (layout dataWidth budget)) (pc+1))).core.memory := WordHashCommonROMRelation.view_memory he
  have counter:=WordHashCommonROMCounter.written_pc dataWidth budget (step op (checked dataWidth state).1)
    (word (width (layout dataWidth budget)) (pc+1))
  exact ⟨WordHashCommonROMRelation.trans hs ht,
    (congrFun hmem (WordHashCommonROMFetch.headerAddress dataWidth budget)).trans counter⟩

theorem next_image (dataWidth pc : Nat) (op : Op) (state : State (layout dataWidth budget))
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (stored : state.core.memory (WordHashCommonROMFetch.headerAddress dataWidth budget)=word (width (layout dataWidth budget)) pc)
    (loaded : WordHashCommonROMInstall.Loaded dataWidth budget state.core.memory pc op)
    (safe : op=.store → (state.core.registers .x).val<WordHashCommonLayout.past (layout dataWidth budget))
    (imagePC : Nat) (imageOps : List Op) (imageRoom : imagePC+imageOps.length≤WordHashCommonPlanCatalogue.capacity)
    (imageLoaded : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory imagePC imageOps) :
    WordHashCommonROMInstall.ImageLoaded dataWidth budget (next dataWidth state).1.core.memory imagePC imageOps :=
  WordHashCommonROMReadOnly.match_image (next dataWidth state).1 (step op state)
    (next_matches dataWidth pc op state base stored loaded).1 imagePC imageOps imageRoom
    (WordHashCommonROMReadOnly.step_image dataWidth op state safe imagePC imageOps imageRoom imageLoaded)

theorem loop_matches (dataWidth pc : Nat) (ops : List Op) (state : State (layout dataWidth budget))
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (stored : state.core.memory (WordHashCommonROMFetch.headerAddress dataWidth budget)=word (width (layout dataWidth budget)) pc)
    (fuel : (state.core.registers .fuel).val=ops.length)
    (room : pc+ops.length≤WordHashCommonPlanCatalogue.capacity)
    (loaded : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory pc ops)
    (safe : WordHashCommonROMStoreSafety.Safe (layout dataWidth budget) ops state) :
    Match dataWidth (result dataWidth state) (execute ops state).1 ∧
    (result dataWidth state).core.memory (WordHashCommonROMFetch.headerAddress dataWidth budget)=
      word (width (layout dataWidth budget)) (pc+ops.length) := by
  induction ops generalizing pc state with
  | nil =>
    have zero : (state.core.registers .fuel).val=0 := fuel
    rw [result_zero dataWidth state zero]
    have hm:=checked_memory dataWidth state
    exact ⟨checked_match dataWidth state,by simpa only [List.length_nil,Nat.add_zero] using (congrFun hm _).trans stored⟩
  | cons op rest ih =>
    have nonzero : (state.core.registers .fuel).val≠0 := by simp only [List.length_cons] at fuel;omega
    have hs:=next_matches dataWidth pc op state base stored loaded.1
    have roomTail : (pc+1)+rest.length≤WordHashCommonPlanCatalogue.capacity := by
      simp only [List.length_cons] at room
      omega
    have baseTail : (next dataWidth state).1.base=word (width (layout dataWidth budget)) (2^dataWidth) :=
      hs.1.base.trans ((WordHashCommonROMCycle.plan_base _ op state).trans base)
    have fuelTail : ((next dataWidth state).1.core.registers .fuel).val=rest.length := by
      rw [next_fuel,fuel]
      simp only [List.length_cons,Nat.add_sub_cancel]
    have safeTail:=WordHashCommonROMRelation.safe_transfer rest (step op state) (next dataWidth state).1
      (WordHashCommonROMRelation.symm hs.1) safe.2
    have loadedStep:=WordHashCommonROMReadOnly.step_image dataWidth op state safe.1 (pc+1) rest roomTail loaded.2
    have loadedTail:=WordHashCommonROMReadOnly.match_image (next dataWidth state).1 (step op state) hs.1
      (pc+1) rest roomTail loadedStep
    have ht:=ih (pc+1) (next dataWidth state).1 baseTail hs.2 fuelTail roomTail loadedTail safeTail
    rw [result_next dataWidth state nonzero]
    constructor
    · exact WordHashCommonROMRelation.trans ht.1
        (WordHashCommonROMRelation.execute_match rest (next dataWidth state).1 (step op state) hs.1)
    · have add : (pc+1)+rest.length=pc+(op::rest).length := by simp only [List.length_cons];omega
      rw [←add]
      exact ht.2

theorem loop_correct_cost (dataWidth pc : Nat) (ops : List Op) (state : State (layout dataWidth budget))
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (stored : state.core.memory (WordHashCommonROMFetch.headerAddress dataWidth budget)=word (width (layout dataWidth budget)) pc)
    (fuel : (state.core.registers .fuel).val=ops.length)
    (room : pc+ops.length≤WordHashCommonPlanCatalogue.capacity)
    (loaded : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory pc ops)
    (safe : WordHashCommonROMStoreSafety.Safe (layout dataWidth budget) ops state) :
    WordHashCommonROMObservation.view (WordHashCommonROMLoop.profile dataWidth budget state).1=
      WordHashCommonROMObservation.view (WordHashCommonROMCounter.written dataWidth budget (execute ops state).1
        (word (width (layout dataWidth budget)) (pc+ops.length))) ∧
    (WordHashCommonROMLoop.profile dataWidth budget state).2≤46*ops.length+2 := by
  have hs:=loop_matches dataWidth pc ops state base stored fuel room loaded safe
  rw [←result_eq dataWidth state]
  exact ⟨WordHashCommonROMRelation.complete _ _ _ hs.1 hs.2,
    by simpa only [fuel] using WordHashCommonROMLoop.profile_bound dataWidth budget state⟩

theorem loop_extra (dataWidth pc : Nat) (ops : List Op) (state : State (layout dataWidth budget))
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (stored : state.core.memory (WordHashCommonROMFetch.headerAddress dataWidth budget)=word (width (layout dataWidth budget)) pc)
    (fuel : (state.core.registers .fuel).val=ops.length)
    (room : pc+ops.length≤WordHashCommonPlanCatalogue.capacity)
    (loaded : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory pc ops)
    (safe : WordHashCommonROMStoreSafety.Safe (layout dataWidth budget) ops state)
    (address : WordHashLookupPacket.Word (width (layout dataWidth budget)))
    (extra : WordHashCommonLayout.past (layout dataWidth budget)≤address.val)
    (different : address≠WordHashCommonROMFetch.headerAddress dataWidth budget) :
    (WordHashCommonROMLoop.profile dataWidth budget state).1.core.memory address=state.core.memory address := by
  rw [←result_eq dataWidth state]
  exact ((loop_matches dataWidth pc ops state base stored fuel room loaded safe).1.memory address different).trans
    (WordHashCommonROMReadOnly.execute_extra _ ops state safe address extra)

theorem loop_image (dataWidth pc : Nat) (ops : List Op) (state : State (layout dataWidth budget))
    (base : state.base=word (width (layout dataWidth budget)) (2^dataWidth))
    (stored : state.core.memory (WordHashCommonROMFetch.headerAddress dataWidth budget)=word (width (layout dataWidth budget)) pc)
    (fuel : (state.core.registers .fuel).val=ops.length)
    (room : pc+ops.length≤WordHashCommonPlanCatalogue.capacity)
    (loaded : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory pc ops)
    (safe : WordHashCommonROMStoreSafety.Safe (layout dataWidth budget) ops state)
    (imagePC : Nat) (imageOps : List Op) (imageRoom : imagePC+imageOps.length≤WordHashCommonPlanCatalogue.capacity)
    (imageLoaded : WordHashCommonROMInstall.ImageLoaded dataWidth budget state.core.memory imagePC imageOps) :
    WordHashCommonROMInstall.ImageLoaded dataWidth budget
      (WordHashCommonROMLoop.profile dataWidth budget state).1.core.memory imagePC imageOps := by
  rw [←result_eq dataWidth state]
  exact WordHashCommonROMReadOnly.match_image _ _ (loop_matches dataWidth pc ops state base stored fuel room loaded safe).1
    imagePC imageOps imageRoom (WordHashCommonROMReadOnly.execute_image dataWidth ops state safe imagePC imageOps imageRoom imageLoaded)

end DynamicLexBFS.WordHashCommonROMPlanLoop
