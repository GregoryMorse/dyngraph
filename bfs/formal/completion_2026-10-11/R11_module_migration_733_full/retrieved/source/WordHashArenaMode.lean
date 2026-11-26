module
public import WordHashHeapSchedule

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashArenaMode
open WordHashLookupPacket

inductive Layout (width : Nat) where
  | single (cap : Nat) (hash : Word width → Fin cap) (slot : Bool)
  | active (oldCap newCap : Nat) (oldHash : Word width → Fin oldCap) (newHash : Word width → Fin newCap)
      (oldSlot newSlot : Bool)

structure State (width : Nat) where
  arena : WordHashArena.State width
  layout : Layout width
  head : Word width
  count : Word width
  otherHead : Word width
  otherCount : Word width

def Claims {width : Nat} (arena : WordHashArena.State width) : Layout width → Prop
  | .single cap _ slot => 0<cap ∧ (WordHashArena.get arena slot).val=cap ∧ (WordHashArena.get arena (!slot)).val=0
  | .active oldCap newCap _ _ oldSlot newSlot =>
      0<oldCap ∧ 0<newCap ∧ oldSlot≠newSlot ∧
      (WordHashArena.get arena oldSlot).val=oldCap ∧ (WordHashArena.get arena newSlot).val=newCap

def Owned {width : Nat} (limit : Nat) (state : State width) : Prop :=
  WordHashArena.Valid limit state.arena ∧ 14*limit+7<2^width ∧ Claims state.arena state.layout

def singleState {width : Nat} (state : State width) : WordHashHeapPut.State width :=
  ⟨state.arena.memory,state.head,state.count⟩

def dualState {width : Nat} (state : State width) : WordHashHeapMigration.State width :=
  ⟨state.arena.memory,state.head,state.count,state.otherHead,state.otherCount⟩

def view {width : Nat} (limit : Nat) (state : State width) : WordHashResizeMode.Mode width :=
  match state.layout with
  | .single cap hash slot =>
    .single cap hash (WordHashHeapPut.view (WordHashArena.base limit slot) cap (singleState state))
  | .active oldCap newCap oldHash newHash oldSlot newSlot =>
    .active oldCap newCap oldHash newHash (WordHashHeapMigration.view
      (WordHashArena.base limit oldSlot) oldCap (WordHashArena.base limit newSlot) newCap (dualState state))

def normalize {width : Nat} (state : State width) : State width :=
  match state.layout with
  | .single _ _ _ => state
  | .active _ newCap _ newHash oldSlot newSlot =>
    if state.count.val=0 then
      {state with arena:=WordHashArena.release state.arena oldSlot,layout:=.single newCap newHash newSlot,head:=state.otherHead,count:=state.otherCount}
    else state

theorem release_memory {width : Nat} (arena : WordHashArena.State width) (slot : Bool) :
    (WordHashArena.release arena slot).memory=arena.memory := by cases slot <;> rfl

theorem normalize_view {width : Nat} (limit : Nat) (state : State width) :
    view limit (normalize state)=WordHashResizeMode.normalize (view limit state) := by
  rcases state with ⟨arena,layout,head,count,otherHead,otherCount⟩
  cases layout with
  | single cap hash slot => rfl
  | active oldCap newCap oldHash newHash oldSlot newSlot =>
    by_cases hz : count.val=0
    · simp only [normalize,view,WordHashResizeMode.normalize,singleState,dualState,WordHashHeapMigration.view,
        WordHashHeapMigration.oldState,WordHashHeapMigration.newState,WordHashHeapPut.view,WordHashHeapBank.project,
        ite_eq_left hz,release_memory]
    · simp only [normalize,view,WordHashResizeMode.normalize,dualState,WordHashHeapMigration.view,
        WordHashHeapMigration.oldState,WordHashHeapPut.view,WordHashHeapBank.project,ite_eq_right hz]

theorem other_slot (left right : Bool) (hne : left≠right) : (!right)=left := by
  cases left <;> cases right <;> first | rfl | exact False.elim (hne rfl)

theorem normalize_owned {width : Nat} (limit : Nat) (state : State width) (ho : Owned limit state) :
    Owned limit (normalize state) := by
  rcases state with ⟨arena,layout,head,count,otherHead,otherCount⟩
  cases layout with
  | single cap hash slot => exact ho
  | active oldCap newCap oldHash newHash oldSlot newSlot =>
    rcases ho with ⟨hv,hw,hc⟩
    change 0<oldCap ∧ 0<newCap ∧ oldSlot≠newSlot ∧ _ ∧ _ at hc
    by_cases hz : count.val=0
    · have hr:=WordHashArena.release_correct limit arena oldSlot hv
      simp only [normalize,ite_eq_left hz,Owned,Claims]
      refine ⟨hr.1,hw,hc.2.1,?_,?_⟩
      · rw [hr.2.2.1 newSlot (Ne.symm hc.2.2.1)];exact hc.2.2.2.2
      · rw [other_slot oldSlot newSlot hc.2.2.1];exact hr.2.1
    · simp only [normalize,ite_eq_right hz,Owned]
      exact ⟨hv,hw,hc⟩

theorem claimed_bound {width : Nat} (limit : Nat) (arena : WordHashArena.State width) (slot : Bool)
    (hv : WordHashArena.Valid limit arena) : (WordHashArena.get arena slot).val≤limit := by
  cases slot <;> exact (by rcases hv with ⟨hf,hs⟩;assumption)

theorem lane_separation (limit oldCap newCap : Nat) (oldSlot newSlot : Bool)
    (ho : oldCap≤limit) (hn : newCap≤limit) (hne : oldSlot≠newSlot) :
    WordHashArena.base limit oldSlot+7*oldCap≤WordHashArena.base limit newSlot ∨
      WordHashArena.base limit newSlot+7*newCap≤WordHashArena.base limit oldSlot := by
  cases oldSlot <;> cases newSlot <;>
    first | exact False.elim (hne rfl) | (simp [WordHashArena.base];omega)

def singleResult {width : Nat} (state : State width) (stored : WordHashHeapPut.State width) : State width :=
  {state with arena:={state.arena with memory:=stored.memory},head:=stored.headCount,count:=stored.liveCount}

def dualResult {width : Nat} (state : State width) (stored : WordHashHeapMigration.State width) : State width :=
  {state with arena:={state.arena with memory:=stored.memory},head:=stored.oldHead,count:=stored.oldCount,otherHead:=stored.newHead,otherCount:=stored.newCount}

theorem single_result_owned {width : Nat} (limit : Nat) (state : State width) (stored : WordHashHeapPut.State width)
    (ho : Owned limit state) : Owned limit (singleResult state stored) := by
  rcases ho with ⟨hv,hw,hc⟩
  refine ⟨hv,hw,?_⟩
  cases state.layout <;> exact hc

theorem dual_result_owned {width : Nat} (limit : Nat) (state : State width) (stored : WordHashHeapMigration.State width)
    (ho : Owned limit state) : Owned limit (dualResult state stored) := by
  rcases ho with ⟨hv,hw,hc⟩
  refine ⟨hv,hw,?_⟩
  cases state.layout <;> exact hc

end DynamicLexBFS.WordHashArenaMode
