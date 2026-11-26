module
public import WordHashBankFootprint

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashUnlinkMachine
open WordHashLookupPacket
open WordHashPhysicalStack (State)
open WordHashInteriorLookup (fuel)

def kernel {width : Nat} (base : Nat) (code : WordHashBankFootprint.Kernel) (state : State width) : State width :=
  WordHashPhysicalStack.execute base (.wordCode (WordHashBankFootprint.code code)) state

theorem kernel_fuel {width : Nat} (base : Nat) (code : WordHashBankFootprint.Kernel) (state : State width) :
    fuel (kernel base code state).store=fuel state.store := by
  rw [kernel,WordHashPhysicalStack.execute_eq_direct]
  apply WordHashInteriorStore.other_registers (WordHashBankFootprint.code code) state.store (.argument .initialized)
  intro reg he;cases he

theorem kernel_sp {width : Nat} (base : Nat) (code : WordHashBankFootprint.Kernel) (state : State width) :
    (kernel base code state).sp=state.sp := by
  simp only [kernel,WordHashPhysicalStack.execute_eq_direct,WordHashPhysicalStack.directExecute]

def continueLoaded {width : Nat} (base : Nat) (state : State width) : State width :=
  WordHashPhysicalStack.execute base .decrementFuel
    (kernel base .unlinkMove (WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.pushCode state))

theorem continue_sp {width : Nat} (base : Nat) (state : State width) :
    (continueLoaded base state).sp=(WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.pushCode state).sp := by
  simp only [continueLoaded,WordHashPhysicalStack.execute_eq_direct,WordHashPhysicalStack.directExecute,kernel_sp]

theorem continue_fuel {width : Nat} (base : Nat) (state : State width) :
    fuel (continueLoaded base state).store=word width ((fuel state.store).val-1) := by
  rw [continueLoaded,WordHashPhysicalStack.execute_eq_direct]
  change word width ((fuel (kernel base .unlinkMove (WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.pushCode state)).store).val-1)=_
  rw [kernel_fuel]
  simp only [WordHashPhysicalStack.run,WordHashInteriorUnlinkCost.pushCode,WordHashPhysicalStack.execute_eq_direct,WordHashPhysicalStack.directExecute]
  rfl

def resume {width : Nat} (base : Nat) (state : State width) : State width :=
  let popped:=WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.popCode state
  if (popped.store.registers (.packet false .cursor)).val=popped.saved.next.val then
    WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.backCode popped
  else kernel base .unlinkWrite (WordHashPhysicalStack.run base WordHashInteriorUnlinkCost.restoreCode popped)

inductive Decision (width : Nat) where
  | halt (state : State width)
  | more (state : State width)

def advance {width : Nat} (base : Nat) (state : State width) : Decision width :=
  if (fuel state.store).val=0 then .halt state else
    if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isNull state.store then .halt state else
      let loaded:=kernel base .recordLoad state
      if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMissing loaded.store then .halt loaded else
        if WordHashInteriorStore.test WordHashWordUnlinkBlocks.isMatch loaded.store then .halt (kernel base .unlinkClear loaded) else
          .more (continueLoaded base loaded)

theorem more_fuel {width : Nat} (base : Nat) (state next : State width) (h : advance base state=.more next) :
    (fuel next.store).val+1=(fuel state.store).val := by
  unfold advance at h
  split at h
  · cases h
  · rename_i hz
    split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          rw [continue_fuel,kernel_fuel,word_value width _ (by have hf:=(fuel state.store).isLt;omega)]
          omega

theorem halt_fuel {width : Nat} (base : Nat) (state next : State width) (h : advance base state=.halt next) :
    fuel next.store=fuel state.store := by
  unfold advance at h
  split at h
  · cases h;rfl
  · split at h
    · cases h;rfl
    · dsimp only at h
      split at h
      · cases h;exact kernel_fuel base .recordLoad state
      · split at h
        · cases h;rw [kernel_fuel,kernel_fuel]
        · cases h

-- Proof-only recursive specification of the old call/return order.
def reference {width : Nat} (base : Nat) (state : State width) : State width :=
  match _h : advance base state with
  | .halt result => result
  | .more next => resume base (reference base next)
termination_by (fuel state.store).val
decreasing_by have hd:=more_fuel base state next _h;omega

-- Every recursive call below is a tail transition. Pending data stay in the
-- existing four-word shared-RAM frames; depth is one finite control word.
def descend {width : Nat} (base : Nat) (depth : Word width) (state : State width) : State width × Word width :=
  match _h : advance base state with
  | .halt result => (result,depth)
  | .more next => descend base (word width (depth.val+1)) next
termination_by (fuel state.store).val
decreasing_by have hd:=more_fuel base state next _h;omega

def unwind {width : Nat} (base : Nat) (depth : Word width) (state : State width) : State width :=
  if hz : depth.val=0 then state else
    unwind base (word width (depth.val-1)) (resume base state)
termination_by depth.val
decreasing_by
  rw [word_value width _ (by have hd:=depth.isLt;omega)]
  omega

theorem unwind_succ {width : Nat} (base : Nat) (depth : Word width) (state : State width) (h : depth.val+1<2^width) :
    unwind base (word width (depth.val+1)) state=unwind base depth (resume base state) := by
  rw [unwind,word_value width _ h,dite_eq_right (by omega)]
  have he : word width (depth.val+1-1)=depth := by
    apply Fin.ext
    rw [word_value width _ (by have hd:=depth.isLt;omega)]
    omega
  rw [he]

theorem descend_correct {width : Nat} (base : Nat) (depth : Word width) (state : State width)
    (h : depth.val+(fuel state.store).val<2^width) :
    unwind base (descend base depth state).2 (descend base depth state).1=unwind base depth (reference base state) := by
  generalize hn : (fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing state depth with
  | ind n ih =>
    subst n
    rw [descend,reference]
    cases ha : advance base state with
    | halt result => rfl
    | more next =>
      have hd:=more_fuel base state next ha
      have hi : depth.val+1<2^width := by omega
      have hs : (word width (depth.val+1)).val+(fuel next.store).val<2^width := by
        rw [word_value width _ hi];omega
      have ht:=ih _ (by omega) (word width (depth.val+1)) next hs rfl
      change unwind base (descend base (word width (depth.val+1)) next).2
        (descend base (word width (depth.val+1)) next).1=unwind base depth (resume base (reference base next))
      rw [ht,unwind_succ base depth _ hi]

theorem descend_conservation {width : Nat} (base : Nat) (depth : Word width) (state : State width)
    (h : depth.val+(fuel state.store).val<2^width) :
    (descend base depth state).2.val+(fuel (descend base depth state).1.store).val=depth.val+(fuel state.store).val := by
  generalize hn : (fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing state depth with
  | ind n ih =>
    subst n
    rw [descend]
    cases ha : advance base state with
    | halt result =>
      change depth.val+(fuel result.store).val=depth.val+(fuel state.store).val
      rw [halt_fuel base state result ha]
    | more next =>
      have hd:=more_fuel base state next ha
      have hi : depth.val+1<2^width := by omega
      have hs : (word width (depth.val+1)).val+(fuel next.store).val<2^width := by
        rw [word_value width _ hi];omega
      have ht:=ih _ (by omega) (word width (depth.val+1)) next hs rfl
      change (descend base (word width (depth.val+1)) next).2.val+
        (fuel (descend base (word width (depth.val+1)) next).1.store).val=depth.val+(fuel state.store).val
      rw [ht,word_value width _ hi];omega

def run {width : Nat} (base : Nat) (state : State width) : State width :=
  let terminal:=descend base (word width 0) state
  unwind base terminal.2 terminal.1

theorem run_eq_reference {width : Nat} (base : Nat) (state : State width) : run base state=reference base state := by
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h:=descend_correct base (word width 0) state (by rw [h0,Nat.zero_add];exact (fuel state.store).isLt)
  unfold run
  rw [h,unwind,dite_eq_left h0]

theorem depth_bound {width : Nat} (base : Nat) (state : State width) :
    (descend base (word width 0) state).2.val≤(fuel state.store).val := by
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have h:=descend_conservation base (word width 0) state (by rw [h0,Nat.zero_add];exact (fuel state.store).isLt)
  rw [h0] at h;omega

-- Counts visits to the executed advance decision, including the terminal one.
-- Kernel bodies and static expression costs are deliberately not charged here.
def visits {width : Nat} (base : Nat) (state : State width) : Nat :=
  match _h : advance base state with
  | .halt _ => 1
  | .more next => 1+visits base next
termination_by (fuel state.store).val
decreasing_by have hd:=more_fuel base state next _h;omega

theorem depth_visits {width : Nat} (base : Nat) (depth : Word width) (state : State width)
    (h : depth.val+(fuel state.store).val<2^width) :
    (descend base depth state).2.val+1=depth.val+visits base state := by
  generalize hn : (fuel state.store).val=n
  induction n using Nat.strongRecOn generalizing state depth with
  | ind n ih =>
    subst n
    rw [descend,visits]
    cases ha : advance base state with
    | halt result => rfl
    | more next =>
      have hd:=more_fuel base state next ha
      have hi : depth.val+1<2^width := by omega
      have hs : (word width (depth.val+1)).val+(fuel next.store).val<2^width := by
        rw [word_value width _ hi];omega
      have ht:=ih _ (by omega) (word width (depth.val+1)) next hs rfl
      change (descend base (word width (depth.val+1)) next).2.val+1=depth.val+(1+visits base next)
      rw [ht,word_value width _ hi];omega

theorem visits_bound {width : Nat} (base : Nat) (state : State width) : visits base state≤(fuel state.store).val+1 := by
  have h0:=word_value width 0 (Nat.two_pow_pos width)
  have hv:=depth_visits base (word width 0) state (by rw [h0,Nat.zero_add];exact (fuel state.store).isLt)
  have hd:=depth_bound base state
  rw [h0] at hv;omega

end DynamicLexBFS.WordHashUnlinkMachine
