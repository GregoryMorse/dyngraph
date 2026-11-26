module
public import WordHashCommonBackendUnlinkUnwind

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendUnlink
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendUnlinkControl (Live Ready)
open WordHashCommonBackendDepth (Rep)

attribute [local irreducible] WordHashCommonBackendUnlinkDescent.factor WordHashCommonBackendUnlinkUnwind.factor

def initialProgram (dataWidth : Nat) : WordHashCommonBackendDepth.Program dataWidth :=
  .sequence (.core (WordHashCommonBackendActions.atom dataWidth (.literal .x (word (width (layout dataWidth budget)) 0)))) (.capture .x)

theorem initial_snapshot (dataWidth : Nat) (state : WordHashCommonBackendDepth.State dataWidth) :
    WordHashCommonBackendSnapshot.snapshot (WordHashCommonBackendDepth.execute (initialProgram dataWidth) state).1.backend=
      WordHashCommonBackendSnapshot.snapshot state.backend := rfl

theorem initial_depth (dataWidth : Nat) (state : WordHashCommonBackendDepth.State dataWidth) :
    (WordHashCommonBackendDepth.execute (initialProgram dataWidth) state).1.depth=
      WordHashCommonRAM.data (layout dataWidth budget) (word dataWidth 0) := by
  change word (width (layout dataWidth budget)) 0=WordHashCommonRAM.data (layout dataWidth budget) (word dataWidth 0)
  apply Fin.ext
  change (word (width (layout dataWidth budget)) 0).val=(word dataWidth 0).val
  rw [WordHashCommonCode.small_value (layout dataWidth budget) 0 (by decide),
    WordHashLookupPacket.word_value _ _ (Nat.two_pow_pos _)]

def initial (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth × Nat :=
  let next:=WordHashCommonBackendDepth.execute (initialProgram dataWidth) state.val
  let valid : Ready dataWidth next.1 := by
    obtain ⟨cache,physical,depth,hr⟩:=state.property
    have hs:=initial_snapshot dataWidth state.val
    exact ⟨WordHashCommonBackendSnapshot.transport_cache cache hs,physical,word dataWidth 0,
      ⟨WordHashCommonBackendCore.snapshot_core physical hr.1 hs,initial_depth dataWidth state.val⟩⟩
  (⟨next.1,valid⟩,next.2)

theorem initial_refines (dataWidth : Nat) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth) (h : Rep dataWidth state.val physical depth) :
    Rep dataWidth (initial dataWidth state).1.val physical (word dataWidth 0) :=
  ⟨WordHashCommonBackendCore.snapshot_core physical h.1 (initial_snapshot dataWidth state.val),initial_depth dataWidth state.val⟩

theorem initial_count (dataWidth : Nat) (state : Live dataWidth) : (initial dataWidth state).2=2 := rfl

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth :=
  WordHashCommonBackendUnlinkUnwind.run dataWidth base
    (WordHashCommonBackendUnlinkDescent.run dataWidth base (initial dataWidth state).1)

def profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth × Nat :=
  let started:=initial dataWidth state
  let descended:=WordHashCommonBackendUnlinkDescent.profile dataWidth base started.1
  let returned:=WordHashCommonBackendUnlinkUnwind.profile dataWidth base descended.1
  (returned.1,started.2+descended.2+returned.2)

theorem run_eq_profile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    run dataWidth base state=(profile dataWidth base state).1 := by
  rw [run,WordHashCommonBackendUnlinkDescent.run_eq_profile,WordHashCommonBackendUnlinkUnwind.run_eq_profile]
  rfl

theorem run_refines (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth) (h : Rep dataWidth state.val physical depth) :
    Rep dataWidth (run dataWidth base state).val (WordHashPhysicalLoops.unlink base.val physical) (word dataWidth 0) := by
  have hi:=initial_refines dataWidth state physical depth h
  have hd:=WordHashCommonBackendUnlinkDescent.run_refines dataWidth base (initial dataWidth state).1 physical (word dataWidth 0) hi
  exact WordHashCommonBackendUnlinkUnwind.run_refines dataWidth base _ _ _ hd

def factor : Nat := WordHashCommonBackendUnlinkDescent.factor+WordHashCommonBackendUnlinkUnwind.factor

theorem profile_bound (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (physical : WordHashPhysicalStack.State dataWidth) (depth : Word dataWidth) (h : Rep dataWidth state.val physical depth) :
    (profile dataWidth base state).2≤factor*WordHashUnlinkMachine.visits base.val physical+2 := by
  let started:=initial dataWidth state
  let descended:=WordHashCommonBackendUnlinkDescent.profile dataWidth base started.1
  let reference:=WordHashUnlinkMachine.descend base.val (word dataWidth 0) physical
  have hi:=initial_refines dataWidth state physical depth h
  have hd:=WordHashCommonBackendUnlinkDescent.run_refines dataWidth base started.1 physical (word dataWidth 0) hi
  rw [WordHashCommonBackendUnlinkDescent.run_eq_profile] at hd
  have hc:=WordHashCommonBackendUnlinkDescent.profile_bound dataWidth base started.1 physical (word dataWidth 0) hi
  have hu:=WordHashCommonBackendUnlinkUnwind.profile_bound dataWidth base descended.1 reference.1 reference.2 hd
  have zero : (word dataWidth 0).val=0 := WordHashLookupPacket.word_value _ _ (Nat.two_pow_pos _)
  have hv:=WordHashUnlinkMachine.depth_visits base.val (word dataWidth 0) physical
    (by rw [zero,Nat.zero_add];exact (WordHashInteriorLookup.fuel physical.store).isLt)
  rw [zero,Nat.zero_add] at hv
  change reference.2.val+1=WordHashUnlinkMachine.visits base.val physical at hv
  rw [hv] at hu
  have hs:=initial_count dataWidth state
  change started.2=2 at hs
  change descended.2≤WordHashCommonBackendUnlinkDescent.factor*WordHashUnlinkMachine.visits base.val physical at hc
  change started.2+descended.2+(WordHashCommonBackendUnlinkUnwind.profile dataWidth base descended.1).2≤_
  rw [factor,Nat.add_mul]
  omega

end DynamicLexBFS.WordHashCommonBackendUnlink
