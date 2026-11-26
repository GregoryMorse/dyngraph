module
public import PaperRawEntryRegistration
public import PaperRawEntryProbe
public import PaperRawEntryEdit

@[expose] public section

set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

/-! A proof view of the exact post-registration subexpression of the frozen
raw API algorithm. arc_decompose equates values and all charged work; this
is not an alternative cheaper procedure or a new completion requirement. -/
namespace DynamicLexBFS.PaperRawDispatch
open History Completion PaperVerifierMeter PaperBankProgram PaperRawEntryFacts

attribute [local irreducible] PaperRawEntryProgram.registrations PaperRawEntryProgram.probe
attribute [local irreducible] PaperRawEntryProgram.edit PaperCacheJoinMean.execute
attribute [local irreducible] PaperActiveCache.ascend PaperActiveCache.descend PaperActiveCache.normalize
attribute [local irreducible] CircularRawUpdate.update

def execute {width : Nat} (bits : Nat) (ins : Bool) (r x y : Nat)
    (seed : PaperAffineHash.Seed width) (old : PaperRawEntryProgram.State) : Result PaperRawEntryProgram.State :=
  let guard := PaperRawEntryProgram.probe bits ins x y seed old.core.fields
  let ready := {old with core := {old.core with fields := guard.value.2}}
  if guard.value.1 then
    let edited := PaperRawEntryProgram.edit bits ins x y seed ready.core.fields
    ⟨{ready with core := {ready.core with fields := edited.value}},units guard+units edited+256,0⟩
  else
    let changed := PaperCacheJoinMean.execute bits ins r x y ready.tip ready.core.count ready.registered
      ready.core.nextNode ready.core.nextSlot ready.core.links ready.core.rank ready.boundaries seed ready.core.fields
    ⟨⟨changed.value.body.core,changed.value.body.boundaries,ready.registered,changed.value.tip⟩,
      units guard+units changed+256,0⟩

theorem arc_decompose {width : Nat} (bits : Nat) (ins : Bool) (r x y : Nat)
    (seed : PaperAffineHash.Seed width) (old : PaperRawEntryProgram.State) :
    let added := PaperRawEntryProgram.registrations bits (if ins then [x,y] else []) seed old
    let call := execute bits ins r x y seed added.value
    PaperRawEntryProgram.arc bits ins r x y seed old=⟨call.value,units added+units call,0⟩ := by
  by_cases idle : (PaperRawEntryProgram.probe bits ins x y seed
      (PaperRawEntryProgram.registrations bits (if ins then [x,y] else []) seed old).value.core.fields).value.1=true
  · simp only [PaperRawEntryProgram.arc,execute,ite_eq_left idle,units,Nat.add_assoc,Nat.add_zero]
  · simp only [PaperRawEntryProgram.arc,execute,ite_eq_right idle,units,Nat.add_assoc,Nat.add_zero]

theorem active_source (ins : Bool) (E : Nat → Nat → Bool) (r x y : Nat) (V order pre post : List Nat)
    (source : PaperStoredRegistration.State Nat) (graph : PaperGraphIndex.State Nat)
    (hm : PaperStoredRegistration.Model E r V order source)
    (hseg : PaperStoredRegistration.Model E r V (pre++x::post) source) :
    let hs := CircularCore.supported E r V (pre++x::post) source.base.base hseg.1.core
    let stages := PaperCacheJoinSource.context source.base.base source.base.bounds hs ins r x y source.tip graph
    let edited := (PaperGraphIndex.edit ins graph x y).value
    (PaperEntryProgram.active ins E r x y V order source hm
      (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)).value.2.1=stages.state := by
  let edited := (PaperGraphIndex.edit ins graph x y).value
  have core := (PaperActiveGraph.core_refines source.base
    (PaperLexCore.model_supported E r V order source.base hm.1) ins x y r
    (PaperFirstHitPass.neighbors edited.outgoing) (PaperFirstHitPass.neighbors edited.incoming)).1
  dsimp only [PaperEntryProgram.active,PaperActiveGraph.update,PaperOuterModel.lift]
  rw [core]
  simp only [PaperActiveCache.normalize_refines,PaperCacheJoinSource.context,PaperCacheJoinState.raw] <;> rfl

theorem position_room (pre post : List Nat) (x : Nat) (source : PaperStoredRegistration.State Nat)
    (hm : GlobalOrder.Model source.base.base.base.core.globalOrder (pre++x::post)) :
    (pre++x::post).take ((source.base.base.base.core.globalOrder.position x).getD 0)=pre++[x] := by
  rw [GlobalOrder.pivot_position source.base.base.base.core.globalOrder pre post x hm]
  exact PaperEntryProgram.take_prefix pre x post

end DynamicLexBFS.PaperRawDispatch
