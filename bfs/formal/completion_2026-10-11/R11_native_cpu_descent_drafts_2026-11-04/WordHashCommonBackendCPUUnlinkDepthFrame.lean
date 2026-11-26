module
public import WordHashCommonBackendCPUDepthInitialize

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUUnlinkDepthFrame
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendCPUUnlinkLeaves (Stable)
open WordHashCommonBackendCPUDepthFields (project Typed)

theorem depth (dataWidth : Nat) (before following : State dataWidth) (stable : Stable dataWidth before following) :
    (project dataWidth following).depth=(project dataWidth before).depth :=
  congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd stable))

theorem frame (dataWidth : Nat) (before following : State dataWidth) (stable : Stable dataWidth before following) :
    WordHashCommonBackendCPUDepthFields.frame dataWidth following=WordHashCommonBackendCPUDepthFields.frame dataWidth before := by
  have drop {A B C D E : Type} {first second : A × B × C × D × E} (same : first=second) :
      (first.1,first.2.1,first.2.2.2.1,first.2.2.2.2)=(second.1,second.2.1,second.2.2.2.1,second.2.2.2.2) := by cases same;rfl
  exact drop stable

theorem typed (dataWidth : Nat) (before following : WordHashCommonMetadataMachine.State (layout dataWidth budget))
    (oldView newView : State dataWidth) (value : WordHashLookupPacket.Word dataWidth)
    (oldBank : Rep dataWidth before.core.memory oldView) (newBank : Rep dataWidth following.core.memory newView)
    (stable : Stable dataWidth oldView newView) (initial : Typed dataWidth before value) : Typed dataWidth following value := by
  apply (WordHashCommonBackendCPUDepthFields.typed_iff dataWidth _ _ _ newBank).2
  rw [depth dataWidth oldView newView stable]
  exact (WordHashCommonBackendCPUDepthFields.typed_iff dataWidth _ _ _ oldBank).1 initial

end DynamicLexBFS.WordHashCommonBackendCPUUnlinkDepthFrame
