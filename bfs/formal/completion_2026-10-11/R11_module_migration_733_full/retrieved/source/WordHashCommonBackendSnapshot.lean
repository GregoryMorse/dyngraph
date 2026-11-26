module
public import WordHashCommonBackendWrites

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendSnapshot
open WordHashLookupPacket (Word)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonLayout (width)
open WordHashCommonBackendMachine (State Field Program execute put)

structure Snapshot (cfg : WordHashCommonLayout.Layout) where
  memory : WordHashCommonRAM.Memory cfg
  extra : Field → Word (width cfg)
  base : Word (width cfg)
  mask : Word (width cfg)

def snapshot {dataWidth : Nat} (state : State dataWidth) : Snapshot (layout dataWidth budget) :=
  ⟨state.machine.core.memory,state.extra,state.machine.base,state.machine.mask⟩

theorem core_capture (dataWidth : Nat) (program : WordHashCommonMetadataMachine.Program (layout dataWidth budget))
    (destination : Field) (source : WordHashCommonPrimitive.Register) (state : State dataWidth) :
    snapshot (execute (.sequence (.core program) (.capture destination source)) state).1=
      ⟨(WordHashCommonMetadataMachine.execute program state.machine).1.core.memory,
        (put state destination ((WordHashCommonMetadataMachine.execute program state.machine).1.core.registers source)).extra,
        (WordHashCommonMetadataMachine.execute program state.machine).1.base,
        (WordHashCommonMetadataMachine.execute program state.machine).1.mask⟩ := by rfl

theorem snapshot_memory {dataWidth : Nat} {before after : State dataWidth} (same : snapshot after=snapshot before) :
    after.machine.core.memory=before.machine.core.memory := congrArg Snapshot.memory same

theorem snapshot_extra {dataWidth : Nat} {before after : State dataWidth} (same : snapshot after=snapshot before) :
    after.extra=before.extra := congrArg Snapshot.extra same

theorem snapshot_base {dataWidth : Nat} {before after : State dataWidth} (same : snapshot after=snapshot before) :
    after.machine.base=before.machine.base := congrArg Snapshot.base same

theorem snapshot_mask {dataWidth : Nat} {before after : State dataWidth} (same : snapshot after=snapshot before) :
    after.machine.mask=before.machine.mask := congrArg Snapshot.mask same

theorem transport_rep {dataWidth : Nat} {before after : State dataWidth} {reference : WordHashStackPrimitive.Machine dataWidth}
    (h : WordHashCommonBackendRepresentation.Rep dataWidth before reference) (same : snapshot after=snapshot before) :
    WordHashCommonBackendRepresentation.Rep dataWidth after reference :=
  WordHashCommonBackendWrites.transport_rep h (snapshot_memory same) (snapshot_extra same)

theorem transport_cache {dataWidth : Nat} {before after : State dataWidth}
    (h : WordHashCommonBackendRepresentation.Cache dataWidth before) (same : snapshot after=snapshot before) :
    WordHashCommonBackendRepresentation.Cache dataWidth after :=
  WordHashCommonBackendWrites.cache_memory before after h (snapshot_base same) (snapshot_mask same) (snapshot_memory same)

theorem private_cache {dataWidth : Nat} (before after : State dataWidth)
    (h : WordHashCommonBackendRepresentation.Cache dataWidth before) (destination : Field)
    (value : Word (width (layout dataWidth budget)))
    (same : snapshot after=snapshot (put before destination value)) :
    WordHashCommonBackendRepresentation.Cache dataWidth after :=
  WordHashCommonBackendWrites.cache_memory before after h
    (congrArg Snapshot.base same) (congrArg Snapshot.mask same) (congrArg Snapshot.memory same)

end DynamicLexBFS.WordHashCommonBackendSnapshot
