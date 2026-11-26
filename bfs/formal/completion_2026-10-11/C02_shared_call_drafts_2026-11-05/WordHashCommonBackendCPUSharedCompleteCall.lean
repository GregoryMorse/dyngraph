module
public import WordHashCommonBackendCPUCompleteCall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUSharedCompleteCall
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)

-- C02.2e/f: keep the single complete-step result while extracting its frame.
def run (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (state : Live dataWidth)
    (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Live dataWidth × (Frame dataWidth × Bool) :=
  let stepped:=WordHashCommonBackendCPUCompleteStep.run dataWidth base limit frame scratch edit raw state valid hword
  let copied:=WordHashCommonBackendCPUFrameRead.run dataWidth stepped.1
    (WordHashCommonBackendCPUCompleteStep.valid_after dataWidth base limit frame scratch edit raw state valid hword)
  (copied.1,(copied.2,stepped.2))

theorem run_eq (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (state : Live dataWidth)
    (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    run dataWidth base limit frame scratch edit raw state valid hword=
      WordHashCommonBackendCPUCompleteCall.run dataWidth base limit frame scratch edit raw state valid hword := by
  rfl

theorem valid_after (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (state : Live dataWidth)
    (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base limit frame scratch edit raw state valid hword).1 := by
  rw [run_eq]
  exact WordHashCommonBackendCPUCompleteCall.valid_after dataWidth base limit frame scratch edit raw state valid hword

end DynamicLexBFS.WordHashCommonBackendCPUSharedCompleteCall
