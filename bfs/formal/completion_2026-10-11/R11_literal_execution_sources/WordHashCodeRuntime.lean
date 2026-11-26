import WordHashCodeInvoke
import WordHashCompiledCatalog
set_option autoImplicit false
namespace DynamicLexBFS.WordHashCodeRuntime
open WordHashLookupPacket (Word)
open WordHashCompiledBody (State)
open WordHashCodeInvoke (invoke prepare invoke_correct invoke_cost)

theorem kernel_correct_cost {width : Nat} (entry : WordHashBankFootprint.Kernel)
    (state : State width WordHashCompiledCatalog.scratch)
    (fits : WordHashCodeCompile.size (WordHashCompiledCatalog.program width entry)<2^width) :
    (invoke (prepare (WordHashCompiledCatalog.program width entry)) state).1.core.store=WordHashInteriorStore.run (WordHashBankFootprint.code entry) state.store ∧
      (invoke (prepare (WordHashCompiledCatalog.program width entry)) state).2≤64*(WordHashInteriorStore.charged (WordHashBankFootprint.code entry) state.store).2+1 := by
  have he:=invoke_correct (WordHashCompiledCatalog.program width entry) state fits
  have hc:=invoke_cost (WordHashCompiledCatalog.program width entry) state fits
  rw [WordHashCompiledCatalog.kernel_selected] at hc
  have hs:=WordHashCompiledBody.compile_correct (WordHashInteriorLanguage.program (WordHashBankFootprint.code entry)) state
    (by have hh:=WordHashCompiledCatalog.kernel_need entry;omega)
  exact ⟨(congrArg (fun result=>result.core.store) he).trans hs,hc⟩

end DynamicLexBFS.WordHashCodeRuntime
