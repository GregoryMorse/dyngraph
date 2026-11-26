module
public import SelfcoreLiteralWholeInitialPhysicalRecovery

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

theorem selfcore_literal_whole_roster_cast_ENTIRE_producer_and_original_embedding_exact
    (first second : List SelfcoreLiteralMLevel) (rosters : first=second)
    (state : SelfcoreNativeChainState (first.length+1))
    (code : SelfcoreLiteralNativeChainCode first state) (a : state.carrier) :
    let next := selfcoreNativeChainPartsCast (congrArg (fun r => r.length+1) rosters) state
    let shifted := (selfcoreLiteralWholeRosterCastLabels first second rosters state).forward code
    let labels := selfcoreNativeChainPartsCastBodyLabels (congrArg (fun r => r.length+1) rosters) state
    (⟨selfcoreLiteralNativeChainProduce second next shifted,
      selfcoreWholeChainOriginalEmbedding second next shifted (labels.forward a)⟩ :
      (out : SelfcoreNativeChainState 1) × out.carrier)=
    ⟨selfcoreLiteralNativeChainProduce first state code,selfcoreWholeChainOriginalEmbedding first state code a⟩ := by
  cases rosters
  rfl

theorem selfcore_literal_WHOLE_prefix_suffix_ENTIRE_producer_and_original_embedding_exact
    (front suffix : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState ((front++suffix).length+1))
    (code : SelfcoreLiteralNativeChainCode (front++suffix) state) (a : state.carrier) :
    let split := (selfcoreLiteralNativeWholePrefixSuffixLabels front suffix state).forward code
    (⟨selfcoreLiteralNativeChainProduce (front++suffix) state code,
      selfcoreWholeChainOriginalEmbedding (front++suffix) state code a⟩ :
      (out : SelfcoreNativeChainState 1) × out.carrier)=
    ⟨selfcoreLiteralNativeChainProduce suffix (selfcoreLiteralNativePrefixProduce front suffix state split.fst) split.snd,
      selfcoreWholeChainOriginalEmbedding suffix (selfcoreLiteralNativePrefixProduce front suffix state split.fst) split.snd
        (selfcoreLiteralNativePrefixOriginalEmbedding front suffix state split.fst a)⟩ := by
  induction front with
  | nil => rfl
  | cons head remaining ih =>
    exact ih (selfcoreLiteralNativeChainAdvance head (remaining++suffix) state code.fst) code.snd
      (selfcoreLiteralNativeChainOldEmbedding head (remaining++suffix) state code.fst a)

end ReducibleFlow.Formal

