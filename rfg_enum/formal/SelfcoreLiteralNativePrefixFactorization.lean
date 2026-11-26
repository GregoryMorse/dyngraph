module
public import SelfcoreLiteralSuffixScheduleTransport

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

noncomputable def SelfcoreLiteralNativePrefixCode :
    (front suffix : List SelfcoreLiteralMLevel) → SelfcoreNativeChainState ((front++suffix).length+1) → Type
  | [],_suffix,_state => Unit
  | level::remaining,suffix,state =>
    (choice : selfcoreLiteralNativeChainChoice level (remaining++suffix) state) ×
      SelfcoreLiteralNativePrefixCode remaining suffix
        (selfcoreLiteralNativeChainAdvance level (remaining++suffix) state choice)
termination_by structural front => front

noncomputable def selfcoreLiteralNativePrefixProduce :
    (front suffix : List SelfcoreLiteralMLevel) →
    (state : SelfcoreNativeChainState ((front++suffix).length+1)) →
    SelfcoreLiteralNativePrefixCode front suffix state → SelfcoreNativeChainState (suffix.length+1)
  | [],_suffix,state,_code => state
  | level::remaining,suffix,state,code =>
    selfcoreLiteralNativePrefixProduce remaining suffix
      (selfcoreLiteralNativeChainAdvance level (remaining++suffix) state code.fst) code.snd
termination_by structural front => front

noncomputable def selfcoreLiteralNativeWholePrefixSuffixLabels :
    (front suffix : List SelfcoreLiteralMLevel) → (state : SelfcoreNativeChainState ((front++suffix).length+1)) →
    LabelIso (SelfcoreLiteralNativeChainCode (front++suffix) state)
      ((code : SelfcoreLiteralNativePrefixCode front suffix state) ×
        SelfcoreLiteralNativeChainCode suffix (selfcoreLiteralNativePrefixProduce front suffix state code))
  | [],suffix,state => {
    forward := fun code => ⟨(),code⟩
    backward := fun code => code.snd
    left_inverse := fun _ => rfl
    right_inverse := by rintro ⟨code,tail⟩; cases code; rfl }
  | level::remaining,suffix,state => by
    let recursive := fun choice : selfcoreLiteralNativeChainChoice level (remaining++suffix) state =>
      selfcoreLiteralNativeWholePrefixSuffixLabels remaining suffix
        (selfcoreLiteralNativeChainAdvance level (remaining++suffix) state choice)
    exact {
      forward := fun code =>
        let split := (recursive code.fst).forward code.snd
        ⟨⟨code.fst,split.fst⟩,split.snd⟩
      backward := fun code =>
        ⟨code.fst.fst,(recursive code.fst.fst).backward ⟨code.fst.snd,code.snd⟩⟩
      left_inverse := by
        rintro ⟨choice,tail⟩
        exact congrArg (fun t => (⟨choice,t⟩ : SelfcoreLiteralNativeChainCode ((level::remaining)++suffix) state))
          ((recursive choice).left_inverse tail)
      right_inverse := by
        rintro ⟨⟨choice,prefixCode⟩,tail⟩
        exact congrArg (fun code : (code : SelfcoreLiteralNativePrefixCode remaining suffix
            (selfcoreLiteralNativeChainAdvance level (remaining++suffix) state choice)) ×
            SelfcoreLiteralNativeChainCode suffix
              (selfcoreLiteralNativePrefixProduce remaining suffix
                (selfcoreLiteralNativeChainAdvance level (remaining++suffix) state choice) code) =>
          (⟨⟨choice,code.fst⟩,code.snd⟩ :
            (code : SelfcoreLiteralNativePrefixCode (level::remaining) suffix state) ×
              SelfcoreLiteralNativeChainCode suffix (selfcoreLiteralNativePrefixProduce (level::remaining) suffix state code)))
          ((recursive choice).right_inverse ⟨prefixCode,tail⟩) }
termination_by structural front => front

theorem selfcore_literal_WHOLE_prefix_suffix_actual_producer_exact
    (front suffix : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState ((front++suffix).length+1))
    (code : SelfcoreLiteralNativeChainCode (front++suffix) state) :
    let split := (selfcoreLiteralNativeWholePrefixSuffixLabels front suffix state).forward code
    selfcoreLiteralNativeChainProduce (front++suffix) state code=
      selfcoreLiteralNativeChainProduce suffix
        (selfcoreLiteralNativePrefixProduce front suffix state split.fst) split.snd := by
  induction front with
  | nil => rfl
  | cons level remaining ih =>
    exact ih
      (selfcoreLiteralNativeChainAdvance level (remaining++suffix) state code.fst) code.snd

end ReducibleFlow.Formal

