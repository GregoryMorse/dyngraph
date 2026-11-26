module
public import SelfcoreLiteralReverseChildPhysicalCoordinates

@[expose] public section

namespace ReducibleFlow.Formal
open Classical
universe u

noncomputable def selfcoreNativeChainPartsCastBodyLabels {first second : Nat} (sizes : first=second)
    (state : SelfcoreNativeChainState first) :
    LabelIso state.carrier (selfcoreNativeChainPartsCast sizes state).carrier := by
  cases sizes
  exact ⟨id,id,fun _ => rfl,fun _ => rfl⟩

noncomputable def selfcoreLiteralNativePrefixOriginalEmbedding :
    (front suffix : List SelfcoreLiteralMLevel) →
    (state : SelfcoreNativeChainState ((front++suffix).length+1)) →
    (code : SelfcoreLiteralNativePrefixCode front suffix state) → state.carrier →
      (selfcoreLiteralNativePrefixProduce front suffix state code).carrier
  | [],_suffix,_state,_code,a => a
  | head::remaining,suffix,state,code,a =>
    selfcoreLiteralNativePrefixOriginalEmbedding remaining suffix
      (selfcoreLiteralNativeChainAdvance head (remaining++suffix) state code.fst) code.snd
      (selfcoreLiteralNativeChainOldEmbedding head (remaining++suffix) state code.fst a)
termination_by structural front => front

theorem selfcore_literal_advance_roster_sigma_ALL_embedded_evaluation
    (level : SelfcoreLiteralMLevel) (first second : List SelfcoreLiteralMLevel) (rosters : first=second)
    (state : SelfcoreNativeChainState (first.length+2))
    (family : SelfcoreNativeChainState (second.length+1) → Type) {Output : Type u}
    (evaluate : ∀ childState,family childState → childState.carrier → Output)
    (code : (choice : selfcoreLiteralNativeChainChoice level first state) ×
      family (selfcoreNativeChainPartsCast (congrArg (fun r => r.length+1) rosters)
        (selfcoreLiteralNativeChainAdvance level first state choice))) (a : state.carrier) :
    let shifted := (selfcoreLiteralAdvanceRosterSigmaLabels level first second rosters state family).forward code
    evaluate (selfcoreLiteralNativeChainAdvance level second
      (selfcoreNativeChainPartsCast (congrArg (fun r => r.length+2) rosters) state) shifted.fst) shifted.snd
      (selfcoreLiteralNativeChainOldEmbedding level second
        (selfcoreNativeChainPartsCast (congrArg (fun r => r.length+2) rosters) state) shifted.fst
        ((selfcoreNativeChainPartsCastBodyLabels (congrArg (fun r => r.length+2) rosters) state).forward a))=
    evaluate (selfcoreNativeChainPartsCast (congrArg (fun r => r.length+1) rosters)
      (selfcoreLiteralNativeChainAdvance level first state code.fst)) code.snd
      ((selfcoreNativeChainPartsCastBodyLabels (congrArg (fun r => r.length+1) rosters)
        (selfcoreLiteralNativeChainAdvance level first state code.fst)).forward
        (selfcoreLiteralNativeChainOldEmbedding level first state code.fst a)) := by
  cases rosters
  rfl

theorem selfcore_literal_prefix_append_ENTIRE_producer_and_original_embedding_exact
    (front middle suffix : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (((front++middle)++suffix).length+1))
    (code : SelfcoreLiteralNativePrefixCode (front++middle) suffix state) (a : state.carrier) :
    let split := (selfcoreLiteralPrefixAppendLabels front middle suffix state).forward code
    let next := selfcoreLiteralPrefixAppendState front middle suffix state
    let labels := selfcoreNativeChainPartsCastBodyLabels
      (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_assoc front middle suffix)) state
    (⟨selfcoreLiteralNativePrefixProduce (front++middle) suffix state code,
      selfcoreLiteralNativePrefixOriginalEmbedding (front++middle) suffix state code a⟩ :
      (out : SelfcoreNativeChainState (suffix.length+1)) × out.carrier)=
    ⟨selfcoreLiteralNativePrefixProduce middle suffix
      (selfcoreLiteralNativePrefixProduce front (middle++suffix) next split.fst) split.snd,
      selfcoreLiteralNativePrefixOriginalEmbedding middle suffix
        (selfcoreLiteralNativePrefixProduce front (middle++suffix) next split.fst) split.snd
        (selfcoreLiteralNativePrefixOriginalEmbedding front (middle++suffix) next split.fst (labels.forward a))⟩ := by
  induction front with
  | nil => rfl
  | cons head remaining ih =>
    let oldRoster := (remaining++middle)++suffix
    let newRoster := remaining++(middle++suffix)
    let same := List.append_assoc remaining middle suffix
    let child := selfcoreLiteralNativeChainAdvance head oldRoster state code.fst
    let split := (selfcoreLiteralPrefixAppendLabels remaining middle suffix child).forward code.snd
    let family := fun childState : SelfcoreNativeChainState (newRoster.length+1) =>
      (frontCode : SelfcoreLiteralNativePrefixCode remaining (middle++suffix) childState) ×
        SelfcoreLiteralNativePrefixCode middle suffix
          (selfcoreLiteralNativePrefixProduce remaining (middle++suffix) childState frontCode)
    let evaluate := fun childState (tail : family childState) (v : childState.carrier) =>
      (⟨selfcoreLiteralNativePrefixProduce middle suffix
          (selfcoreLiteralNativePrefixProduce remaining (middle++suffix) childState tail.fst) tail.snd,
        selfcoreLiteralNativePrefixOriginalEmbedding middle suffix
          (selfcoreLiteralNativePrefixProduce remaining (middle++suffix) childState tail.fst) tail.snd
          (selfcoreLiteralNativePrefixOriginalEmbedding remaining (middle++suffix) childState tail.fst v)⟩ :
        (out : SelfcoreNativeChainState (suffix.length+1)) × out.carrier)
    have transport := selfcore_literal_advance_roster_sigma_ALL_embedded_evaluation head oldRoster newRoster same state
      family evaluate ⟨code.fst,split⟩ a
    exact (ih child code.snd (selfcoreLiteralNativeChainOldEmbedding head oldRoster state code.fst a)).trans transport.symm


noncomputable def selfcoreLiteralContextualLastOriginalEmbedding :
    (front : List SelfcoreLiteralMLevel) → (level : SelfcoreLiteralMLevel) →
    (suffix : List SelfcoreLiteralMLevel) →
    (state : SelfcoreNativeChainState (((front++[level])++suffix).length+1)) →
    (code : SelfcoreLiteralNativePrefixCode (front++[level]) suffix state) → state.carrier →
      (selfcoreLiteralContextualLastInput front level suffix state code).carrier
  | [],_level,_suffix,_state,_code,a => a
  | head::remaining,level,suffix,state,code,a =>
    selfcoreLiteralContextualLastOriginalEmbedding remaining level suffix
      (selfcoreLiteralNativeChainAdvance head ((remaining++[level])++suffix) state code.fst) code.snd
      (selfcoreLiteralNativeChainOldEmbedding head ((remaining++[level])++suffix) state code.fst a)
termination_by structural front => front

theorem selfcore_literal_contextual_LAST_step_ENTIRE_producer_and_original_embedding_exact
    (front : List SelfcoreLiteralMLevel) (level : SelfcoreLiteralMLevel) (suffix : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (((front++[level])++suffix).length+1))
    (code : SelfcoreLiteralNativePrefixCode (front++[level]) suffix state) (a : state.carrier) :
    (⟨selfcoreLiteralNativePrefixProduce (front++[level]) suffix state code,
      selfcoreLiteralNativePrefixOriginalEmbedding (front++[level]) suffix state code a⟩ :
      (out : SelfcoreNativeChainState (suffix.length+1)) × out.carrier)=
    ⟨selfcoreLiteralNativeChainAdvance level suffix
      (selfcoreLiteralContextualLastInput front level suffix state code)
      (selfcoreLiteralContextualLastChoice front level suffix state code),
      selfcoreLiteralNativeChainOldEmbedding level suffix
        (selfcoreLiteralContextualLastInput front level suffix state code)
        (selfcoreLiteralContextualLastChoice front level suffix state code)
        (selfcoreLiteralContextualLastOriginalEmbedding front level suffix state code a)⟩ := by
  induction front with
  | nil => rfl
  | cons head remaining ih =>
    exact ih (selfcoreLiteralNativeChainAdvance head ((remaining++[level])++suffix) state code.fst) code.snd
      (selfcoreLiteralNativeChainOldEmbedding head ((remaining++[level])++suffix) state code.fst a)

theorem selfcore_literal_prefix_append_LAST_input_choice_and_original_embedding_exact
    (front : List SelfcoreLiteralMLevel) (level : SelfcoreLiteralMLevel) (suffix : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (((front++[level])++suffix).length+1))
    (code : SelfcoreLiteralNativePrefixCode (front++[level]) suffix state) (a : state.carrier) :
    let split := (selfcoreLiteralPrefixAppendLabels front [level] suffix state).forward code
    let next := selfcoreLiteralPrefixAppendState front [level] suffix state
    let labels := selfcoreNativeChainPartsCastBodyLabels
      (congrArg (fun r : List SelfcoreLiteralMLevel => r.length+1) (List.append_assoc front [level] suffix)) state
    (⟨selfcoreLiteralContextualLastInput front level suffix state code,
      selfcoreLiteralContextualLastChoice front level suffix state code,
      selfcoreLiteralContextualLastOriginalEmbedding front level suffix state code a⟩ :
      (lastState : SelfcoreNativeChainState (suffix.length+2)) ×
        (_choice : selfcoreLiteralNativeChainChoice level suffix lastState) × lastState.carrier)=
    ⟨selfcoreLiteralNativePrefixProduce front ([level]++suffix) next split.fst,split.snd.fst,
      selfcoreLiteralNativePrefixOriginalEmbedding front ([level]++suffix) next split.fst (labels.forward a)⟩ := by
  induction front with
  | nil => rfl
  | cons head remaining ih =>
    let oldRoster := (remaining++[level])++suffix
    let newRoster := remaining++([level]++suffix)
    let same := List.append_assoc remaining [level] suffix
    let child := selfcoreLiteralNativeChainAdvance head oldRoster state code.fst
    let split := (selfcoreLiteralPrefixAppendLabels remaining [level] suffix child).forward code.snd
    let family := fun childState : SelfcoreNativeChainState (newRoster.length+1) =>
      (frontCode : SelfcoreLiteralNativePrefixCode remaining ([level]++suffix) childState) ×
        SelfcoreLiteralNativePrefixCode [level] suffix
          (selfcoreLiteralNativePrefixProduce remaining ([level]++suffix) childState frontCode)
    let evaluate := fun childState (tail : family childState) (v : childState.carrier) =>
      (⟨selfcoreLiteralNativePrefixProduce remaining ([level]++suffix) childState tail.fst,tail.snd.fst,
        selfcoreLiteralNativePrefixOriginalEmbedding remaining ([level]++suffix) childState tail.fst v⟩ :
        (lastState : SelfcoreNativeChainState (suffix.length+2)) ×
          (_choice : selfcoreLiteralNativeChainChoice level suffix lastState) × lastState.carrier)
    have transport := selfcore_literal_advance_roster_sigma_ALL_embedded_evaluation head oldRoster newRoster same state
      family evaluate ⟨code.fst,split⟩ a
    exact (ih child code.snd (selfcoreLiteralNativeChainOldEmbedding head oldRoster state code.fst a)).trans transport.symm

end ReducibleFlow.Formal

