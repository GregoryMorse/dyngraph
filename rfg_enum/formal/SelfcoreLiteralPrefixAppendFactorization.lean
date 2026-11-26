module
public import SelfcoreLiteralDistinctSuffixChildRecovery

@[expose] public section

namespace ReducibleFlow.Formal
open Classical
universe u

def selfcoreNativeChainPartsCast {first second : Nat} (sizes : first=second)
    (state : SelfcoreNativeChainState first) : SelfcoreNativeChainState second :=
  sizes ▸ state

def selfcoreLiteralPrefixAppendState
    (front middle suffix : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (((front++middle)++suffix).length+1)) :
    SelfcoreNativeChainState ((front++(middle++suffix)).length+1) :=
  selfcoreNativeChainPartsCast (congrArg (fun roster => roster.length+1) (List.append_assoc front middle suffix)) state

noncomputable def selfcoreSameBaseSigmaLabels {A : Type} {B C : A → Type}
    (labels : ∀ a,LabelIso (B a) (C a)) : LabelIso (Sigma B) (Sigma C) where
  forward := fun code => ⟨code.fst,(labels code.fst).forward code.snd⟩
  backward := fun code => ⟨code.fst,(labels code.fst).backward code.snd⟩
  left_inverse := by
    rintro ⟨a,code⟩
    exact congrArg (fun tail => (⟨a,tail⟩ : Sigma B)) ((labels a).left_inverse code)
  right_inverse := by
    rintro ⟨a,code⟩
    exact congrArg (fun tail => (⟨a,tail⟩ : Sigma C)) ((labels a).right_inverse code)

noncomputable def selfcoreLiteralAdvanceRosterSigmaLabels
    (level : SelfcoreLiteralMLevel) (first second : List SelfcoreLiteralMLevel) (rosters : first=second)
    (state : SelfcoreNativeChainState (first.length+2))
    (family : SelfcoreNativeChainState (second.length+1) → Type) :
    LabelIso ((choice : selfcoreLiteralNativeChainChoice level first state) ×
      family (selfcoreNativeChainPartsCast (congrArg (fun r => r.length+1) rosters)
        (selfcoreLiteralNativeChainAdvance level first state choice)))
      ((choice : selfcoreLiteralNativeChainChoice level second
        (selfcoreNativeChainPartsCast (congrArg (fun r => r.length+2) rosters) state)) ×
        family (selfcoreLiteralNativeChainAdvance level second
          (selfcoreNativeChainPartsCast (congrArg (fun r => r.length+2) rosters) state) choice)) := by
  cases rosters
  exact ⟨id,id,fun _ => rfl,fun _ => rfl⟩

theorem selfcore_literal_advance_roster_sigma_ALL_evaluation
    (level : SelfcoreLiteralMLevel) (first second : List SelfcoreLiteralMLevel) (rosters : first=second)
    (state : SelfcoreNativeChainState (first.length+2))
    (family : SelfcoreNativeChainState (second.length+1) → Type) {Output : Type u}
    (evaluate : ∀ childState,family childState → Output)
    (code : (choice : selfcoreLiteralNativeChainChoice level first state) ×
      family (selfcoreNativeChainPartsCast (congrArg (fun r => r.length+1) rosters)
        (selfcoreLiteralNativeChainAdvance level first state choice))) :
    let shifted := (selfcoreLiteralAdvanceRosterSigmaLabels level first second rosters state family).forward code
    evaluate (selfcoreLiteralNativeChainAdvance level second
      (selfcoreNativeChainPartsCast (congrArg (fun r => r.length+2) rosters) state) shifted.fst) shifted.snd=
    evaluate (selfcoreNativeChainPartsCast (congrArg (fun r => r.length+1) rosters)
      (selfcoreLiteralNativeChainAdvance level first state code.fst)) code.snd := by
  cases rosters
  rfl

noncomputable def selfcoreLiteralPrefixAppendLabels :
    (front middle suffix : List SelfcoreLiteralMLevel) →
    (state : SelfcoreNativeChainState (((front++middle)++suffix).length+1)) →
    LabelIso (SelfcoreLiteralNativePrefixCode (front++middle) suffix state)
      ((code : SelfcoreLiteralNativePrefixCode front (middle++suffix)
        (selfcoreLiteralPrefixAppendState front middle suffix state)) ×
        SelfcoreLiteralNativePrefixCode middle suffix
          (selfcoreLiteralNativePrefixProduce front (middle++suffix)
            (selfcoreLiteralPrefixAppendState front middle suffix state) code))
  | [],middle,suffix,state => {
    forward := fun code => ⟨(),code⟩
    backward := fun code => code.snd
    left_inverse := fun _ => rfl
    right_inverse := by rintro ⟨code,tail⟩; cases code; rfl }
  | head::remaining,middle,suffix,state => by
    let oldRoster := (remaining++middle)++suffix
    let newRoster := remaining++(middle++suffix)
    let same := List.append_assoc remaining middle suffix
    let next := selfcoreLiteralPrefixAppendState (head::remaining) middle suffix state
    let family := fun childState : SelfcoreNativeChainState (newRoster.length+1) =>
      (code : SelfcoreLiteralNativePrefixCode remaining (middle++suffix) childState) ×
        SelfcoreLiteralNativePrefixCode middle suffix
          (selfcoreLiteralNativePrefixProduce remaining (middle++suffix) childState code)
    let recursive := fun choice : selfcoreLiteralNativeChainChoice head oldRoster state =>
      selfcoreLiteralPrefixAppendLabels remaining middle suffix
        (selfcoreLiteralNativeChainAdvance head oldRoster state choice)
    let lift := selfcoreSameBaseSigmaLabels recursive
    let transport := selfcoreLiteralAdvanceRosterSigmaLabels head oldRoster newRoster same state family
    let regroup : LabelIso
        ((choice : selfcoreLiteralNativeChainChoice head newRoster next) ×
          family (selfcoreLiteralNativeChainAdvance head newRoster next choice))
        ((code : SelfcoreLiteralNativePrefixCode (head::remaining) (middle++suffix) next) ×
          SelfcoreLiteralNativePrefixCode middle suffix
            (selfcoreLiteralNativePrefixProduce (head::remaining) (middle++suffix) next code)) := {
      forward := fun code => ⟨⟨code.fst,code.snd.fst⟩,code.snd.snd⟩
      backward := fun code => ⟨code.fst.fst,⟨code.fst.snd,code.snd⟩⟩
      left_inverse := by rintro ⟨choice,⟨frontCode,tail⟩⟩; rfl
      right_inverse := by rintro ⟨⟨choice,frontCode⟩,tail⟩; rfl }
    exact lift.trans (transport.trans regroup)
termination_by structural front => front

theorem selfcore_literal_prefix_append_ENTIRE_actual_producer_exact
    (front middle suffix : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (((front++middle)++suffix).length+1))
    (code : SelfcoreLiteralNativePrefixCode (front++middle) suffix state) :
    let split := (selfcoreLiteralPrefixAppendLabels front middle suffix state).forward code
    selfcoreLiteralNativePrefixProduce (front++middle) suffix state code=
      selfcoreLiteralNativePrefixProduce middle suffix
        (selfcoreLiteralNativePrefixProduce front (middle++suffix)
          (selfcoreLiteralPrefixAppendState front middle suffix state) split.fst) split.snd := by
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
    let evaluate := fun childState (tail : family childState) =>
      selfcoreLiteralNativePrefixProduce middle suffix
        (selfcoreLiteralNativePrefixProduce remaining (middle++suffix) childState tail.fst) tail.snd
    have transport := selfcore_literal_advance_roster_sigma_ALL_evaluation head oldRoster newRoster same state
      family evaluate ⟨code.fst,split⟩
    exact (ih child code.snd).trans transport.symm

theorem selfcore_literal_prefix_append_LAST_input_and_choice_exact
    (front : List SelfcoreLiteralMLevel) (level : SelfcoreLiteralMLevel) (suffix : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (((front++[level])++suffix).length+1))
    (code : SelfcoreLiteralNativePrefixCode (front++[level]) suffix state) :
    let split := (selfcoreLiteralPrefixAppendLabels front [level] suffix state).forward code
    (⟨selfcoreLiteralContextualLastInput front level suffix state code,
      selfcoreLiteralContextualLastChoice front level suffix state code⟩ :
      (childState : SelfcoreNativeChainState (suffix.length+2)) ×
        selfcoreLiteralNativeChainChoice level suffix childState)=
    ⟨selfcoreLiteralNativePrefixProduce front ([level]++suffix)
      (selfcoreLiteralPrefixAppendState front [level] suffix state) split.fst,split.snd.fst⟩ := by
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
    let evaluate := fun childState (tail : family childState) =>
      (⟨selfcoreLiteralNativePrefixProduce remaining ([level]++suffix) childState tail.fst,tail.snd.fst⟩ :
        (lastState : SelfcoreNativeChainState (suffix.length+2)) ×
          selfcoreLiteralNativeChainChoice level suffix lastState)
    have transport := selfcore_literal_advance_roster_sigma_ALL_evaluation head oldRoster newRoster same state
      family evaluate ⟨code.fst,split⟩
    exact (ih child code.snd).trans transport.symm

theorem selfcore_literal_prefix_append_LAST_input_exact
    (front : List SelfcoreLiteralMLevel) (level : SelfcoreLiteralMLevel) (suffix : List SelfcoreLiteralMLevel)
    (state : SelfcoreNativeChainState (((front++[level])++suffix).length+1))
    (code : SelfcoreLiteralNativePrefixCode (front++[level]) suffix state) :
    let split := (selfcoreLiteralPrefixAppendLabels front [level] suffix state).forward code
    selfcoreLiteralContextualLastInput front level suffix state code=
      selfcoreLiteralNativePrefixProduce front (level::suffix)
        (selfcoreLiteralPrefixAppendState front [level] suffix state) split.fst :=
  congrArg Sigma.fst (selfcore_literal_prefix_append_LAST_input_and_choice_exact front level suffix state code)

end ReducibleFlow.Formal

