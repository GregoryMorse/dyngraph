module
public import SelfcoreOriginalCanonicalRecoveryStepUnique
import all SelfcoreOriginalCanonicalRecoveryStepUnique

@[expose] public section

namespace ReducibleFlow.Formal
open Classical

def selfcoreRecoveryStepLevelCast (first second : SelfcoreLiteralMLevel) (same : first=second)
    (remaining : List SelfcoreLiteralMLevel) (inner : SelfcoreNativeChainState (remaining.length+2))
    (parent : SelfcoreNativeChainState (remaining.length+1))
    (step : (choice : selfcoreLiteralNativeChainChoice first remaining inner) ×
      SelfcoreNativeChainStateIso parent (selfcoreLiteralNativeChainAdvance first remaining inner choice)) :
    (choice : selfcoreLiteralNativeChainChoice second remaining inner) ×
      SelfcoreNativeChainStateIso parent (selfcoreLiteralNativeChainAdvance second remaining inner choice) := by
  cases same
  exact step

theorem selfcore_recovery_level_cast_ENTIRE_congruence
    (first second target : SelfcoreLiteralMLevel) (levels : first=second)
    (firstEq : first=target) (secondEq : second=target) (remaining : List SelfcoreLiteralMLevel)
    (inner : SelfcoreNativeChainState (remaining.length+2))
    (firstParent secondParent : SelfcoreNativeChainState (remaining.length+1)) (parents : firstParent=secondParent)
    (firstStep : (choice : selfcoreLiteralNativeChainChoice first remaining inner) ×
      SelfcoreNativeChainStateIso firstParent (selfcoreLiteralNativeChainAdvance first remaining inner choice))
    (secondStep : (choice : selfcoreLiteralNativeChainChoice second remaining inner) ×
      SelfcoreNativeChainStateIso secondParent (selfcoreLiteralNativeChainAdvance second remaining inner choice))
    (steps : HEq firstStep secondStep) :
    HEq (selfcoreRecoveryStepLevelCast first target firstEq remaining inner firstParent firstStep)
      (selfcoreRecoveryStepLevelCast second target secondEq remaining inner secondParent secondStep) := by
  cases levels
  cases parents
  cases eq_of_heq steps
  rfl

theorem selfcore_recovery_step_ENTIRE_head_and_tail_congruence
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (inner : SelfcoreNativeChainState (remaining.length+2))
    (firstParent secondParent : SelfcoreNativeChainState (remaining.length+1)) (parents : firstParent=secondParent)
    (firstStep : (choice : selfcoreLiteralNativeChainChoice level remaining inner) ×
      SelfcoreNativeChainStateIso firstParent (selfcoreLiteralNativeChainAdvance level remaining inner choice))
    (secondStep : (choice : selfcoreLiteralNativeChainChoice level remaining inner) ×
      SelfcoreNativeChainStateIso secondParent (selfcoreLiteralNativeChainAdvance level remaining inner choice))
    (steps : HEq firstStep secondStep) : firstStep.fst=secondStep.fst ∧ HEq firstStep.snd secondStep.snd := by
  cases parents
  have packages := eq_of_heq steps
  exact ⟨congrArg Sigma.fst packages,(Sigma.mk.inj packages).2⟩

theorem selfcore_recovery_cons_ENTIRE_package_congruence
    (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
    (inner : SelfcoreNativeChainState (remaining.length+2))
    (firstParent secondParent : SelfcoreNativeChainState 1) (parents : firstParent=secondParent)
    (firstHead secondHead : selfcoreLiteralNativeChainChoice level remaining inner) (heads : firstHead=secondHead)
    (firstTail : (code : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining inner firstHead)) ×
      SelfcoreNativeChainStateIso firstParent
        (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining inner firstHead) code))
    (secondTail : (code : SelfcoreLiteralNativeChainCode remaining (selfcoreLiteralNativeChainAdvance level remaining inner secondHead)) ×
      SelfcoreNativeChainStateIso secondParent
        (selfcoreLiteralNativeChainProduce remaining (selfcoreLiteralNativeChainAdvance level remaining inner secondHead) code))
    (tails : HEq firstTail secondTail) :
    HEq (⟨⟨firstHead,firstTail.fst⟩,firstTail.snd⟩ :
      (code : SelfcoreLiteralNativeChainCode (level::remaining) inner) ×
        SelfcoreNativeChainStateIso firstParent (selfcoreLiteralNativeChainProduce (level::remaining) inner code))
      (⟨⟨secondHead,secondTail.fst⟩,secondTail.snd⟩ :
      (code : SelfcoreLiteralNativeChainCode (level::remaining) inner) ×
        SelfcoreNativeChainStateIso secondParent (selfcoreLiteralNativeChainProduce (level::remaining) inner code)) := by
  cases parents
  cases heads
  cases eq_of_heq tails
  rfl

theorem selfcore_recovery_empty_ENTIRE_package_congruence
    (firstParent secondParent inner : SelfcoreNativeChainState 1) (parents : firstParent=secondParent)
    (first : SelfcoreNativeChainStateIso firstParent inner) (second : SelfcoreNativeChainStateIso secondParent inner)
    (isos : HEq first second) :
    HEq (⟨(),first⟩ : (code : SelfcoreLiteralNativeChainCode [] inner) ×
      SelfcoreNativeChainStateIso firstParent (selfcoreLiteralNativeChainProduce [] inner code))
      (⟨(),second⟩ : (code : SelfcoreLiteralNativeChainCode [] inner) ×
      SelfcoreNativeChainStateIso secondParent (selfcoreLiteralNativeChainProduce [] inner code)) := by
  cases parents
  cases eq_of_heq isos
  rfl

section
variable (state : MarkedStrongState.{0}) (loopless : Loopless state.relation)
  (shape : CoreSelfcoreShape state) (valid : state.AllMarksValid)
  (m : state.carrier) (marked : state.marks m)
  (marks : ∀ a,state.marks a → a=state.header ∨ a=m)
  (firstTerminal secondTerminal : OriginalTowerReturnNode state)
  (firstLeast : OriginalLeastFatMarkNode state m firstTerminal.region firstTerminal.entry.val)
  (secondLeast : OriginalLeastFatMarkNode state m secondTerminal.region secondTerminal.entry.val)
  {firstDepth secondDepth : Nat}
  (first : TowerPhysicalAncestorFrame state firstDepth) (second : TowerPhysicalAncestorFrame state secondDepth)
  (firstEnd : first.region firstDepth=firstTerminal.region) (secondEnd : second.region secondDepth=secondTerminal.region)

include firstLeast secondLeast firstEnd secondEnd in
theorem selfcore_original_canonical_WHOLE_literal_recovery_independent_extraction_exact
    (levels : List SelfcoreLiteralMLevel) :
    ∀ (firstBound : levels.length+1≤firstDepth) (secondBound : levels.length+1≤secondDepth)
      (firstSupport : ∀ j,(before : j<levels.length) → levels[j]'before=
        selfcoreOriginalAncestorLiteralMLevel state valid m marked firstTerminal firstLeast first firstEnd (levels.length-j) (by omega) (by omega))
      (secondSupport : ∀ j,(before : j<levels.length) → levels[j]'before=
        selfcoreOriginalAncestorLiteralMLevel state valid m marked secondTerminal secondLeast second secondEnd (levels.length-j) (by omega) (by omega))
      (firstInner secondInner : SelfcoreNativeChainState (levels.length+1)) (inners : firstInner=secondInner)
      (firstRecovered : SelfcoreNativeChainStateIso
        (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m firstTerminal firstLeast first firstEnd (levels.length+1) (by omega) firstBound) firstInner)
      (secondRecovered : SelfcoreNativeChainStateIso
        (selfcoreOriginalCanonicalRecoveryPhysicalState state loopless m secondTerminal secondLeast second secondEnd (levels.length+1) (by omega) secondBound) secondInner),
      HEq firstRecovered secondRecovered →
      HEq (selfcoreOriginalCanonicalRecoverLiteralCode state loopless shape valid m marked marks firstTerminal firstLeast first firstEnd
        levels firstBound firstSupport firstInner firstRecovered)
      (selfcoreOriginalCanonicalRecoverLiteralCode state loopless shape valid m marked marks secondTerminal secondLeast second secondEnd
        levels secondBound secondSupport secondInner secondRecovered) := by
  induction levels with
  | nil =>
    intro firstBound secondBound firstSupport secondSupport firstInner secondInner inners firstRecovered secondRecovered recoveries
    cases inners
    have parents := selfcore_original_ALL_recovery_physical_prefix_states_unique state loopless m firstTerminal secondTerminal firstLeast secondLeast
      first second firstEnd secondEnd 1 (by omega) firstBound secondBound
    exact selfcore_recovery_empty_ENTIRE_package_congruence _ _ firstInner parents firstRecovered secondRecovered recoveries
  | cons level remaining ih =>
    intro firstBound secondBound firstSupport secondSupport firstInner secondInner inners firstRecovered secondRecovered recoveries
    simp only [List.length_cons] at firstBound secondBound
    cases inners
    have firstHead : level=selfcoreOriginalAncestorLiteralMLevel state valid m marked firstTerminal firstLeast first firstEnd
        (remaining.length+1) (by omega) (by omega) := firstSupport 0 (by simp)
    have secondHead : level=selfcoreOriginalAncestorLiteralMLevel state valid m marked secondTerminal secondLeast second secondEnd
        (remaining.length+1) (by omega) (by omega) := secondSupport 0 (by simp)
    let fs := selfcoreOriginalCanonicalRecoveryStep state loopless shape valid m marked marks firstTerminal firstLeast first firstEnd
      remaining firstBound firstInner firstRecovered
    let ss := selfcoreOriginalCanonicalRecoveryStep state loopless shape valid m marked marks secondTerminal secondLeast second secondEnd
      remaining secondBound firstInner secondRecovered
    let fw := selfcoreRecoveryStepLevelCast _ level firstHead.symm remaining firstInner _ fs
    let sw := selfcoreRecoveryStepLevelCast _ level secondHead.symm remaining firstInner _ ss
    have steps := selfcore_original_canonical_ENTIRE_recovery_step_independent_extraction_exact state loopless shape valid m marked marks
      firstTerminal secondTerminal firstLeast secondLeast first second firstEnd secondEnd remaining firstBound secondBound
      firstInner firstInner rfl firstRecovered secondRecovered recoveries
    have stepParents := selfcore_original_ALL_recovery_physical_prefix_states_unique state loopless m firstTerminal secondTerminal firstLeast secondLeast
      first second firstEnd secondEnd (remaining.length+1) (by omega) (by omega) (by omega)
    have written : HEq fw sw := selfcore_recovery_level_cast_ENTIRE_congruence _ _ level
      (firstHead.symm.trans secondHead) firstHead.symm secondHead.symm remaining firstInner _ _ stepParents fs ss steps
    have components := selfcore_recovery_step_ENTIRE_head_and_tail_congruence level remaining firstInner _ _ stepParents fw sw written
    have firstTail : ∀ j,(before : j<remaining.length) → remaining[j]'before=
        selfcoreOriginalAncestorLiteralMLevel state valid m marked firstTerminal firstLeast first firstEnd (remaining.length-j) (by omega) (by omega) := by
      intro j before
      have next := firstSupport (j+1) (by simp only [List.length_cons]; omega)
      simpa only [List.getElem_cons_succ,List.length_cons,Nat.add_sub_add_right] using next
    have secondTail : ∀ j,(before : j<remaining.length) → remaining[j]'before=
        selfcoreOriginalAncestorLiteralMLevel state valid m marked secondTerminal secondLeast second secondEnd (remaining.length-j) (by omega) (by omega) := by
      intro j before
      have next := secondSupport (j+1) (by simp only [List.length_cons]; omega)
      simpa only [List.getElem_cons_succ,List.length_cons,Nat.add_sub_add_right] using next
    have recursions := ih (by omega)
      (by omega) firstTail secondTail
      (selfcoreLiteralNativeChainAdvance level remaining firstInner fw.fst)
      (selfcoreLiteralNativeChainAdvance level remaining firstInner sw.fst)
      (congrArg (selfcoreLiteralNativeChainAdvance level remaining firstInner) components.1) fw.snd sw.snd components.2
    have finalParents := selfcore_original_ALL_recovery_physical_prefix_states_unique state loopless m firstTerminal secondTerminal firstLeast secondLeast
      first second firstEnd secondEnd 1 (by omega) (by omega) (by omega)
    exact selfcore_recovery_cons_ENTIRE_package_congruence level remaining firstInner _ _ finalParents fw.fst sw.fst components.1 _ _ recursions

end
end ReducibleFlow.Formal

