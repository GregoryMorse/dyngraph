module
public import LayerPrefixRankCut
public import LayerFutureSelections

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

theorem layer_good_configuration_has_previous (plan : LayerPrefixPlan C F)
    (config : LayerGoodPrefixConfiguration plan) (target : LayerPlacedNode plan)
    (later : 1 < plan.position target.val) :
    ∃ source : Sum C F, 0 < plan.position source ∧
      plan.position source + 1 = plan.position target.val := by
  have good := config.property target
  have notFirst : (layerPrefixProfile plan target).first = false := by
    change decide (plan.position target.val = 1) = false
    simp only [decide_eq_false_iff_not]
    omega
  change (if (layerPrefixProfile plan target).first then _ else _) at good
  rw [notFirst] at good
  simp only [Bool.false_eq_true, if_false] at good
  rcases good.1 with ⟨c, _, previous⟩ | ⟨f, _, previous⟩
  · exact ⟨.inl c, previous⟩
  · exact ⟨.inr f, previous⟩

/-- Good columns force every rank below a present vertex to be occupied. -/
theorem layer_good_configuration_no_rank_gaps (plan : LayerPrefixPlan C F)
    (config : LayerGoodPrefixConfiguration plan) (target : LayerPlacedNode plan)
    (rank : Nat) (positive : 0 < rank) (below : rank ≤ plan.position target.val) :
    ∃ node : Sum C F, plan.position node = rank := by
  have descend : ∀ current, ∀ target : LayerPlacedNode plan, plan.position target.val = current →
      rank ≤ current → ∃ node : Sum C F, plan.position node = rank := by
    intro current
    induction current using Nat.strongRecOn with
    | ind current ih =>
      intro target atCurrent belowCurrent
      by_cases equal : rank = current
      · exact ⟨target.val, atCurrent.trans equal.symm⟩
      · have later : 1 < plan.position target.val := by omega
        obtain ⟨source, active, previous⟩ := layer_good_configuration_has_previous plan config target later
        exact ih (plan.position source) (by omega) ⟨source, active⟩ rfl (by omega)
  exact descend (plan.position target.val) target rfl below

theorem layer_rank_cut_next_nonempty (plan : LayerPrefixPlan C F)
    (config : LayerGoodPrefixConfiguration plan) (cut : Nat)
    (remaining : ∃ node, cut < plan.position node) :
    ∃ node, plan.position node = cut + 1 := by
  obtain ⟨target, later⟩ := remaining
  have active : 0 < plan.position target := by omega
  have below : cut + 1 ≤ plan.position (⟨target, active⟩ : LayerPlacedNode plan).val := by
    change cut + 1 ≤ plan.position target
    omega
  exact layer_good_configuration_no_rank_gaps plan config ⟨target, active⟩ (cut + 1) (by omega) below

noncomputable def layerRankStepSelection (plan : LayerPrefixPlan C F) (cut : Nat)
    (occupied : ∃ node, plan.position node = cut + 1) :
    LayerNextSelection (layerPrefixRankCut plan cut) :=
  ⟨fun node => plan.position node = cut + 1, by
    refine ⟨?_, ?_, occupied⟩
    · intro node chosen
      exact layer_rank_cut_position_removed plan cut node (by omega)
    · intro a c arc chosen
      have active : 0 < plan.position (.inl c) := by omega
      have earlier := plan.focusEarlier a c arc active
      exact (layer_rank_cut_active_iff plan cut (.inl a)).mpr ⟨earlier.1, by omega⟩⟩

theorem layer_rank_step_successor (plan : LayerPrefixPlan C F) (cut : Nat)
    (occupied : ∃ node, plan.position node = cut + 1) :
    layerSelectionSuccessor (layerPrefixRankCut plan cut) (layerRankStepSelection plan cut occupied) =
      layerPrefixRankCut plan (cut + 1) := by
  apply layer_prefix_plan_ext
  · rfl
  · funext node
    simp only [layerSelectionSuccessor, layerPrefixNextPlan, layerPlacementNextPosition,
      layerRankStepSelection, layerPrefixRankCut]
    by_cases next : plan.position node = cut + 1
    · rw [if_pos next, if_pos (by omega)]
      exact next.symm
    · rw [if_neg next]
      by_cases kept : plan.position node ≤ cut
      · rw [if_pos kept, if_pos (by omega)]
      · rw [if_neg kept, if_neg (by omega)]
  · rfl
  · rfl

def layerRankStepTarget (plan : LayerPrefixPlan C F) (cut : Nat)
    (occupied : ∃ node, plan.position node = cut + 1)
    (target : LayerPlacedNode (layerSelectionSuccessor (layerPrefixRankCut plan cut)
      (layerRankStepSelection plan cut occupied))) : LayerPlacedNode plan :=
  ⟨target.val, by
    have active := target.property
    have positions := congrArg (fun p : LayerPrefixPlan C F => p.position target.val)
      (layer_rank_step_successor plan cut occupied)
    rw [positions] at active
    exact ((layer_rank_cut_active_iff plan (cut + 1) target.val).mp active).1⟩

theorem layer_rank_step_incoming_profile (plan : LayerPrefixPlan C F) (cut : Nat)
    (occupied : ∃ node, plan.position node = cut + 1)
    (target : LayerPlacedNode (layerSelectionSuccessor (layerPrefixRankCut plan cut)
      (layerRankStepSelection plan cut occupied))) :
    layerPrefixProfile (layerSelectionSuccessor (layerPrefixRankCut plan cut)
      (layerRankStepSelection plan cut occupied)) target =
      layerPrefixProfile plan (layerRankStepTarget plan cut occupied target) := by
  let next := layerSelectionSuccessor (layerPrefixRankCut plan cut) (layerRankStepSelection plan cut occupied)
  have equal : next = layerPrefixRankCut plan (cut + 1) := layer_rank_step_successor plan cut occupied
  have positions : next.position = (layerPrefixRankCut plan (cut + 1)).position := congrArg LayerPrefixPlan.position equal
  let cutTarget : LayerPlacedNode (layerPrefixRankCut plan (cut + 1)) :=
    ⟨target.val, by rw [← positions]; exact target.property⟩
  have profiles : layerPrefixProfile next target = layerPrefixProfile (layerPrefixRankCut plan (cut + 1)) cutTarget := by
    have atNode : ∀ node, next.position node = (layerPrefixRankCut plan (cut + 1)).position node :=
      congrFun positions
    apply layer_incoming_profile_ext
    · rfl
    · funext c
      simp only [layerPrefixProfile, atNode]
      rfl
    · funext f
      simp only [layerPrefixProfile, atNode]
      rfl
    · funext f
      simp only [layerPrefixProfile, atNode]
      rfl
    · simp only [layerPrefixProfile, atNode]
      rfl
  exact profiles.trans (layer_rank_cut_incoming_profile plan (cut + 1) cutTarget)

noncomputable def layerRankStepConfiguration (plan : LayerPrefixPlan C F) (cut : Nat)
    (occupied : ∃ node, plan.position node = cut + 1) (config : LayerGoodPrefixConfiguration plan) :
    LayerGoodPrefixConfiguration (layerSelectionSuccessor (layerPrefixRankCut plan cut)
      (layerRankStepSelection plan cut occupied)) :=
  ⟨fun target => ⟨(config.val (layerRankStepTarget plan cut occupied target)).val, by
      rw [layer_rank_step_incoming_profile plan cut occupied target]
      exact (config.val (layerRankStepTarget plan cut occupied target)).property⟩, by
    intro target
    change LayerColumnGood (layerPrefixProfile (layerSelectionSuccessor (layerPrefixRankCut plan cut)
      (layerRankStepSelection plan cut occupied)) target)
        (config.val (layerRankStepTarget plan cut occupied target)).val
    rw [layer_rank_step_incoming_profile plan cut occupied target]
    exact config.property (layerRankStepTarget plan cut occupied target)⟩

theorem layer_rank_step_restricts_old_history (plan : LayerPrefixPlan C F) (cut : Nat)
    (occupied : ∃ node, plan.position node = cut + 1) (config : LayerGoodPrefixConfiguration plan) :
    layerPrefixExtensionRestriction (layerPrefixRankCut plan cut)
      (layerRankStepSelection plan cut occupied).val
      (layerRankStepSelection plan cut occupied).property.1
      (layerRankStepSelection plan cut occupied).property.2.1
      (layerRankStepConfiguration plan cut occupied config) = layerRankCutGoodConfiguration plan cut config := by
  apply Subtype.ext
  funext target
  apply Subtype.ext
  rfl

noncomputable def layerRankStepFreshConfiguration (plan : LayerPrefixPlan C F) (cut : Nat)
    (occupied : ∃ node, plan.position node = cut + 1) (config : LayerGoodPrefixConfiguration plan) :
    LayerGoodNextConfiguration (layerPrefixRankCut plan cut) (layerRankStepSelection plan cut occupied).val :=
  ((layerPrefixConfigurationExtensionLabels (layerPrefixRankCut plan cut)
    (layerRankStepSelection plan cut occupied).val
    (layerRankStepSelection plan cut occupied).property.1
    (layerRankStepSelection plan cut occupied).property.2.1).forward
      (layerRankStepConfiguration plan cut occupied config)).snd

theorem layer_rank_step_history_reconstructed (plan : LayerPrefixPlan C F) (cut : Nat)
    (occupied : ∃ node, plan.position node = cut + 1) (config : LayerGoodPrefixConfiguration plan) :
    (layerPrefixConfigurationExtensionLabels (layerPrefixRankCut plan cut)
      (layerRankStepSelection plan cut occupied).val
      (layerRankStepSelection plan cut occupied).property.1
      (layerRankStepSelection plan cut occupied).property.2.1).backward
      (layerRankCutGoodConfiguration plan cut config, layerRankStepFreshConfiguration plan cut occupied config) =
        layerRankStepConfiguration plan cut occupied config := by
  have split := layer_rank_step_restricts_old_history plan cut occupied config
  change ((layerPrefixConfigurationExtensionLabels (layerPrefixRankCut plan cut)
    (layerRankStepSelection plan cut occupied).val
    (layerRankStepSelection plan cut occupied).property.1
    (layerRankStepSelection plan cut occupied).property.2.1).forward
      (layerRankStepConfiguration plan cut occupied config)).fst = _ at split
  rw [← split]
  exact (layerPrefixConfigurationExtensionLabels (layerPrefixRankCut plan cut)
    (layerRankStepSelection plan cut occupied).val
    (layerRankStepSelection plan cut occupied).property.1
    (layerRankStepSelection plan cut occupied).property.2.1).left_inverse _

end ReducibleFlow.Formal

