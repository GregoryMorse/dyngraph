module
public import LayerPrefixConfigurationExtension
public import FullPrefixCanonicalRecovery

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- Retain exactly the vertices through a specified actual layer. -/
noncomputable def layerPrefixRankCut (plan : LayerPrefixPlan C F) (cut : Nat) :
    LayerPrefixPlan C F where
  focus := plan.focus
  acyclic := plan.acyclic
  position node := if plan.position node ≤ cut then plan.position node else 0
  depth := cut
  bounded := by
    intro node
    by_cases kept : plan.position node ≤ cut
    · simp only [if_pos kept]; exact kept
    · simp only [if_neg kept]; exact Nat.zero_le _
  ret := plan.ret
  focusEarlier := by
    intro a c arc active
    by_cases kept : plan.position (.inl c) ≤ cut
    · simp only [if_pos kept] at active
      have earlier := plan.focusEarlier a c arc active
      have sourceKept : plan.position (.inl a) ≤ cut := by omega
      simp only [if_pos sourceKept, if_pos kept]
      exact earlier
    · simp only [if_neg kept] at active
      exact False.elim (Nat.lt_irrefl 0 active)

theorem layer_rank_cut_position_kept (plan : LayerPrefixPlan C F) (cut : Nat)
    (node : Sum C F) (kept : plan.position node ≤ cut) :
    (layerPrefixRankCut plan cut).position node = plan.position node := by
  change (if plan.position node ≤ cut then plan.position node else 0) = _
  rw [if_pos kept]

theorem layer_rank_cut_position_removed (plan : LayerPrefixPlan C F) (cut : Nat)
    (node : Sum C F) (removed : cut < plan.position node) :
    (layerPrefixRankCut plan cut).position node = 0 := by
  change (if plan.position node ≤ cut then plan.position node else 0) = _
  rw [if_neg (by omega)]

theorem layer_rank_cut_active_iff (plan : LayerPrefixPlan C F) (cut : Nat)
    (node : Sum C F) :
    0 < (layerPrefixRankCut plan cut).position node ↔
      0 < plan.position node ∧ plan.position node ≤ cut := by
  by_cases kept : plan.position node ≤ cut
  · rw [layer_rank_cut_position_kept plan cut node kept]
    exact ⟨fun active => ⟨active, kept⟩, And.left⟩
  · change (0 < if plan.position node ≤ cut then plan.position node else 0) ↔ _
    rw [if_neg kept]
    omega

def layerRankCutTarget (plan : LayerPrefixPlan C F) (cut : Nat)
    (target : LayerPlacedNode (layerPrefixRankCut plan cut)) : LayerPlacedNode plan :=
  ⟨target.val, ((layer_rank_cut_active_iff plan cut target.val).mp target.property).1⟩

theorem layer_rank_cut_target_position (plan : LayerPrefixPlan C F) (cut : Nat)
    (target : LayerPlacedNode (layerPrefixRankCut plan cut)) :
    (layerPrefixRankCut plan cut).position target.val = plan.position target.val :=
  layer_rank_cut_position_kept plan cut target.val
    ((layer_rank_cut_active_iff plan cut target.val).mp target.property).2

theorem layer_rank_cut_previous_iff (plan : LayerPrefixPlan C F) (cut : Nat)
    (source : Sum C F) (target : LayerPlacedNode (layerPrefixRankCut plan cut)) :
    (0 < (layerPrefixRankCut plan cut).position source ∧
      (layerPrefixRankCut plan cut).position source + 1 =
        (layerPrefixRankCut plan cut).position target.val) ↔
    (0 < plan.position source ∧ plan.position source + 1 = plan.position target.val) := by
  rw [layer_rank_cut_target_position plan cut target]
  have targetBound := ((layer_rank_cut_active_iff plan cut target.val).mp target.property).2
  constructor
  · rintro ⟨active, previous⟩
    have kept := (layer_rank_cut_active_iff plan cut source).mp active
    rw [layer_rank_cut_position_kept plan cut source kept.2] at previous
    exact ⟨kept.1, previous⟩
  · rintro ⟨active, previous⟩
    have kept : plan.position source ≤ cut := by omega
    rw [layer_rank_cut_position_kept plan cut source kept]
    exact ⟨active, previous⟩

theorem layer_rank_cut_earlier_iff (plan : LayerPrefixPlan C F) (cut : Nat)
    (source : Sum C F) (target : LayerPlacedNode (layerPrefixRankCut plan cut)) :
    (0 < (layerPrefixRankCut plan cut).position source ∧
      (layerPrefixRankCut plan cut).position source <
        (layerPrefixRankCut plan cut).position target.val) ↔
    (0 < plan.position source ∧ plan.position source < plan.position target.val) := by
  rw [layer_rank_cut_target_position plan cut target]
  have targetBound := ((layer_rank_cut_active_iff plan cut target.val).mp target.property).2
  constructor
  · rintro ⟨active, earlier⟩
    have kept := (layer_rank_cut_active_iff plan cut source).mp active
    rw [layer_rank_cut_position_kept plan cut source kept.2] at earlier
    exact ⟨kept.1, earlier⟩
  · rintro ⟨active, earlier⟩
    have kept : plan.position source ≤ cut := by omega
    rw [layer_rank_cut_position_kept plan cut source kept]
    exact ⟨active, earlier⟩

/-- Cutting at a layer preserves every retained target's entire profile. -/
theorem layer_rank_cut_incoming_profile (plan : LayerPrefixPlan C F) (cut : Nat)
    (target : LayerPlacedNode (layerPrefixRankCut plan cut)) :
    layerPrefixProfile (layerPrefixRankCut plan cut) target =
      layerPrefixProfile plan (layerRankCutTarget plan cut target) := by
  apply layer_incoming_profile_ext
  · rfl
  · funext c
    apply propext
    exact layer_rank_cut_previous_iff plan cut (.inl c) target
  · funext f
    apply propext
    exact layer_rank_cut_previous_iff plan cut (.inr f) target
  · funext f
    apply propext
    change (0 < (layerPrefixRankCut plan cut).position (.inr f) ∧
      (layerPrefixRankCut plan cut).position (.inr f) <
        (layerPrefixRankCut plan cut).position target.val ∧ plan.ret ≠ some f) ↔
      (0 < plan.position (.inr f) ∧ plan.position (.inr f) < plan.position target.val ∧
        plan.ret ≠ some f)
    constructor
    · rintro ⟨active, earlier, ordinary⟩
      have old := (layer_rank_cut_earlier_iff plan cut (.inr f) target).mp ⟨active, earlier⟩
      exact ⟨old.1, old.2, ordinary⟩
    · rintro ⟨active, earlier, ordinary⟩
      have retained := (layer_rank_cut_earlier_iff plan cut (.inr f) target).mpr ⟨active, earlier⟩
      exact ⟨retained.1, retained.2, ordinary⟩
  · change decide ((layerPrefixRankCut plan cut).position target.val = 1) =
      decide (plan.position target.val = 1)
    rw [layer_rank_cut_target_position plan cut target]

noncomputable def layerRankCutConfiguration (plan : LayerPrefixPlan C F) (cut : Nat)
    (config : LayerIncomingConfiguration (layerPrefixProfile plan)) :
    LayerIncomingConfiguration (layerPrefixProfile (layerPrefixRankCut plan cut)) :=
  fun target => ⟨(config (layerRankCutTarget plan cut target)).val, by
    rw [layer_rank_cut_incoming_profile plan cut target]
    exact (config (layerRankCutTarget plan cut target)).property⟩

noncomputable def layerRankCutGoodConfiguration (plan : LayerPrefixPlan C F) (cut : Nat)
    (config : LayerGoodPrefixConfiguration plan) :
    LayerGoodPrefixConfiguration (layerPrefixRankCut plan cut) :=
  ⟨layerRankCutConfiguration plan cut config.val, by
    intro target
    change LayerColumnGood (layerPrefixProfile (layerPrefixRankCut plan cut) target)
      (config.val (layerRankCutTarget plan cut target)).val
    rw [layer_rank_cut_incoming_profile plan cut target]
    exact config.property (layerRankCutTarget plan cut target)⟩

theorem layer_rank_cut_configuration_column (plan : LayerPrefixPlan C F) (cut : Nat)
    (config : LayerGoodPrefixConfiguration plan)
    (target : LayerPlacedNode (layerPrefixRankCut plan cut)) :
    ((layerRankCutGoodConfiguration plan cut config).val target).val =
      (config.val (layerRankCutTarget plan cut target)).val := rfl

theorem layer_rank_cut_zero_position (plan : LayerPrefixPlan C F) (node : Sum C F) :
    (layerPrefixRankCut plan 0).position node = 0 := by
  change (if plan.position node ≤ 0 then plan.position node else 0) = 0
  by_cases zero : plan.position node ≤ 0
  · rw [if_pos zero]; omega
  · rw [if_neg zero]

theorem layer_rank_cut_full_inverse (plan : LayerPrefixPlan C F) :
    layerPrefixRankCut plan plan.depth = plan := by
  apply layer_prefix_plan_ext
  · rfl
  · funext node
    exact layer_rank_cut_position_kept plan plan.depth node (plan.bounded node)
  · rfl
  · rfl

end ReducibleFlow.Formal

