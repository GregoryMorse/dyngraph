module
public import LevelAssemblyStructure
public import WeightedIntegerPiSums
public import FocusRootBit

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- The actual optional parts of one node's incoming neighborhood. -/
structure LayerIncomingBits (F : Type w) where
  direct : Bool
  freeSources : F → Prop

/-- Forced cone predecessors and the previous-layer source sets. -/
structure LayerIncomingProfile (C : Type u) (F : Type w) where
  forced : C → Prop
  previousCones : C → Prop
  previousFrees : F → Prop
  eligibleFrees : F → Prop
  first : Bool

def layerIncomingNeighborhood (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) :
    Option (Sum C F) → Prop
  | none => bits.direct = true
  | some (.inl c) => profile.forced c
  | some (.inr f) => bits.freeSources f

def LayerForcedPrevious (profile : LayerIncomingProfile C F) : Prop :=
  ∃ c, profile.forced c ∧ profile.previousCones c

def LayerChosenPrevious (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  ∃ f, bits.freeSources f ∧ profile.previousFrees f

def LayerSingletonForced (profile : LayerIncomingProfile C F) : Prop :=
  ∃ c, profile.forced c ∧ ∀ a, profile.forced a → a = c

def LayerOnlyConeIncoming (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  ∃ c, layerIncomingNeighborhood profile bits (some (.inl c)) ∧
    ∀ source, layerIncomingNeighborhood profile bits source → source = some (.inl c)

def LayerOnlyRootIncoming (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  bits.direct = true ∧ (∀ c, ¬ profile.forced c) ∧ ∀ f, ¬ bits.freeSources f

def LayerColumnEligible (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  ∀ f, bits.freeSources f → profile.eligibleFrees f

def LayerColumnGood (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) : Prop :=
  if profile.first then LayerOnlyRootIncoming profile bits else
    (LayerForcedPrevious profile ∨ LayerChosenPrevious profile bits) ∧ ¬ LayerOnlyConeIncoming profile bits

theorem layer_only_cone_incoming_iff (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) :
    LayerOnlyConeIncoming profile bits ↔
      LayerSingletonForced profile ∧ bits.direct = false ∧ ∀ f, ¬ bits.freeSources f := by
  constructor
  · rintro ⟨c, forced, only⟩
    refine ⟨⟨c, forced, ?_⟩, ?_, ?_⟩
    · intro a hit
      exact Sum.inl.inj (Option.some.inj (only (some (.inl a)) hit))
    · cases shape : bits.direct with
      | false => rfl
      | true =>
        have impossible := only none (by change bits.direct = true; exact shape)
        cases impossible
    · intro f hit
      have impossible := only (some (.inr f)) hit
      cases impossible
  · rintro ⟨⟨c, forced, single⟩, noDirect, noFree⟩
    refine ⟨c, forced, ?_⟩
    intro source hit
    cases source with
    | none =>
      change bits.direct = true at hit
      rw [noDirect] at hit
      cases hit
    | some source =>
      cases source with
      | inl a => exact congrArg (fun a => some (Sum.inl a : Sum C F)) (single a hit)
      | inr f => exact False.elim (noFree f hit)

theorem layer_chosen_previous_not_only_cone (profile : LayerIncomingProfile C F)
    (bits : LayerIncomingBits F) (previous : LayerChosenPrevious profile bits) :
    ¬ LayerOnlyConeIncoming profile bits := by
  rintro only
  obtain ⟨f, hit, _⟩ := previous
  exact ((layer_only_cone_incoming_iff profile bits).mp only).2.2 f hit

inductive LayerIncomingRegime where
  | first
  | unconstrained (direct : Bool)
  | pinned (direct : Bool)
  | singleton
  deriving DecidableEq

def layerIncomingRegimeListing : FiniteListing LayerIncomingRegime where
  elements := [.first, .unconstrained false, .unconstrained true, .pinned false, .pinned true, .singleton]
  nodup := by decide
  complete := by
    intro regime
    cases regime with
    | first => simp
    | singleton => simp
    | unconstrained bit => cases bit <;> simp
    | pinned bit => cases bit <;> simp

def layerIncomingRegimeSign : LayerIncomingRegime → Int
  | .first => 1
  | .unconstrained _ => 1
  | .pinned _ => -1
  | .singleton => -1

def LayerIncomingRegimeEnabled (profile : LayerIncomingProfile C F) : LayerIncomingRegime → Prop
  | .first => profile.first = true
  | .unconstrained _ => profile.first = false
  | .pinned _ => profile.first = false ∧ ¬ LayerForcedPrevious profile
  | .singleton => profile.first = false ∧ LayerForcedPrevious profile ∧ LayerSingletonForced profile

def LayerIncomingRegimeMatches (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) :
    LayerIncomingRegime → Prop
  | .first => LayerOnlyRootIncoming profile bits
  | .unconstrained direct => bits.direct = direct
  | .pinned direct => bits.direct = direct ∧ ∀ f, profile.previousFrees f → ¬ bits.freeSources f
  | .singleton => bits.direct = false ∧ ∀ f, ¬ bits.freeSources f

noncomputable def layerIncomingRegimeWeight (profile : LayerIncomingProfile C F)
    (bits : LayerIncomingBits F) (regime : LayerIncomingRegime) : Int :=
  if LayerIncomingRegimeEnabled profile regime ∧ LayerIncomingRegimeMatches profile bits regime
  then layerIncomingRegimeSign regime else 0

theorem layer_no_chosen_previous_iff (profile : LayerIncomingProfile C F) (bits : LayerIncomingBits F) :
    (∀ f, profile.previousFrees f → ¬ bits.freeSources f) ↔ ¬ LayerChosenPrevious profile bits := by
  constructor
  · rintro noPrevious ⟨f, hit, previous⟩
    exact noPrevious f previous hit
  · intro noPrevious f previous hit
    exact noPrevious ⟨f, hit, previous⟩

/-- The exact U/P/N signed identity, including both direct bits and
the separate first-layer rule. It is pointwise on actual neighborhoods. -/
theorem layer_incoming_regime_indicator (profile : LayerIncomingProfile C F)
    (bits : LayerIncomingBits F) :
    (layerIncomingRegimeListing.elements.map (layerIncomingRegimeWeight profile bits)).sum =
      if LayerColumnGood profile bits then (1 : Int) else 0 := by
  cases firstShape : profile.first with
  | true =>
    simp [layerIncomingRegimeListing, layerIncomingRegimeWeight, LayerIncomingRegimeEnabled,
      LayerIncomingRegimeMatches, layerIncomingRegimeSign, LayerColumnGood, firstShape]
  | false =>
    by_cases forcedPrevious : LayerForcedPrevious profile
    · have only := layer_only_cone_incoming_iff profile bits
      cases directShape : bits.direct <;>
        by_cases singleton : LayerSingletonForced profile <;>
        by_cases noFree : ∀ f, ¬ bits.freeSources f <;>
        simp [layerIncomingRegimeListing, layerIncomingRegimeWeight, LayerIncomingRegimeEnabled,
          LayerIncomingRegimeMatches, layerIncomingRegimeSign, LayerColumnGood, firstShape,
          forcedPrevious, only, directShape, singleton, noFree]
    · by_cases chosenPrevious : LayerChosenPrevious profile bits
      · have notOnly := layer_chosen_previous_not_only_cone profile bits chosenPrevious
        have noPinned : ¬ (∀ f, profile.previousFrees f → ¬ bits.freeSources f) :=
          fun absent => ((layer_no_chosen_previous_iff profile bits).mp absent) chosenPrevious
        cases directShape : bits.direct <;>
          simp [layerIncomingRegimeListing, layerIncomingRegimeWeight, LayerIncomingRegimeEnabled,
            LayerIncomingRegimeMatches, layerIncomingRegimeSign, LayerColumnGood, firstShape,
            forcedPrevious, chosenPrevious, notOnly, noPinned, directShape]
      · have pinned := (layer_no_chosen_previous_iff profile bits).mpr chosenPrevious
        cases directShape : bits.direct <;>
          simp [layerIncomingRegimeListing, layerIncomingRegimeWeight, LayerIncomingRegimeEnabled,
            LayerIncomingRegimeMatches, layerIncomingRegimeSign, LayerColumnGood, firstShape,
            forcedPrevious, chosenPrevious, directShape] <;>
          rw [if_pos pinned] <;> rfl

end ReducibleFlow.Formal

