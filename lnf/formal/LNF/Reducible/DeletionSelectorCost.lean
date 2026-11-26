module

public import LNF.Reducible.ChangeBoundedCost
import LNF.Reducible.DeletionDispatch
import LNF.Reducible.DeletionNonTreeDriver

public section

/-!
L13 second pass (paper claim `red:prop:cb` (i), deletions): the header selection of the non-tree
deletion dispatch (`chooseDeletionHeader`: first-ancestor header for back-cross, the two direct-parent
shortcuts, and the nearest common header with `ancX` stored as a chain) charged in the `ItemizedCost`
model: header-chain scans and seeks are bounded by the depth, so the selector costs at most `3d + 1`;
a deletion whose selection finds no header affects no loop and costs just that.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u}

/-- Inspections of the first-match header ascent `seekHeader` (the final `NONE` read included). -/
def seekSteps (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (accepts : V → Prop) [DecidablePred accepts] (current : Option V) : Nat :=
  match current with
  | none => 1
  | some v => if accepts v then 1 else seekSteps J headers strict accepts (headers v) + 1
termination_by HeaderSearchRank J current
decreasing_by exact headerSearchRank_parent J headers strict v

def depthOpt (J : Jungle V) : Option V → Nat
  | none => 0
  | some v => parentDepth J (some v)

theorem seekSteps_le (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (links : ∀ v p, headers v = some p → J.Anc p v ∧ p ≠ v)
    (accepts : V → Prop) [DecidablePred accepts] (current : Option V) :
    seekSteps J headers strict accepts current ≤ depthOpt J current + 1 := by
  cases current with
  | none => rw [seekSteps]; simp [depthOpt]
  | some v =>
    rw [seekSteps]
    by_cases hit : accepts v
    · rw [if_pos hit]; omega
    · rw [if_neg hit]
      have ih := seekSteps_le J headers strict links accepts (headers v)
      have step : depthOpt J (headers v) + 1 ≤ depthOpt J (some v) := by
        cases hv : headers v with
        | none =>
          have := parentDepth_positive J v
          simp only [depthOpt]; omega
        | some p =>
          have lower := proper_ancestor_depth_lt J (links v p hv).1 (links v p hv).2
          simp only [depthOpt]; omega
      omega
termination_by HeaderSearchRank J current
decreasing_by exact headerSearchRank_parent J headers strict v

theorem headerChain_length_le (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (links : ∀ v p, headers v = some p → J.Anc p v ∧ p ≠ v) (source : V) :
    (headerChain J headers strict source).length ≤ parentDepth J (some source) := by
  cases link : headers source with
  | none =>
    rw [headerChain, link]
    have := parentDepth_positive J source
    simp; omega
  | some p =>
    rw [headerChain, link, List.length_cons]
    have ih := headerChain_length_le J headers strict links p
    have lower := proper_ancestor_depth_lt J (links source p link).1 (links source p link).2
    omega
termination_by J.pre (some source)
decreasing_by exact strict source p link

variable [DecidableEq V]

/-- Charged cost of `chooseDeletionHeader`: the chain scans and seeks, plus the lift of the source
once a header is found. -/
def chooseDeletionCost (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target : V) (backCross : Bool) : Nat :=
  if backCross = true then
    seekSteps J headers strict (fun head => intervalAncestor J head source) (headers target) +
      (match firstAncestorHeader J headers strict source target with
        | none => 0
        | some head => liftCost J headers strict head source)
  else if headers source = some target then 1
  else if headers target = some source then 1
  else
    (headerChain J headers strict source).length +
      seekSteps J headers strict (fun key => key ∈ headerChain J headers strict source) (some target) +
      (match nearestCommonHeader J headers strict source target with
        | none => 0
        | some head => liftCost J headers strict head source)

/-- **Deletion selector cost** `≤ 3d + 1`; with no header found (no loop affected) this is the whole
selection cost. -/
theorem chooseDeletionCost_le (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (links : ∀ v p, headers v = some p → J.Anc p v ∧ p ≠ v) (vertices : List V)
    (registered : ∀ node, node ∈ vertices) (source target : V) (backCross : Bool) :
    chooseDeletionCost J headers strict source target backCross ≤ 3 * jungleDepth J vertices + 1 := by
  have dT := parentDepth_le_jungleDepth J vertices (registered target)
  have dS := parentDepth_le_jungleDepth J vertices (registered source)
  have optDepth : ∀ o : Option V, (∀ v, o = some v → v ∈ vertices) →
      depthOpt J o ≤ jungleDepth J vertices := by
    intro o hmem
    cases o with
    | none => simp [depthOpt]
    | some v => exact parentDepth_le_jungleDepth J vertices (hmem v rfl)
  have headerDepth : depthOpt J (headers target) ≤ jungleDepth J vertices :=
    optDepth _ (fun v _ => registered v)
  unfold chooseDeletionCost
  split
  · have seek := seekSteps_le J headers strict links (fun head => intervalAncestor J head source) (headers target)
    cases found : firstAncestorHeader J headers strict source target with
    | none => simp only [found]; omega
    | some head =>
      simp only [found]
      have := liftCost_le_depth J headers strict links vertices registered head source
      omega
  · split
    · omega
    · split
      · omega
      · have chain := headerChain_length_le J headers strict links source
        have seek := seekSteps_le J headers strict links (fun key => key ∈ headerChain J headers strict source)
          (some target)
        have e : depthOpt J (some target) = parentDepth J (some target) := rfl
        cases found : nearestCommonHeader J headers strict source target with
        | none => simp only [found]; omega
        | some head =>
          simp only [found]
          have := liftCost_le_depth J headers strict links vertices registered head source
          omega

/-- Charged cost of the classification and header selection of the non-tree deletion dispatcher
(`executeSourceDeletionMaintainedNonTree`): self and forward are constant, otherwise the selector. -/
def nonTreeDeleteCharge (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (source target : V) : Nat :=
  if source = target then 1
  else if classify J source target = .forward then 2
  else chooseDeletionCost J headers strict source target (sourceDeletionCross J source target)

/-- **`red:prop:cb` (i), deletions.**  Self, forward, and every deletion whose header selection finds no
header (`chooseDeletionHeader = none`: no loop is affected, and the existing frame leaves the state
unchanged) cost at most `3d + 2`. -/
theorem nonTreeDeleteCharge_le (J : Jungle V) (headers : V → Option V) (strict : StrictHeaders J headers)
    (links : ∀ v p, headers v = some p → J.Anc p v ∧ p ≠ v) (vertices : List V)
    (registered : ∀ node, node ∈ vertices) (source target : V) :
    nonTreeDeleteCharge J headers strict source target ≤ 3 * jungleDepth J vertices + 2 := by
  unfold nonTreeDeleteCharge
  split
  · omega
  · split
    · omega
    · have := chooseDeletionCost_le J headers strict links vertices registered source target
        (sourceDeletionCross J source target)
      omega

end LNF.Reducible
