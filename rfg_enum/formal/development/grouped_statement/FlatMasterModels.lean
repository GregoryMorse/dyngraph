module
public import RefinedDagModels
public import FlatMarkedWholeShapeSum
public import PopulationSums

/-! The flat two-header master sum in ordinary finite-sum coordinates.
All shell profiles, label allocations and source/sink factors are explicit;
no supplied count table or shell-validity oracle is an argument. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open scoped BigOperators
open Classical
universe u

/-- A terminal core has at least one label; its count comes from the
explicit source/sink-refined acyclic-graph recurrence. -/
def flatMasterCore : Nat → Nat
  | 0 => 0
  | n+1 => (flatStrongFormula n).toNat

/-- A cone has a prescribed unique source and arbitrary sink-cover bits. -/
def flatMasterCone (n : Nat) : Nat :=
  (∑ degree ∈ Finset.range (n+1), ∑ sinks ∈ Finset.range (n+1),
    singleSourceTable n degree sinks * (2^(n-sinks) : Nat)).toNat

/-- Every limbo source is hit from the permitted pool; every limbo sink
shoots the next focus. Other incoming and outgoing bits are unrestricted. -/
def flatMasterLimbo (size pool : Nat) : Nat :=
  ∑ sources ∈ Finset.range (size+1), ∑ sinks ∈ Finset.range (size+1),
    (dagTable size sources sinks).toNat * 2^(size-sinks) *
      (2^pool-1)^sources * 2^(pool*(size-sources))

/-- Empty limbo forces at least one portal hit; nonempty limbo does not. -/
def flatMasterShell (cone limbo pool : Nat) : Nat :=
  flatMasterCone cone * flatMasterLimbo limbo pool *
    (2^pool - if limbo=0 then 1 else 0)

/-- Deeper limbo labels, but not deeper cone labels, remain in this pool. -/
def flatMasterProduct (core : Nat) : List (Nat × Nat) → Nat
  | [] => flatMasterCore core
  | (cone,limbo)::rest => flatMasterProduct core rest *
      flatMasterShell (1+cone) limbo (core+(rest.map Prod.snd).sum)

/-- Sequential multinomial allocation, with zero for an impossible part. -/
def flatMasterMultinomial : Nat → List Nat → Nat
  | _, [] => 1
  | total, first::rest => total.choose first * flatMasterMultinomial (total-first) rest

/-- Proper first portal and header are distinguished; later portals are
ordinary singleton groups and the terminal core reserves its header. -/
def flatMasterGroups (profile : List (Nat × Nat)) (core : Nat) : List Nat :=
  List.casesOn profile [core-1] (fun first rest =>
    [first.1,first.2] ++ rest.flatMap (fun pair => [1,pair.1,pair.2]) ++ [core-1])

/-- Complete decreasing profile grammar, including the terminal empty
profile. Each step consumes a portal and its cone/limbo populations. -/
def flatMasterTails : Nat → List (List (Nat × Nat) × Nat)
  | 0 => []
  | remaining+1 => ([],remaining+1) :: (List.range remaining).flatMap (fun cone =>
      (List.range (remaining-cone)).flatMap (fun limbo =>
        (flatMasterTails (remaining-cone-limbo)).map
          (fun rest => ((cone,limbo)::rest.1,rest.2))))
termination_by remaining => remaining

/-- A proper second header needs a nonempty shell profile. -/
def flatMasterProfiles (size : Nat) : List (List (Nat × Nat) × Nat) :=
  (flatMasterTails size).filter (fun profile => !profile.1.isEmpty)

/-- The complete flat two-header sum, not a truncation or stored sequence. -/
def flatMaster (size : Nat) : Nat :=
  ((flatMasterProfiles size).map (fun profile =>
    flatMasterMultinomial (size-2) (flatMasterGroups profile.1 profile.2) *
      flatMasterProduct profile.2 profile.1)).sum

/-- Actual loopless flat strong graphs valid at the prescribed second
header. The entry and second header need not be encoded by special labels. -/
abbrev FlatMasterGraphs (V : Type u) (entry second : V) :=
  {graph : FlatStrongGraph V entry // T1T2Collapse graph.val second}

/-- The master formula and its complete profile and shell factors. -/
structure FlatMasterSpecification : Prop where
  profiles : ∀ size profile core, (profile,core) ∈ flatMasterProfiles size ↔
    profile ≠ [] ∧ 0<core ∧ size=core+(profile.map (fun pair => 1+pair.1+pair.2)).sum
  unique : ∀ size, (flatMasterProfiles size).Nodup
  allocation : ∀ size profile core, (profile,core) ∈ flatMasterProfiles size →
    flatMasterMultinomial (size-2) (flatMasterGroups profile core) *
      ((flatMasterGroups profile core).map Nat.factorial).prod = (size-2).factorial
  count : ∀ (V : Type u) (vertices : FiniteListing V) (entry second : V), second ≠ entry →
    Nat.card (FlatMasterGraphs V entry second) = flatMaster vertices.elements.length
  limbo : ∀ size pool, Nat.card (FlatMarkedLimboData (Fin size) (Fin pool)) = flatMasterLimbo size pool
  cone : ∀ size, Nat.card (FlatMarkedConeData (Sum Unit (Fin size)) (.inl ())) = flatMasterCone (size+1)
  empty : flatMaster 0 = 0 ∧ flatMaster 1 = 0

end ReducibleFlow.Statement
