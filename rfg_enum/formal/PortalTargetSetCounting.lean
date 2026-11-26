module
public import CoverDegreeCounting
public import ProductCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

/-- Literal targeted sets containing every portal, with prescribed
targeted populations inside the fixed UP set and its complement. -/
def PortalTargetSet (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat) :=
  {targeted : V → Prop // (∀ v, portals v → targeted v) ∧
    selectionSize (subtypeListing vertices up).elements (fun v => targeted v.val) = inside ∧
    selectionSize (subtypeListing vertices (fun v => ¬ up v)).elements (fun v => targeted v.val) = outside}

noncomputable def portalTargetSetListing (vertices : FiniteListing V) (up portals : V → Prop)
    (inside outside : Nat) : FiniteListing (PortalTargetSet vertices up portals inside outside) :=
  subtypeListing (predicateListing vertices.elements vertices.complete) _

abbrev PortalTargetParts (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat) :=
  DegreeCover (subtypeListing vertices up) (fun v => portals v.val) inside ×
    DegreeCover (subtypeListing vertices (fun v => ¬ up v)) (fun v => portals v.val) outside

def portalTargetSetSplit (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat)
    (targeted : PortalTargetSet vertices up portals inside outside) :
    PortalTargetParts vertices up portals inside outside :=
  (⟨⟨fun v => targeted.val v.val, fun v required => targeted.property.1 v.val required⟩, targeted.property.2.1⟩,
    ⟨⟨fun v => targeted.val v.val, fun v required => targeted.property.1 v.val required⟩, targeted.property.2.2⟩)

noncomputable def portalTargetSetJoin (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat)
    (parts : PortalTargetParts vertices up portals inside outside) :
    PortalTargetSet vertices up portals inside outside := by
  let targeted := fun v => if member : up v then parts.1.val.val ⟨v, member⟩ else parts.2.val.val ⟨v, member⟩
  have first : (fun v : {v // up v} => targeted v.val) = parts.1.val.val := by
    funext v
    dsimp only [targeted]
    rw [dif_pos v.property]
  have second : (fun v : {v // ¬ up v} => targeted v.val) = parts.2.val.val := by
    funext v
    dsimp only [targeted]
    rw [dif_neg v.property]
  refine ⟨targeted, ?_, ?_, ?_⟩
  · intro v required
    dsimp only [targeted]
    by_cases member : up v
    · rw [dif_pos member]
      exact parts.1.val.property ⟨v, member⟩ required
    · rw [dif_neg member]
      exact parts.2.val.property ⟨v, member⟩ required
  · rw [first]
    exact parts.1.property
  · rw [second]
    exact parts.2.property

theorem portal_target_join_split (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat)
    (targeted : PortalTargetSet vertices up portals inside outside) :
    portalTargetSetJoin vertices up portals inside outside
      (portalTargetSetSplit vertices up portals inside outside targeted) = targeted := by
  apply Subtype.ext
  funext v
  by_cases member : up v <;> simp [portalTargetSetJoin, portalTargetSetSplit]

theorem portal_target_split_join (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat)
    (parts : PortalTargetParts vertices up portals inside outside) :
    portalTargetSetSplit vertices up portals inside outside
      (portalTargetSetJoin vertices up portals inside outside parts) = parts := by
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    funext v
    simp [portalTargetSetSplit, portalTargetSetJoin, v.property]
  · apply Subtype.ext
    apply Subtype.ext
    funext v
    simp [portalTargetSetSplit, portalTargetSetJoin, v.property]

/-- Two independent forced-subset choices give the portal filter's two
binomial factors. Impossible lower indices have zero count explicitly. -/
theorem portal_target_set_count (vertices : FiniteListing V) (up portals : V → Prop) (inside outside : Nat) :
    finiteCardinality ⟨portalTargetSetListing vertices up portals inside outside⟩ =
      (if selectionSize (subtypeListing vertices up).elements (fun v => portals v.val) ≤ inside then
        Binomial ((subtypeListing vertices up).elements.length -
          selectionSize (subtypeListing vertices up).elements (fun v => portals v.val))
          (inside - selectionSize (subtypeListing vertices up).elements (fun v => portals v.val)) else 0) *
      (if selectionSize (subtypeListing vertices (fun v => ¬ up v)).elements (fun v => portals v.val) ≤ outside then
        Binomial ((subtypeListing vertices (fun v => ¬ up v)).elements.length -
          selectionSize (subtypeListing vertices (fun v => ¬ up v)).elements (fun v => portals v.val))
          (outside - selectionSize (subtypeListing vertices (fun v => ¬ up v)).elements (fun v => portals v.val)) else 0) := by
  let first := degreeCoverListing (subtypeListing vertices up) (fun v => portals v.val) inside
  let second := degreeCoverListing (subtypeListing vertices (fun v => ¬ up v)) (fun v => portals v.val) outside
  rw [cardinality_bijection _ ⟨productListing first second⟩
    (portalTargetSetSplit vertices up portals inside outside) (portalTargetSetJoin vertices up portals inside outside)
    (portal_target_join_split vertices up portals inside outside) (portal_target_split_join vertices up portals inside outside),
    cardinality_product ⟨first⟩ ⟨second⟩ ⟨productListing first second⟩]
  rw [degree_cover_count, degree_cover_count]

/-- The two upper indices are literally |X|-p_X and c-|X|-p_not_X,
as in the displayed portal formula of the manuscript. -/
theorem portal_target_set_count_by_sizes (vertices : FiniteListing V) (up portals : V → Prop)
    (inside outside : Nat) :
    finiteCardinality ⟨portalTargetSetListing vertices up portals inside outside⟩ =
      (if selectionSize (subtypeListing vertices up).elements (fun v => portals v.val) ≤ inside then
        Binomial (selectionSize vertices.elements up -
          selectionSize (subtypeListing vertices up).elements (fun v => portals v.val))
          (inside - selectionSize (subtypeListing vertices up).elements (fun v => portals v.val)) else 0) *
      (if selectionSize (subtypeListing vertices (fun v => ¬ up v)).elements (fun v => portals v.val) ≤ outside then
        Binomial (vertices.elements.length - selectionSize vertices.elements up -
          selectionSize (subtypeListing vertices (fun v => ¬ up v)).elements (fun v => portals v.val))
          (outside - selectionSize (subtypeListing vertices (fun v => ¬ up v)).elements (fun v => portals v.val)) else 0) := by
  rw [portal_target_set_count, selection_size_listing, selection_size_listing]
  have split := selection_size_complement vertices.elements up
  have complement : selectionSize vertices.elements (fun v => ¬ up v) =
      vertices.elements.length - selectionSize vertices.elements up := by omega
  rw [complement]

theorem portal_target_set_count_underflow (vertices : FiniteListing V) (up portals : V → Prop)
    (inside outside : Nat)
    (impossible : ¬ selectionSize (subtypeListing vertices up).elements (fun v => portals v.val) ≤ inside ∨
      ¬ selectionSize (subtypeListing vertices (fun v => ¬ up v)).elements (fun v => portals v.val) ≤ outside) :
    finiteCardinality ⟨portalTargetSetListing vertices up portals inside outside⟩ = 0 := by
  rw [portal_target_set_count]
  rcases impossible with first | second
  · rw [if_neg first, Nat.zero_mul]
  · rw [if_neg second, Nat.mul_zero]

theorem portal_target_set_count_overflow (vertices : FiniteListing V) (up portals : V → Prop)
    (inside outside : Nat)
    (impossible : (subtypeListing vertices up).elements.length < inside ∨
      (subtypeListing vertices (fun v => ¬ up v)).elements.length < outside) :
    finiteCardinality ⟨portalTargetSetListing vertices up portals inside outside⟩ = 0 := by
  apply cardinality_empty
  intro targeted
  have first := selection_size_bound (subtypeListing vertices up).elements (fun v => targeted.val v.val)
  have second := selection_size_bound (subtypeListing vertices (fun v => ¬ up v)).elements
    (fun v => targeted.val v.val)
  rw [targeted.property.2.1] at first
  rw [targeted.property.2.2] at second
  rcases impossible with tooMany | tooMany <;> omega

end ReducibleFlow.Formal

