module
public import PortalTargetSetCounting
public import FocusForestChartColors

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

noncomputable def portalTargetTag (up targeted : V → Prop) (v : V) : Bool × Bool :=
  (decide (up v), decide (targeted v))

theorem portal_target_tag_iff (up targeted : V → Prop) (v : V) (a b : Bool) :
    portalTargetTag up targeted v = (a,b) ↔
      (if a then up v else ¬ up v) ∧ (if b then targeted v else ¬ targeted v) := by
  cases a <;> cases b <;> simp [portalTargetTag]

noncomputable def portalTargetClassLabels (up targeted : V → Prop) (a b : Bool) :
    LabelIso (TagFiber (portalTargetTag up targeted) (a,b))
      {node : {v // if a then up v else ¬ up v} // if b then targeted node.val else ¬ targeted node.val} where
  forward := fun node => ⟨⟨node.val, ((portal_target_tag_iff up targeted node.val a b).mp node.property).1⟩,
    ((portal_target_tag_iff up targeted node.val a b).mp node.property).2⟩
  backward := fun node => ⟨node.val.val, (portal_target_tag_iff up targeted node.val.val a b).mpr
    ⟨node.val.property, node.property⟩⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := fun _ => Subtype.ext (Subtype.ext rfl)

theorem portal_target_class_restrict (vertices : FiniteListing V) (up targeted : V → Prop) (a b : Bool) :
    (tagFiberListing vertices (portalTargetTag up targeted) (a,b)).elements.length =
      selectionSize (subtypeListing vertices (fun v => if a then up v else ¬ up v)).elements
        (fun node => if b then targeted node.val else ¬ targeted node.val) := by
  let labels := portalTargetClassLabels up targeted a b
  rw [bijection_listing_length _ (subtypeListing (subtypeListing vertices (fun v => if a then up v else ¬ up v))
    (fun node => if b then targeted node.val else ¬ targeted node.val))
    labels.forward labels.backward labels.left_inverse labels.right_inverse, selection_size_listing]

def portalTargetClassPopulation (upSize otherSize inside outside : Nat) (color : Bool × Bool) : Nat :=
  match color with
  | (true,true) => inside
  | (true,false) => upSize - inside
  | (false,true) => outside
  | (false,false) => otherSize - outside

/-- All admissible targeted sets have exactly the same four class
sizes. This supplies compatible labelings without assuming them. -/
theorem portal_target_color_population (vertices : FiniteListing V) (up portals : V → Prop)
    (inside outside : Nat) (targeted : PortalTargetSet vertices up portals inside outside)
    (color : Bool × Bool) :
    (tagFiberListing vertices (portalTargetTag up targeted.val) color).elements.length =
      portalTargetClassPopulation (selectionSize vertices.elements up)
        (vertices.elements.length - selectionSize vertices.elements up) inside outside color := by
  rcases color with ⟨a,b⟩
  rw [portal_target_class_restrict]
  have complement := selection_size_complement vertices.elements up
  have otherSize : selectionSize vertices.elements (fun v => ¬ up v) =
      vertices.elements.length - selectionSize vertices.elements up := by omega
  cases a <;> cases b
  · change selectionSize (subtypeListing vertices (fun v => ¬ up v)).elements
      (fun node => ¬ targeted.val node.val) =
      vertices.elements.length - selectionSize vertices.elements up - outside
    have split := selection_size_complement (subtypeListing vertices (fun v => ¬ up v)).elements
      (fun node => targeted.val node.val)
    rw [targeted.property.2.2, selection_size_listing, otherSize] at split
    omega
  · exact targeted.property.2.2
  · change selectionSize (subtypeListing vertices up).elements (fun node => ¬ targeted.val node.val) =
      selectionSize vertices.elements up - inside
    have split := selection_size_complement (subtypeListing vertices up).elements (fun node => targeted.val node.val)
    rw [targeted.property.2.1, selection_size_listing] at split
    omega
  · exact targeted.property.2.1

theorem portal_target_color_sizes_equal (vertices : FiniteListing V) (up portals : V → Prop)
    (inside outside : Nat) (first second : PortalTargetSet vertices up portals inside outside)
    (color : Bool × Bool) :
    (tagFiberListing vertices (portalTargetTag up first.val) color).elements.length =
      (tagFiberListing vertices (portalTargetTag up second.val) color).elements.length := by
  rw [portal_target_color_population, portal_target_color_population]

end ReducibleFlow.Formal

