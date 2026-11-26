module
public import NumericPopulationCompositions

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {A : Type u}

/-- Filter a concrete finite listing without a classical decision
procedure. Membership proofs erase, leaving only the Boolean filter. -/
def computableSubtypeListing (source : FiniteListing A) (allowed : A → Prop)
    [DecidablePred allowed] : FiniteListing {a : A // allowed a} where
  elements := (source.elements.filter (fun a => decide (allowed a))).attach.map (fun a =>
    (⟨a.val, by
      have hit : decide (allowed a.val) = true := (List.mem_filter.mp a.property).2
      exact of_decide_eq_true hit⟩ : {a : A // allowed a}))
  nodup := by
    have filtered := source.nodup.filter (fun a => decide (allowed a))
    have attached : (source.elements.filter (fun a => decide (allowed a))).attach.Nodup := by
      have mapped : ((source.elements.filter (fun a => decide (allowed a))).attach.map Subtype.val).Nodup := by
        rw [List.attach_map_subtype_val]
        exact filtered
      exact List.Pairwise.of_map Subtype.val (fun first second different same =>
        different (congrArg Subtype.val same)) mapped
    apply List.Pairwise.map _ _ attached
    intro first second different same
    apply different
    exact Subtype.ext (congrArg (fun a : {a : A // allowed a} => a.val) same)
  complete a := by
    have member : a.val ∈ source.elements.filter (fun a => decide (allowed a)) :=
      List.mem_filter.mpr ⟨source.complete a.val, decide_eq_true a.property⟩
    exact List.mem_map.mpr ⟨⟨a.val, member⟩, List.mem_attach _ _, Subtype.ext rfl⟩

theorem computable_subtype_listing_values (source : FiniteListing A)
    (allowed : A → Prop) [DecidablePred allowed] :
    (computableSubtypeListing source allowed).elements.map Subtype.val =
      source.elements.filter (fun a => decide (allowed a)) := by
  simp only [computableSubtypeListing, List.map_map]
  exact List.attach_map_subtype_val _

end ReducibleFlow.Formal

