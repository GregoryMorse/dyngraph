module
public import SCCQuotient

@[expose] public section

/-! Region decomposition, with full SCCs and literal standalone
reducibility. The condensation is the canonical quotient, not guessed
partition data. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

structure SCCRegion (E : V → V → Prop) (root t h : V) : Prop where
  member : SameSCC E t h
  root_header : SameSCC E t root → h = root
  entry : ∀ u v, ¬ SameSCC E t u → SameSCC E t v → E u v → v = h
  reducible : T1T2Collapse (inducedRelation E (SameSCC E t)) ⟨h, member⟩

theorem hu_scc_regions {E : V → V → Prop} {root : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (flow : Flow E root) (hu : HUreducible E root) :
    ∀ t, ∃ h, SCCRegion E root t h := by
  classical
  intro t
  by_cases rootIn : SameSCC E t root
  · have entry : ∀ u v, ¬ SameSCC E t u → SameSCC E t v → E u v → v = root := by
      intro u v outside member edge
      have ru := flow u
      have ur := reach_trans (reach_edge edge) (reach_trans member.2 rootIn.1)
      exact False.elim (outside (sameSCC_trans rootIn ⟨ru, ur⟩))
    have localHu : HUreducible (inside E (SameSCC E t)) root :=
      hu_under_deletion (fun _ _ edge => edge.2.2) hu
    have localFlow : FlowOn E (SameSCC E t) root :=
      fun v hv => scc_class_strong rootIn hv
    exact ⟨root, rootIn, fun _ => rfl, entry,
      region_standalone_collapse vertices (fun v _ => complete v)
        ⟨root, rootIn⟩ localFlow localHu⟩
  · have same := scc_delete_outside rootIn
    have tr : t ≠ root := by
      intro eq
      subst t
      exact rootIn (sameSCC_refl E root)
    obtain ⟨h, member, _, entry⟩ :=
      hu_deleted_scc_unique_entry vertices complete flow hu tr
    rw [same] at member entry
    have localHu := hu_region_restriction hu entry rootIn (flow h)
    have localFlow : FlowOn E (SameSCC E t) h :=
      fun v hv => scc_class_strong member hv
    exact ⟨h, member, fun hr => False.elim (rootIn hr), entry,
      region_standalone_collapse vertices (fun v _ => complete v)
        ⟨h, member⟩ localFlow localHu⟩

theorem local_dominates_at_entry {E : V → V → Prop} {S : V → Prop} {root u v : V}
    (entry : ∀ a b, ¬ S a → S b → E a b → b = root) (hv : S v)
    (localDom : Dominates (inside E S) root u v) : Dominates E root u v := by
  apply dominates_iff_paths.mpr
  intro xs path
  exact dominates_iff_paths.mp localDom xs (path_inside_common_entry entry path hv)

theorem regions_hu {E : V → V → Prop} {root : V}
    (regions : ∀ t, ∃ h, SCCRegion E root t h) : HUreducible E root := by
  classical
  apply cycle_headers_hu
  intro a xs cycle
  obtain ⟨h, region⟩ := regions a
  have inClass : ∀ v, v ∈ xs → SameSCC E a v :=
    fun _ hv => closed_walk_same_scc cycle.walk hv
  have cover : ∀ v, v ∈ xs ++ [a] → SameSCC E a v := by
    intro v hv
    rcases (show v ∈ xs ∨ v = a by simpa using hv) with mem | eq
    · exact inClass v mem
    · subst v
      exact sameSCC_refl E a
  have localCycle : SimpleCycle (inside E (SameSCC E a)) a xs :=
    ⟨walk_inside_of_vertices cycle.walk cover, cycle.nonempty, cycle.nodup⟩
  have localHu := hu_from_induced ⟨h, region.member⟩ (collapse_hu region.reducible)
  obtain ⟨d, hd, dom⟩ := hu_has_cycle_headers localHu a xs localCycle
  refine ⟨d, hd, ?_⟩
  intro v hv
  by_cases rootIn : SameSCC E a root
  · have header := region.root_header rootIn
    subst h
    exact local_dominates_at_entry region.entry (inClass v hv) (dom v hv)
  · exact local_dominates_ambient region.entry rootIn (inClass v hv) (dom v hv)

theorem region_decomposition {E : V → V → Prop} {root : V}
    (vertices : List V) (complete : ∀ v, v ∈ vertices) (flow : Flow E root) :
    T1T2Collapse E root ↔ ∀ t, ∃ h, SCCRegion E root t h :=
  ⟨fun reducible => hu_scc_regions vertices complete flow (collapse_hu reducible),
    fun regions => hu_collapse_bounded vertices.length V E root vertices
      (Nat.le_refl _) complete flow (regions_hu regions)⟩

theorem region_header_unique {E : V → V → Prop} {root t h k : V}
    (flow : Flow E root) (left : SCCRegion E root t h) (right : SCCRegion E root t k) :
    h = k := by
  classical
  by_cases rootIn : SameSCC E t root
  · exact (left.root_header rootIn).trans (right.root_header rootIn).symm
  · exact common_entry_unique rootIn left.member (flow h) left.entry right.entry

theorem region_root_no_entry {E : V → V → Prop} {root t u v : V}
    (flow : Flow E root) (rootIn : SameSCC E t root)
    (outside : ¬ SameSCC E t u) (insideSCC : SameSCC E t v) : ¬ E u v := by
  have ru : ¬ SameSCC E root u :=
    fun h => outside (sameSCC_trans rootIn h)
  have rv := sameSCC_trans (sameSCC_symm rootIn) insideSCC
  exact root_component_no_entry flow ru rv

end ReducibleFlow.Formal

