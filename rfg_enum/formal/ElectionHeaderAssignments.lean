module
public import ElectionComponentFibers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev ComponentHeaderAssignment (E : V → V → Prop) := ∀ C : Component E, {v : V // componentOf E v = C}

structure ElectionHeaderConditions (E : V → V → Prop) (election : HeaderElection E)
    (header : ComponentHeaderAssignment E) : Prop where
  collapse : ∀ C, T1T2Collapse (componentRelation E C) (header C)
  real_entry : ∀ a b, E a b → componentOf E a ≠ componentOf E b → b = (header (componentOf E b)).val
  elected : ∀ C : SourceComponent E, (header C.val).val = (election C).val

theorem election_region_member_iff (E : V → V → Prop) (election : HeaderElection E)
    (C : Component E) (t : V) (representative : componentOf E t = C) (v : V) :
    SameSCC (electionRelation E election) (some t) (some v) ↔ componentOf E v = C :=
  (election_real_scc_iff E election t v).trans
    (component_eq_iff.symm.trans ⟨fun same => same.symm.trans representative,
      fun member => representative.trans member.symm⟩)

theorem election_header_real_region (vertices : FiniteListing V) (E : V → V → Prop)
    (election : HeaderElection E) (header : ComponentHeaderAssignment E)
    (conditions : ElectionHeaderConditions E election header) (t : V) :
    SCCRegion (electionRelation E election) none (some t) (some (header (componentOf E t)).val) where
  member := (election_region_member_iff E election (componentOf E t) t rfl _).mpr (header (componentOf E t)).property
  root_header member := False.elim (election_real_not_root_scc E election t member)
  entry u v outside member edge := by
    cases v with
    | none => exact False.elim (election_real_not_root_scc E election t member)
    | some v =>
      have component : componentOf E v = componentOf E t :=
        (election_region_member_iff E election (componentOf E t) t rfl v).mp member
      cases u with
      | none =>
        obtain ⟨C, selected⟩ := edge
        have classEq : C.val = componentOf E t := (election C).property.symm.trans ((congrArg (componentOf E) selected).trans component)
        have same := selected.symm.trans ((conditions.elected C).symm.trans
          (congrArg (fun C => (header C).val) classEq))
        exact congrArg some same
      | some u =>
        have different : componentOf E u ≠ componentOf E v := by
          intro same
          exact outside ((election_region_member_iff E election (componentOf E t) t rfl u).mpr (same.trans component))
        have target := conditions.real_entry u v edge different
        exact congrArg some (target.trans (congrArg (fun C => (header C).val) component))
  reducible := (election_component_collapse_iff vertices E election (componentOf E t) t rfl
    (header (componentOf E t))).mp (conditions.collapse (componentOf E t))

theorem election_headers_imply_reducible (vertices : FiniteListing V) (E : V → V → Prop)
    (election : HeaderElection E) (header : ComponentHeaderAssignment E)
    (conditions : ElectionHeaderConditions E election header) : T1T2Collapse (electionRelation E election) none := by
  apply (region_decomposition (optionListing vertices).elements (optionListing vertices).complete
    (election_virtual_flow vertices E election)).mpr
  intro v
  cases v with
  | none => exact ⟨none, election_virtual_root_region E election⟩
  | some v => exact ⟨some (header (componentOf E v)).val, election_header_real_region vertices E election header conditions v⟩

theorem election_reducible_supplies_headers (vertices : FiniteListing V) (E : V → V → Prop)
    (election : HeaderElection E) (collapse : T1T2Collapse (electionRelation E election) none) :
    ∃ header : ComponentHeaderAssignment E, ElectionHeaderConditions E election header := by
  classical
  have regions := (region_decomposition (optionListing vertices).elements (optionListing vertices).complete
    (election_virtual_flow vertices E election)).mp collapse
  let representative := fun C : Component E => Classical.choose (component_representative E C)
  have represents : ∀ C, componentOf E (representative C) = C := fun C => Classical.choose_spec (component_representative E C)
  have available : ∀ C : Component E, ∃ h : {v : V // componentOf E v = C},
      SCCRegion (electionRelation E election) none (some (representative C)) (some h.val) := by
    intro C
    obtain ⟨h, region⟩ := regions (some (representative C))
    obtain ⟨a, equal, _⟩ := election_real_reach_core E election region.member.1
    subst h
    have member := (election_region_member_iff E election C (representative C) (represents C) a).mp region.member
    exact ⟨⟨a, member⟩, region⟩
  let header : ComponentHeaderAssignment E := fun C => Classical.choose (available C)
  have region : ∀ C, SCCRegion (electionRelation E election) none (some (representative C)) (some (header C).val) :=
    fun C => Classical.choose_spec (available C)
  refine ⟨header, ?_, ?_, ?_⟩
  · intro C
    exact (election_component_collapse_iff vertices E election C (representative C) (represents C) (header C)).mpr (region C).reducible
  · intro a b edge different
    have outside : ¬ SameSCC (electionRelation E election) (some (representative (componentOf E b))) (some a) :=
      fun same => different ((election_region_member_iff E election (componentOf E b)
        (representative (componentOf E b)) (represents (componentOf E b)) a).mp same)
    have member := (election_region_member_iff E election (componentOf E b)
      (representative (componentOf E b)) (represents (componentOf E b)) b).mpr rfl
    exact Option.some.inj ((region (componentOf E b)).entry (some a) (some b) outside member edge)
  · intro C
    have outside := election_real_not_root_scc E election (representative C.val)
    have member := (election_region_member_iff E election C.val (representative C.val) (represents C.val) (election C).val).mpr (election C).property
    exact (Option.some.inj ((region C.val).entry none (some (election C).val) outside member ⟨C, rfl⟩)).symm

theorem election_reducible_iff_headers (vertices : FiniteListing V) (E : V → V → Prop)
    (election : HeaderElection E) :
    T1T2Collapse (electionRelation E election) none ↔
      ∃ header : ComponentHeaderAssignment E, ElectionHeaderConditions E election header :=
  ⟨election_reducible_supplies_headers vertices E election,
    fun ⟨header, conditions⟩ => election_headers_imply_reducible vertices E election header conditions⟩

end ReducibleFlow.Formal

