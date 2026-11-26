module
public import SelfcoreChainEdgeCodes
public import SingleEntryInflationValidity
public import Region

@[expose] public section

/-! Independent one-level tower assembly: entries of FAT marked fibers retain
validity, and a flat outer level recovers exact physical deleted-header SCCs.
No validity or original hierarchy of the assembled graph is assumed. -/
namespace ReducibleFlow.Formal
universe u v
variable {V : Type u} {Q : Type v}

theorem single_entry_inflation_fat_entry_root_hu {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (data : SingleEntryInflationData outer label entry) (entryIn : ∀ q,label (entry q)=q)
    (loopless : Loopless outer) (strong : Strong outer) (q : Q) (valid : HUreducible outer q) :
    HUreducible (singleEntryInflationRelation data) (entry q) := by
  classical
  obtain ⟨A,outerSubset,outerAcyclic,outerBack⟩ := valid
  have allStrong := single_entry_inflation_strong data entryIn loopless strong
  refine ⟨singleEntryInflationForward data A,?_,single_entry_inflation_forward_acyclic data A outerSubset loopless outerAcyclic,?_⟩
  · intro a b edge
    rcases edge with ⟨_,retained⟩ | ⟨original,_⟩
    · exact Or.inl ((Classical.choose_spec (data.internal_hu (label a))).1 a b retained).2.2
    · exact original
  · intro a d edge omitted
    by_cases same : label a=label d
    · have missing : ¬ singleEntryInflationInnerForward data (label a) a d := fun retained => omitted (Or.inl ⟨same,retained⟩)
      have internal := (single_entry_inflation_internal_iff data a d).mp ⟨edge,same⟩
      have localDom := (Classical.choose_spec (data.internal_hu (label a))).2.2 a d ⟨rfl,same.symm,internal⟩ missing
      rw [← single_entry_inflation_fiber_relation data (label a)] at localDom
      have ports : ∀ x y, ¬ (label x=label a) → label y=label a → singleEntryInflationRelation data x y → y=entry (label a) := by
        intro x y outside inside arc
        exact (single_entry_inflation_common_entry data x y (fun equal => outside (equal.trans inside)) arc).trans (congrArg entry inside)
      by_cases rootFiber : label a=q
      · have lifted := local_dominates_at_entry ports rfl localDom
        exact (congrArg entry rootFiber) ▸ lifted
      · exact (region_dominates_iff ports (by simpa only [entryIn] using Ne.symm rootFiber) same.symm rfl
          (allStrong (entry q) (entry (label a)))).mpr localDom
    · have missing : ¬ A (label a) (label d) := fun retained => omitted (Or.inr ⟨edge,retained⟩)
      have outerEdge : outer (label a) (label d) := by
        rcases edge with internal | crossed
        · exact False.elim (same (data.internal_supported a d internal))
        · exact data.outgoing_supported a (label d) crossed.2.2
      have dom := outerBack _ _ outerEdge missing
      have targetEntry := single_entry_inflation_common_entry data a d same edge
      by_cases rootFiber : label d=q
      · exact Or.inl (targetEntry.trans (congrArg entry rootFiber))
      · exact targetEntry ▸ single_entry_inflation_entry_dominates_lift data (label d)
          (by simpa only [entryIn] using Ne.symm rootFiber) (by simpa only [entryIn] using dom)

theorem single_entry_inflation_fat_entry_root_validity_iff {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (data : SingleEntryInflationData outer label entry) (vertices : FiniteListing V)
    (entryIn : ∀ q,label (entry q)=q) (loopless : Loopless outer) (strong : Strong outer) (q : Q) :
    T1T2Collapse (singleEntryInflationRelation data) (entry q) ↔ T1T2Collapse outer q := by
  constructor
  · intro valid
    have projected := quotient_reducible vertices.elements vertices.complete (fun r => ⟨entry r,entryIn r⟩)
      (single_entry_inflation_strong_fibers data) (single_entry_inflation_strong data entryIn loopless strong (entry q)) valid
    simpa only [single_entry_inflation_quotient data entryIn loopless,entryIn] using projected
  · intro valid
    exact (finite_collapse_iff_hu vertices.elements vertices.complete
      (single_entry_inflation_strong data entryIn loopless strong (entry q))).mpr
      (single_entry_inflation_fat_entry_root_hu data entryIn loopless strong q (collapse_hu valid))

theorem single_entry_inflation_flat_level_deleted_scc_exact {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (data : SingleEntryInflationData outer label entry) (entryIn : ∀ q,label (entry q)=q)
    (root : Q) (singleton : ∀ a,label a=root → a=entry root)
    (flat : Acyclic (deleteVertex outer root)) (t a : V) :
    DeletedSCC (singleEntryInflationRelation data) (entry root) t a ↔ a≠entry root ∧ label t=label a := by
  have project : ∀ x y, deleteVertex (singleEntryInflationRelation data) (entry root) x y →
      label x=label y ∨ deleteVertex outer root (label x) (label y) := by
    intro x y edge
    by_cases same : label x=label y
    · exact Or.inl same
    · rcases edge.2.2 with inner | crossed
      · exact False.elim (same (data.internal_supported x y inner))
      · exact Or.inr ⟨fun eq => edge.1 (singleton x eq),fun eq => edge.2.1 (singleton y eq),
          data.outgoing_supported x (label y) crossed.2.2⟩
  constructor
  · rintro ⟨outside,forward,backward⟩
    exact ⟨outside,acyclic_reach_antisymm flat (reach_map_skipping label project forward) (reach_map_skipping label project backward)⟩
  · rintro ⟨outside,same⟩
    have noRoot : label a≠root := fun eq => outside (singleton a eq)
    have lift : ∀ x y,label x=label a → label y=label a →
        Reach (deleteVertex (singleEntryInflationRelation data) (entry root)) x y := by
      intro x y hx hy
      apply reach_mono (h := single_entry_inflation_strong_fibers data x y (hx.trans hy.symm))
      intro b c edge
      have bLabel : label b=label a := edge.1.trans hx
      have cLabel : label c=label a := edge.2.1.trans hx
      exact ⟨fun equal => noRoot (bLabel.symm.trans ((congrArg label equal).trans (entryIn root))),
        fun equal => noRoot (cLabel.symm.trans ((congrArg label equal).trans (entryIn root))),edge.2.2⟩
    exact ⟨outside,lift t a same rfl,lift a t rfl same⟩

theorem single_entry_inflation_flat_level_ALL_component_labels_exact
    {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (data : SingleEntryInflationData outer label entry) (entryIn : ∀ q,label (entry q)=q)
    (root : Q) (singleton : ∀ a,label a=root → a=entry root)
    (flat : Acyclic (deleteVertex outer root)) (a b : V) :
    componentOf (deleteVertex (singleEntryInflationRelation data) (entry root)) a=
      componentOf (deleteVertex (singleEntryInflationRelation data) (entry root)) b ↔ label a=label b := by
  rw [component_eq_iff]
  by_cases isRoot : b=entry root
  · subst b
    constructor
    · intro same
      have equal := deleted_root_component_singleton (sameSCC_symm same)
      exact congrArg label equal
    · intro same
      have equal := singleton a (same.trans (entryIn root))
      subst a
      exact sameSCC_refl _ _
  · exact ⟨fun same => (single_entry_inflation_flat_level_deleted_scc_exact data entryIn root singleton flat a b).mp ⟨isRoot,same⟩ |>.2,
      fun same => ((single_entry_inflation_flat_level_deleted_scc_exact data entryIn root singleton flat a b).mpr ⟨isRoot,same⟩).2⟩

end ReducibleFlow.Formal

