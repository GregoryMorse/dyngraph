module
public import SingleEntryInflationData

@[expose] public section

/-! Global inflation validity derived from independent pointed internal
HU graphs and the actual core HU graph.  Assembled h-validity is a
conclusion; it is never required to choose the local certificates. -/
namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

noncomputable def singleEntryInflationInnerForward {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry)
    (q : Q) : V → V → Prop := Classical.choose (data.internal_hu q)

def singleEntryInflationForward {outer : Q → Q → Prop} {label : V → Q} {entry : Q → V}
    (data : SingleEntryInflationData outer label entry) (A : Q → Q → Prop) (a b : V) : Prop :=
  (label a = label b ∧ singleEntryInflationInnerForward data (label a) a b) ∨
    (singleEntryInflationRelation data a b ∧ A (label a) (label b))

theorem single_entry_inflation_fiber_relation {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry) (q : Q) :
    inside (singleEntryInflationRelation data) (fun a => label a = q) =
      inside data.internal (fun a => label a = q) := by
  funext a b
  apply propext
  constructor
  · rintro ⟨ha, hb, edge⟩
    exact ⟨ha, hb, (single_entry_inflation_internal_iff data a b).mp ⟨edge, ha.trans hb.symm⟩⟩
  · rintro ⟨ha, hb, edge⟩
    exact ⟨ha, hb, Or.inl edge⟩

theorem single_entry_inflation_forward_acyclic {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry)
    (A : Q → Q → Prop) (subset : ∀ q r, A q r → outer q r)
    (loopless : ∀ q, ¬ outer q q) (acyclic : Acyclic A) :
    Acyclic (singleEntryInflationForward data A) := by
  have project : ∀ a b, singleEntryInflationForward data A a b →
      label a = label b ∨ A (label a) (label b) :=
    fun _ _ edge => edge.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  apply acyclic_fiber_assembly label acyclic project
  intro a b edge same path
  have retained : singleEntryInflationInnerForward data (label a) a b := by
    rcases edge with localArc | ⟨_, outerArc⟩
    · exact localArc.2
    · exact False.elim (loopless (label a) (by
        have old := subset (label a) (label b) outerArc
        rw [← same] at old
        exact old))
  have localPath : Reach (singleEntryInflationInnerForward data (label a)) b a := by
    apply reach_mono ?_ path
    intro x y edge
    rcases edge.2.2 with localArc | ⟨_, outerArc⟩
    · exact edge.1 ▸ localArc.2
    · exact False.elim (loopless (label x) (by
        have old := subset (label x) (label y) outerArc
        rw [← edge.1.trans edge.2.1.symm] at old
        exact old))
  exact (Classical.choose_spec (data.internal_hu (label a))).2.1 a b retained localPath

theorem single_entry_inflation_deleted_entry_projection {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry)
    (q : Q) {root w : V}
    (outside : label root ≠ q)
    (path : Reach (deleteVertex (singleEntryInflationRelation data) (entry q)) root w) :
    Reach (deleteVertex outer q) (label root) (label w) := by
  have project : ∀ v, Reach (deleteVertex (singleEntryInflationRelation data) (entry q)) root v →
      label v ≠ q ∧ Reach (deleteVertex outer q) (label root) (label v) := by
    intro v reachable
    induction reachable with
    | refl => exact ⟨outside, .refl⟩
    | @tail a b pre edge ih =>
      have absent : label b ≠ q := by
        intro eq
        have different : label a ≠ label b := fun same => ih.1 (same.trans eq)
        have entered := single_entry_inflation_common_entry data a b different edge.2.2
        exact edge.2.1 (entered.trans (congrArg entry eq))
      refine ⟨absent, ?_⟩
      by_cases same : label a = label b
      · exact same ▸ ih.2
      · rcases edge.2.2 with internal | crossed
        · exact False.elim (same (data.internal_supported a b internal))
        · exact .tail ih.2 ⟨ih.1, absent, data.outgoing_supported a (label b) crossed.2.2⟩
  exact (project w path).2

theorem single_entry_inflation_entry_dominates_lift {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry)
    (q : Q) {root w : V} (outside : label root ≠ q)
    (dom : Dominates outer (label root) q (label w)) :
    Dominates (singleEntryInflationRelation data) root (entry q) w := by
  rcases dom with same | same | noPath
  · exact False.elim (outside same.symm)
  · have ports : ∀ a b, ¬ (label a = q) → label b = q →
        singleEntryInflationRelation data a b → b = entry q := by
      intro a b ha hb edge
      exact (single_entry_inflation_common_entry data a b (fun eq => ha (eq.trans hb)) edge).trans
        (congrArg entry hb)
    exact common_entry_dominates ports outside same.symm
  · exact Or.inr (Or.inr (fun path =>
      noPath (single_entry_inflation_deleted_entry_projection data q outside path)))

/-- The genuine global HU partition comes from independent local W-type
constituents and the core.  The protected root has its original singleton fiber. -/
theorem single_entry_inflation_hu {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry)
    (entryIn : ∀ q, label (entry q) = q) (loopless : ∀ q, ¬ outer q q) (strong : Strong outer)
    (root : V) (singleton : ∀ w, label w = label root → w = root)
    (valid : HUreducible outer (label root)) : HUreducible (singleEntryInflationRelation data) root := by
  classical
  obtain ⟨A, outerSubset, outerAcyclic, outerBack⟩ := valid
  have allStrong := single_entry_inflation_strong data entryIn loopless strong
  refine ⟨singleEntryInflationForward data A, ?_,
    single_entry_inflation_forward_acyclic data A outerSubset loopless outerAcyclic, ?_⟩
  · intro a b edge
    rcases edge with ⟨_, retained⟩ | ⟨original, _⟩
    · exact Or.inl ((Classical.choose_spec (data.internal_hu (label a))).1 a b retained).2.2
    · exact original
  · intro a d edge omitted
    by_cases same : label a = label d
    · by_cases rootFiber : label a = label root
      · have aEq := singleton a rootFiber
        have dEq := singleton d (same.symm.trans rootFiber)
        rw [aEq, dEq]
        exact dominates_root _ _ _
      · have missing : ¬ singleEntryInflationInnerForward data (label a) a d :=
          fun retained => omitted (Or.inl ⟨same, retained⟩)
        have internal := (single_entry_inflation_internal_iff data a d).mp ⟨edge, same⟩
        have localDom := (Classical.choose_spec (data.internal_hu (label a))).2.2 a d
          ⟨rfl, same.symm, internal⟩ missing
        rw [← single_entry_inflation_fiber_relation data (label a)] at localDom
        have ports : ∀ x y, ¬ (label x = label a) → label y = label a →
            singleEntryInflationRelation data x y → y = entry (label a) := by
          intro x y hx hy arc
          exact (single_entry_inflation_common_entry data x y (fun eq => hx (eq.trans hy)) arc).trans
            (congrArg entry hy)
        exact (region_dominates_iff ports (Ne.symm rootFiber) same.symm rfl
          (allStrong root (entry (label a)))).mpr localDom
    · have missing : ¬ A (label a) (label d) := fun retained => omitted (Or.inr ⟨edge, retained⟩)
      have outerEdge : outer (label a) (label d) := by
        rcases edge with internal | crossed
        · exact False.elim (same (data.internal_supported a d internal))
        · exact data.outgoing_supported a (label d) crossed.2.2
      have dom := outerBack _ _ outerEdge missing
      have targetEntry := single_entry_inflation_common_entry data a d same edge
      by_cases rootFiber : label d = label root
      · have targetRoot : d = root := targetEntry.trans
          ((congrArg entry rootFiber).trans (singleton (entry (label root)) (entryIn _)))
        exact Or.inl targetRoot
      · exact targetEntry ▸ single_entry_inflation_entry_dominates_lift data (label d)
          (Ne.symm rootFiber) dom

theorem single_entry_inflation_reducible {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry)
    (vertices : FiniteListing V) (entryIn : ∀ q, label (entry q) = q)
    (loopless : ∀ q, ¬ outer q q) (strong : Strong outer)
    (root : V) (singleton : ∀ w, label w = label root → w = root)
    (valid : T1T2Collapse outer (label root)) : T1T2Collapse (singleEntryInflationRelation data) root :=
  (finite_collapse_iff_hu vertices.elements vertices.complete
    (single_entry_inflation_strong data entryIn loopless strong root)).mpr
    (single_entry_inflation_hu data entryIn loopless strong root singleton (collapse_hu valid))

/-- Both directions at every protected physical root, with no assembled
validity premise in the reverse construction. -/
theorem single_entry_inflation_root_validity_iff {outer : Q → Q → Prop}
    {label : V → Q} {entry : Q → V} (data : SingleEntryInflationData outer label entry)
    (vertices : FiniteListing V) (entryIn : ∀ q, label (entry q) = q)
    (loopless : ∀ q, ¬ outer q q) (strong : Strong outer)
    (root : V) (singleton : ∀ w, label w = label root → w = root) :
    T1T2Collapse (singleEntryInflationRelation data) root ↔ T1T2Collapse outer (label root) := by
  constructor
  · intro valid
    have onto : ∀ q, ∃ a, label a = q := fun q => ⟨entry q, entryIn q⟩
    have result := quotient_reducible vertices.elements vertices.complete onto
      (single_entry_inflation_strong_fibers data)
      (single_entry_inflation_strong data entryIn loopless strong root) valid
    simpa only [single_entry_inflation_quotient data entryIn loopless] using result
  · exact single_entry_inflation_reducible data vertices entryIn loopless strong root singleton

end ReducibleFlow.Formal

