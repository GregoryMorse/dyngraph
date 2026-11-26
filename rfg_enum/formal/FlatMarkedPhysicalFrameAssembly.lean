module
public import FlatMarkedIndependentShellFrame
public import FlatMarkedShellDataRecovery
public import GraphRelabeling

@[expose] public section

/-! Full independent shell assembly on its original physical label frame.
Graph flatness/strongness and reverse mark validity are proved, not code fields. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

abbrev flatMarkedFramePortal {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    (allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) : FlatMarkedAllocationCone allocation.tag :=
  ⟨x, Or.inl ((firstPortal x).mpr rfl)⟩

abbrev flatMarkedFrameEntry {vertices : FiniteListing V} {h : V} {k g : Nat} {groups : List Nat}
    (allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)) : FlatMarkedAllocationCore allocation.tag :=
  ⟨h, Or.inl ((allocation.entry h).mpr rfl)⟩

abbrev FlatMarkedPhysicalFrameShell {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    (allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups))
    (firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x) (focus : FlatMarkedAllocationCore allocation.tag) :=
  FlatMarkedShellData (FlatMarkedAllocationCone allocation.tag) (FlatMarkedAllocationLimbo allocation.tag)
    (FlatMarkedAllocationCore allocation.tag) (flatMarkedFramePortal allocation firstPortal)
    (flatMarkedFrameEntry allocation) focus

def flatMarkedPhysicalFrameRelation {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) : V → V → Prop :=
  transportedRelation (flatMarkedAllocationShellLabels allocation.tag) (flatMarkedShellRelation data)

noncomputable def flatMarkedPhysicalFrameGraphIso {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) :
    GraphIso (flatMarkedShellRelation data) (flatMarkedPhysicalFrameRelation data) :=
  transportedRelationIso (flatMarkedAllocationShellLabels allocation.tag) (flatMarkedShellRelation data)

theorem flat_marked_physical_frame_all_cells {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus)
    (a b : Sum (FlatMarkedAllocationCone allocation.tag)
      (Sum (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedAllocationCore allocation.tag))) :
    flatMarkedPhysicalFrameRelation data
      ((flatMarkedAllocationShellLabels allocation.tag).forward a)
      ((flatMarkedAllocationShellLabels allocation.tag).forward b) ↔ flatMarkedShellRelation data a b :=
  ((flatMarkedPhysicalFrameGraphIso data).edge_iff a b).symm

noncomputable def flatMarkedPhysicalFrameGraph (vertices : FiniteListing V) {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) : FlatStrongGraph V h := by
  let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
  let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
  let iso := flatMarkedPhysicalFrameGraphIso data
  have root : iso.forward (.inr (.inr (flatMarkedFrameEntry allocation))) = h := rfl
  refine ⟨flatMarkedPhysicalFrameRelation data, graph_iso_strong iso (flat_marked_shell_assembly_strong cones limbos data), ?_, ?_⟩
  · have flat := graph_iso_acyclic (iso.deleted (.inr (.inr (flatMarkedFrameEntry allocation))))
      (flat_marked_shell_assembly_flat data)
    rw [root] at flat
    exact flat
  · intro v edge
    have original := (iso.symm.edge_iff v v).mp edge
    exact flat_marked_shell_assembly_loopless data (iso.backward v) original

theorem flat_marked_physical_frame_portal_valid (vertices : FiniteListing V) {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) :
    T1T2Collapse (flatMarkedPhysicalFrameGraph vertices data).val x := by
  let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
  let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
  let cores := subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
  let iso := flatMarkedPhysicalFrameGraphIso data
  have valid := flat_marked_shell_portal_valid cones limbos cores data
  have hu := iso_hu iso (collapse_hu valid)
  have physical : iso.forward (.inl (flatMarkedFramePortal allocation firstPortal)) = x := rfl
  rw [physical] at hu
  exact (finite_collapse_iff_hu vertices.elements vertices.complete
    ((flatMarkedPhysicalFrameGraph vertices data).property.1 x)).mpr hu

theorem flat_marked_physical_frame_shell_injective {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (first second : FlatMarkedPhysicalFrameShell allocation firstPortal focus)
    (same : flatMarkedPhysicalFrameRelation first = flatMarkedPhysicalFrameRelation second) : first = second := by
  apply flat_marked_shell_assembly_injective
  exact (transported_relation_roundtrip (flatMarkedAllocationShellLabels allocation.tag)
    (flatMarkedShellRelation first)).symm.trans
    ((congrArg (transportedRelation (flatMarkedAllocationShellLabels allocation.tag).symm) same).trans
      (transported_relation_roundtrip (flatMarkedAllocationShellLabels allocation.tag) (flatMarkedShellRelation second)))

theorem flat_marked_physical_frame_core_region {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) (v : V) :
    DeletedSCC (flatMarkedPhysicalFrameRelation data) x h v ↔
      allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3) := by
  let iso := flatMarkedPhysicalFrameGraphIso data
  let labels := flatMarkedAllocationShellLabels allocation.tag
  have onPart : ∀ part,
      DeletedSCC (flatMarkedPhysicalFrameRelation data) x h (labels.forward part) ↔
        allocation.tag (labels.forward part) = none ∨ ∃ n, allocation.tag (labels.forward part) = some (n + 3) := by
    intro part
    have scc := iso_scc_iff (iso.deleted (.inl (flatMarkedFramePortal allocation firstPortal)))
      (a := .inr (.inr (flatMarkedFrameEntry allocation))) (b := part)
    have neq : part ≠ .inl (flatMarkedFramePortal allocation firstPortal) ↔ labels.forward part ≠ x := by
      constructor
      · intro different same
        apply different
        exact iso_injective iso same
      · intro different same
        apply different
        exact congrArg labels.forward same
    have transported : DeletedSCC (flatMarkedShellRelation data) (.inl (flatMarkedFramePortal allocation firstPortal))
        (.inr (.inr (flatMarkedFrameEntry allocation))) part ↔
        DeletedSCC (flatMarkedPhysicalFrameRelation data) x h (labels.forward part) :=
      and_congr neq scc
    rw [← transported, flat_marked_shell_core_region_recovery]
    rcases part with c | (l | p)
    · have zeroOrOne := c.property
      change (∃ p, Sum.inl c = Sum.inr (Sum.inr p)) ↔ allocation.tag c.val = none ∨ ∃ n, allocation.tag c.val = some (n + 3)
      rcases zeroOrOne with zero | one
      · simp [zero]
      · simp [one]
    · have two := l.property
      change (∃ p, Sum.inr (Sum.inl l) = Sum.inr (Sum.inr p)) ↔ allocation.tag l.val = none ∨ ∃ n, allocation.tag l.val = some (n + 3)
      simp [two]
    · exact ⟨fun _ => p.property, fun _ => ⟨p, rfl⟩⟩
  have recovered := onPart (labels.backward v)
  simpa only [labels.right_inverse] using recovered

theorem flat_marked_physical_frame_cone_region (vertices : FiniteListing V) {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) (v : V) :
    DominatorCone (flatMarkedPhysicalFrameRelation data) h x v ↔
      allocation.tag v = some 0 ∨ allocation.tag v = some 1 := by
  let iso := flatMarkedPhysicalFrameGraphIso data
  let labels := flatMarkedAllocationShellLabels allocation.tag
  let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
  have onPart : ∀ part,
      DominatorCone (flatMarkedPhysicalFrameRelation data) h x (labels.forward part) ↔
        allocation.tag (labels.forward part) = some 0 ∨ allocation.tag (labels.forward part) = some 1 := by
    intro part
    have transported := iso_dominates_iff iso
      (root := .inr (.inr (flatMarkedFrameEntry allocation))) (x := .inl (flatMarkedFramePortal allocation firstPortal)) (v := part)
    change Dominates (flatMarkedPhysicalFrameRelation data) h x (labels.forward part) ↔ _
    change Dominates (flatMarkedShellRelation data) (.inr (.inr (flatMarkedFrameEntry allocation)))
      (.inl (flatMarkedFramePortal allocation firstPortal)) part ↔
      Dominates (flatMarkedPhysicalFrameRelation data) h x (labels.forward part) at transported
    rw [← transported]
    change DominatorCone (flatMarkedShellRelation data) (.inr (.inr (flatMarkedFrameEntry allocation)))
      (.inl (flatMarkedFramePortal allocation firstPortal)) part ↔ _
    rw [flat_marked_shell_cone_region_recovery limbos]
    rcases part with c | (l | p)
    · exact ⟨fun _ => c.property, fun _ => ⟨c, rfl⟩⟩
    · change (∃ c, Sum.inr (Sum.inl l) = Sum.inl c) ↔ allocation.tag l.val = some 0 ∨ allocation.tag l.val = some 1
      simp [l.property]
    · change (∃ c, Sum.inr (Sum.inr p) = Sum.inl c) ↔ allocation.tag p.val = some 0 ∨ allocation.tag p.val = some 1
      rcases p.property with empty | ⟨n, high⟩
      · simp [empty]
      · simp [high]
  have recovered := onPart (labels.backward v)
  simpa only [labels.right_inverse] using recovered

theorem flat_marked_physical_frame_limbo_region (vertices : FiniteListing V) {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) (v : V) :
    FlatMarkedLimboRegion (flatMarkedPhysicalFrameRelation data) h x v ↔ allocation.tag v = some 2 := by
  rw [FlatMarkedLimboRegion, flat_marked_physical_frame_cone_region vertices data v,
    flat_marked_physical_frame_core_region data v]
  cases hit : allocation.tag v with
  | none => simp
  | some n =>
    cases n with
    | zero => simp
    | succ n => cases n with
      | zero => simp
      | succ n => cases n with
        | zero => simp
        | succ n => simp

end ReducibleFlow.Formal

