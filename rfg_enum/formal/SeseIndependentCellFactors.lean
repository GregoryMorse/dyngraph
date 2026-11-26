module
public import SeseNormalizedBijectionCounts

@[expose] public section

/-! Fixed-partition SESE data factor into the actual flat skeleton and
independent blocks on the proper fibers. Each block header is already the
pointed partition's selected entry. The root fiber contributes no choice. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def SeseFixedHeaderBlock (V : Type u) (h : V) :=
  {pair : (V → V → Prop) × V //
    (∀ x, ¬ pair.1 x x) ∧ Strong pair.1 ∧
      ∀ root, T1T2Collapse (attachReturn pair.1 pair.2 h) root}

abbrev SeseProperPartitionAtom {h : V} (partition : PointedPartition V h) :=
  {q : SesePartitionAtom partition // q ≠ sesePartitionLabel partition h}

abbrev SesePartitionFiber {h : V} (partition : PointedPartition V h)
    (q : SesePartitionAtom partition) :=
  {x : V // sesePartitionLabel partition x = q}

def sesePartitionBlockHeader {h : V} (partition : PointedPartition V h)
    (q : SesePartitionAtom partition) : SesePartitionFiber partition q :=
  ⟨q.val, sese_partition_entry_label partition q⟩

def SeseIndependentBlocks {h : V} (partition : PointedPartition V h) :=
  ∀ q : SeseProperPartitionAtom partition,
    SeseFixedHeaderBlock (SesePartitionFiber partition q.val) (sesePartitionBlockHeader partition q.val)

def SeseIndependentCellFactors {h : V} (partition : PointedPartition V h) :=
  ValidFlatGraph (SesePartitionAtom partition) (sesePartitionRoot partition) ×
    SeseIndependentBlocks partition

def splitSeseIndependentBlock {h : V} {partition : PointedPartition V h}
    (data : SeseNormalizedCellData partition) (q : SeseProperPartitionAtom partition) :
    SeseFixedHeaderBlock (SesePartitionFiber partition q.val) (sesePartitionBlockHeader partition q.val) :=
  ⟨(inducedRelation data.val.1 (fun x => sesePartitionLabel partition x = q.val), data.val.2.1 q.val),
    (fun x edge => data.property.2.1 x.val edge),
    (fun a b => (reach_induced_iff a b).mpr
      (by
        have path := data.property.2.2.1 a.val b.val (a.property.trans b.property.symm)
        exact reach_mono (fun _ _ edge => ⟨edge.1.trans a.property, edge.2.1.trans a.property, edge.2.2⟩) path)),
    data.property.2.2.2 q.val q.property⟩

def splitSeseIndependentCells {h : V} {partition : PointedPartition V h}
    (data : SeseNormalizedCellData partition) : SeseIndependentCellFactors partition :=
  (data.val.2.2, splitSeseIndependentBlock data)

def seseIndependentInternal {h : V} {partition : PointedPartition V h}
    (blocks : SeseIndependentBlocks partition) (a b : V) : Prop :=
  ∃ q : SeseProperPartitionAtom partition,
    ∃ ha : sesePartitionLabel partition a = q.val,
    ∃ hb : sesePartitionLabel partition b = q.val,
      (blocks q).val.1 ⟨a, ha⟩ ⟨b, hb⟩

noncomputable def seseIndependentExit {h : V} {partition : PointedPartition V h}
    (blocks : SeseIndependentBlocks partition) (q : SesePartitionAtom partition) :
    SesePartitionFiber partition q := by
  classical
  exact if proper : q ≠ sesePartitionLabel partition h then (blocks ⟨q, proper⟩).val.2
    else ⟨h, (Classical.not_not.mp proper).symm⟩

theorem sese_independent_internal_getter {h : V} {partition : PointedPartition V h}
    (blocks : SeseIndependentBlocks partition) (q : SeseProperPartitionAtom partition) :
    inducedRelation (seseIndependentInternal blocks) (fun x => sesePartitionLabel partition x = q.val) =
      (blocks q).val.1 := by
  funext a b
  apply propext
  constructor
  · intro edge
    obtain ⟨other, ha, hb, edge⟩ := edge
    have same : other = q := Subtype.ext (ha.symm.trans a.property)
    subst other
    exact edge
  · intro edge
    exact ⟨q, a.property, b.property, edge⟩

theorem sese_independent_exit_getter {h : V} {partition : PointedPartition V h}
    (blocks : SeseIndependentBlocks partition) (q : SeseProperPartitionAtom partition) :
    seseIndependentExit blocks q.val = (blocks q).val.2 := by
  classical
  simp only [seseIndependentExit, dite_eq_left q.property]

noncomputable def joinSeseIndependentCells {h : V} {partition : PointedPartition V h}
    (factors : SeseIndependentCellFactors partition) : SeseNormalizedCellData partition := by
  refine ⟨(seseIndependentInternal factors.2, (seseIndependentExit factors.2, factors.1)), ?_, ?_, ?_, ?_⟩
  · intro a b edge
    obtain ⟨q, ha, hb, _⟩ := edge
    exact ha.trans hb.symm
  · intro a edge
    obtain ⟨q, ha, hb, edge⟩ := edge
    exact (factors.2 q).property.1 ⟨a, ha⟩ edge
  · intro a b same
    by_cases root : sesePartitionLabel partition a = sesePartitionLabel partition h
    · have ah := sese_partition_root_fiber partition a root
      have bh := sese_partition_root_fiber partition b (same.symm.trans root)
      subst a
      subst b
      exact Reach.refl
    · let q : SeseProperPartitionAtom partition := ⟨sesePartitionLabel partition a, root⟩
      exact reach_map Subtype.val (fun x y edge => ⟨x.property, y.property,
        q, x.property, y.property, edge⟩)
        ((factors.2 q).property.2.1 ⟨a, rfl⟩ ⟨b, same.symm⟩)
  · intro q proper
    change ∀ root, T1T2Collapse (attachReturn
      (inducedRelation (seseIndependentInternal factors.2) (fun x => sesePartitionLabel partition x = q))
      (seseIndependentExit factors.2 q) (sesePartitionBlockHeader partition q)) root
    rw [sese_independent_internal_getter factors.2 ⟨q, proper⟩,
      sese_independent_exit_getter factors.2 ⟨q, proper⟩]
    exact (factors.2 ⟨q, proper⟩).property.2.2

theorem sese_independent_join_split {h : V} {partition : PointedPartition V h}
    (data : SeseNormalizedCellData partition) :
    joinSeseIndependentCells (splitSeseIndependentCells data) = data := by
  apply Subtype.ext
  apply Prod.ext
  · funext a b
    apply propext
    constructor
    · intro edge
      obtain ⟨q, ha, hb, edge⟩ := edge
      exact edge
    · intro edge
      have same := data.property.1 a b edge
      have proper : sesePartitionLabel partition a ≠ sesePartitionLabel partition h := by
        intro root
        have ah := sese_partition_root_fiber partition a root
        have bh := sese_partition_root_fiber partition b (same.symm.trans root)
        exact data.property.2.1 a (bh.trans ah.symm ▸ edge)
      exact ⟨⟨sesePartitionLabel partition a, proper⟩, rfl, same.symm, edge⟩
  · apply Prod.ext
    · funext q
      classical
      by_cases proper : q ≠ sesePartitionLabel partition h
      · exact sese_independent_exit_getter _ ⟨q, proper⟩
      · apply Subtype.ext
        have same : q = sesePartitionLabel partition h := Classical.not_not.mp proper
        have old := sese_partition_root_fiber partition (data.val.2.1 q).val
          ((data.val.2.1 q).property.trans same)
        change (seseIndependentExit (splitSeseIndependentCells data).2 q).val = _
        simp only [seseIndependentExit, dite_eq_right proper]
        exact old.symm
    · rfl

theorem sese_independent_split_join {h : V} {partition : PointedPartition V h}
    (factors : SeseIndependentCellFactors partition) :
    splitSeseIndependentCells (joinSeseIndependentCells factors) = factors := by
  apply Prod.ext
  · rfl
  · funext q
    apply Subtype.ext
    exact Prod.ext (sese_independent_internal_getter factors.2 q)
      (sese_independent_exit_getter factors.2 q)

end ReducibleFlow.Formal

