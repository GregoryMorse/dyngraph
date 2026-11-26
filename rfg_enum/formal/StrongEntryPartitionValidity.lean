module
public import SingleEntryInflationValidity

@[expose] public section

/-! Simultaneous common-entry quotient validity at EVERY cell entry,
including a nonsingleton root cell. Internal loops are permitted. This
interface applies to genuine deleted-header SCC partitions. -/
namespace ReducibleFlow.Formal
universe u v
variable {V : Type u} {Q : Type v}

structure StrongEntryPartition (E : V → V → Prop) (label : V → Q) (entry : Q → V) : Prop where
  entryIn : ∀ q, label (entry q) = q
  fibers : StrongFibers E label
  localHU : ∀ q, HUreducible (inside E (fun a => label a = q)) (entry q)
  commonEntry : ∀ a b, E a b → label a ≠ label b → b = entry (label b)

noncomputable def strongEntryInnerForward {E : V → V → Prop} {label : V → Q} {entry : Q → V}
    (partition : StrongEntryPartition E label entry) (q : Q) : V → V → Prop :=
  Classical.choose (partition.localHU q)

def strongEntryForward {E : V → V → Prop} {label : V → Q} {entry : Q → V}
    (partition : StrongEntryPartition E label entry) (A : Q → Q → Prop) (a b : V) : Prop :=
  (label a = label b ∧ strongEntryInnerForward partition (label a) a b) ∨ (E a b ∧ A (label a) (label b))

theorem strong_entry_forward_acyclic {E : V → V → Prop} {label : V → Q} {entry : Q → V}
    (partition : StrongEntryPartition E label entry) (A : Q → Q → Prop)
    (subset : ∀ q r, A q r → quotientRelation E label q r) (acyclic : Acyclic A) :
    Acyclic (strongEntryForward partition A) := by
  apply acyclic_fiber_assembly label acyclic
    (fun _ _ edge => edge.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2))
  intro a b edge same path
  have localEdge : strongEntryInnerForward partition (label a) a b := by
    rcases edge with inner | ⟨_, outer⟩
    · exact inner.2
    · exact False.elim ((subset _ _ outer).1 same)
  have localPath : Reach (strongEntryInnerForward partition (label a)) b a := by
    apply reach_mono ?_ path
    intro x y edge
    rcases edge.2.2 with inner | ⟨_, outer⟩
    · exact edge.1 ▸ inner.2
    · exact False.elim ((subset _ _ outer).1 (edge.1.trans edge.2.1.symm))
  exact (Classical.choose_spec (partition.localHU (label a))).2.1 a b localEdge localPath

theorem strong_entry_deleted_projection {E : V → V → Prop} {label : V → Q} {entry : Q → V}
    (partition : StrongEntryPartition E label entry) (q : Q) {root w : V}
    (outside : label root ≠ q) (path : Reach (deleteVertex E (entry q)) root w) :
    Reach (deleteVertex (quotientRelation E label) q) (label root) (label w) := by
  have project : ∀ v, Reach (deleteVertex E (entry q)) root v →
      label v ≠ q ∧ Reach (deleteVertex (quotientRelation E label) q) (label root) (label v) := by
    intro v reachable
    induction reachable with
    | refl => exact ⟨outside, .refl⟩
    | @tail a b _ edge ih =>
      have absent : label b ≠ q := by
        intro same
        have different : label a ≠ label b := fun eq => ih.1 (eq.trans same)
        exact edge.2.1 ((partition.commonEntry a b edge.2.2 different).trans (congrArg entry same))
      refine ⟨absent, ?_⟩
      by_cases same : label a = label b
      · exact same ▸ ih.2
      · exact .tail ih.2 ⟨ih.1, absent, same, a, b, rfl, rfl, edge.2.2⟩
  exact (project w path).2

theorem strong_entry_dominates_lift {E : V → V → Prop} {label : V → Q} {entry : Q → V}
    (partition : StrongEntryPartition E label entry) (q : Q) {root w : V}
    (outside : label root ≠ q)
    (dom : Dominates (quotientRelation E label) (label root) q (label w)) :
    Dominates E root (entry q) w := by
  rcases dom with same | same | noPath
  · exact False.elim (outside same.symm)
  · apply common_entry_dominates (S := fun a => label a = q) ?_ outside same.symm
    intro a b ha hb edge
    exact (partition.commonEntry a b edge (fun eq => ha (eq.trans hb))).trans (congrArg entry hb)
  · exact Or.inr (Or.inr (fun path => noPath (strong_entry_deleted_projection partition q outside path)))

/-- No singleton assumption at the chosen entry root. Its actual whole
internal HU cell supplies the omitted-edge domination conditions. -/
theorem strong_entry_partition_entry_hu {E : V → V → Prop} {label : V → Q} {entry : Q → V}
    (partition : StrongEntryPartition E label entry) (strong : Strong E) (q : Q)
    (valid : HUreducible (quotientRelation E label) q) : HUreducible E (entry q) := by
  classical
  obtain ⟨A, subset, acyclic, back⟩ := valid
  refine ⟨strongEntryForward partition A, ?_, strong_entry_forward_acyclic partition A subset acyclic, ?_⟩
  · intro a b edge
    rcases edge with inner | outer
    · exact ((Classical.choose_spec (partition.localHU (label a))).1 a b inner.2).2.2
    · exact outer.1
  · intro a b edge omitted
    by_cases same : label a = label b
    · have missing : ¬ strongEntryInnerForward partition (label a) a b :=
        fun retained => omitted (Or.inl ⟨same, retained⟩)
      have localDom := (Classical.choose_spec (partition.localHU (label a))).2.2 a b
        ⟨rfl, same.symm, edge⟩ missing
      have ports : ∀ x y, ¬ (label x = label a) → label y = label a → E x y → y = entry (label a) := by
        intro x y hx hy arc
        exact (partition.commonEntry x y arc (fun eq => hx (eq.trans hy))).trans (congrArg entry hy)
      by_cases rootCell : label a = q
      · have rootEq : entry (label a) = entry q := congrArg entry rootCell
        rw [rootEq] at localDom ports
        exact local_dominates_at_entry ports rfl localDom
      · exact (region_dominates_iff ports (by rw [partition.entryIn]; exact Ne.symm rootCell)
          same.symm rfl (strong (entry q) (entry (label a)))).mpr localDom
    · have missing : ¬ A (label a) (label b) := fun retained => omitted (Or.inr ⟨edge, retained⟩)
      have dom := back _ _ ⟨same, a, b, rfl, rfl, edge⟩ missing
      have target := partition.commonEntry a b edge same
      by_cases rootCell : label b = q
      · exact Or.inl (target.trans (congrArg entry rootCell))
      · have rooted : Dominates (quotientRelation E label) (label (entry q)) (label b) (label a) := by
          rw [partition.entryIn]; exact dom
        exact target ▸ strong_entry_dominates_lift partition (label b)
          (by rw [partition.entryIn]; exact Ne.symm rootCell) rooted

theorem strong_entry_partition_entry_validity_iff {E : V → V → Prop} {label : V → Q} {entry : Q → V}
    (vertices : FiniteListing V) (partition : StrongEntryPartition E label entry)
    (strong : Strong E) (q : Q) :
    T1T2Collapse E (entry q) ↔ T1T2Collapse (quotientRelation E label) q := by
  constructor
  · intro valid
    have result := quotient_reducible vertices.elements vertices.complete
      (fun r => ⟨entry r, partition.entryIn r⟩) partition.fibers (strong (entry q)) valid
    simpa only [partition.entryIn] using result
  · intro valid
    exact (finite_collapse_iff_hu vertices.elements vertices.complete (strong (entry q))).mpr
      (strong_entry_partition_entry_hu partition strong q (collapse_hu valid))

end ReducibleFlow.Formal

