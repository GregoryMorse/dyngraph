module
public import FiniteCounting
public import GraphIso

@[expose] public section

/-! Unpointed contraction states retain the partition of the original
labels. Arcs are the actual original arcs crossing two partition cells;
generated diagonal arcs are discarded. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def PartitionCross (E : V → V → Prop) (R : Setoid V) (a b : V) : Prop :=
  ¬ R.r a b ∧ ∃ x y, R.r x a ∧ R.r y b ∧ E x y

def PartitionEligible (E : V → V → Prop) (R : Setoid V) (p v : V) : Prop :=
  PartitionCross E R p v ∧ ∀ x, PartitionCross E R x v → R.r x p

def MergeGroup (R : Setoid V) (p v x : V) : Prop := R.r x p ∨ R.r x v

def MergeRelation (R : Setoid V) (p v x y : V) : Prop :=
  R.r x y ∨ (MergeGroup R p v x ∧ MergeGroup R p v y)

theorem merge_group_equiv {R : Setoid V} {p v x y : V}
    (same : R.r x y) (member : MergeGroup R p v y) : MergeGroup R p v x := by
  rcases member with first | second
  · exact Or.inl (R.trans same first)
  · exact Or.inr (R.trans same second)

def mergePartition (R : Setoid V) (p v : V) : Setoid V where
  r := MergeRelation R p v
  iseqv := ⟨fun x => Or.inl (R.refl x),
    (fun same => by
      rcases same with old | group
      · exact Or.inl (R.symm old)
      · exact Or.inr ⟨group.2, group.1⟩),
    (fun first second => by
      rcases first with old | group
      · rcases second with old' | group'
        · exact Or.inl (R.trans old old')
        · exact Or.inr ⟨merge_group_equiv old group'.1, group'.2⟩
      · rcases second with old' | group'
        · exact Or.inr ⟨group.1, merge_group_equiv (R.symm old') group.2⟩
        · exact Or.inr ⟨group.1, group'.2⟩)⟩

theorem merge_partition_old (R : Setoid V) (p v : V) {x y : V}
    (same : R.r x y) : (mergePartition R p v).r x y := Or.inl same

theorem merge_partition_pair (R : Setoid V) (p v : V) :
    (mergePartition R p v).r p v := Or.inr ⟨Or.inl (R.refl p), Or.inr (R.refl v)⟩

theorem merge_partition_least (R S : Setoid V) (p v : V)
    (old : ∀ x y, R.r x y → S.r x y) (pair : S.r p v) :
    ∀ x y, (mergePartition R p v).r x y → S.r x y := by
  intro x y same
  rcases same with original | ⟨first, second⟩
  · exact old x y original
  · have toP : ∀ z, MergeGroup R p v z → S.r z p := by
      intro z member
      rcases member with zp | zv
      · exact old z p zp
      · exact S.trans (old z v zv) (S.symm pair)
    exact S.trans (toP x first) (S.symm (toP y second))

theorem partition_ext {R S : Setoid V} (same : ∀ x y, R.r x y ↔ S.r x y) : R = S := by
  have relations : R.r = S.r := funext (fun x => funext (fun y => propext (same x y)))
  cases R
  cases S
  cases relations
  rfl

theorem merge_partition_commute (R : Setoid V) (p v q w : V) :
    mergePartition (mergePartition R p v) q w =
      mergePartition (mergePartition R q w) p v := by
  apply partition_ext
  intro x y
  constructor
  · apply merge_partition_least
    · apply merge_partition_least
      · intro a b same
        exact Or.inl (Or.inl same)
      · exact merge_partition_pair _ _ _
    · exact Or.inl (merge_partition_pair _ _ _)
  · apply merge_partition_least
    · apply merge_partition_least
      · intro a b same
        exact Or.inl (Or.inl same)
      · exact merge_partition_pair _ _ _
    · exact Or.inl (merge_partition_pair _ _ _)

theorem partition_cross_congr {E : V → V → Prop} {R : Setoid V} {a b c d : V}
    (first : R.r a c) (second : R.r b d) :
    PartitionCross E R a b ↔ PartitionCross E R c d := by
  constructor
  · intro ⟨different, x, y, xa, yb, edge⟩
    exact ⟨fun same => different (R.trans first (R.trans same (R.symm second))),
      x, y, R.trans xa first, R.trans yb second, edge⟩
  · intro ⟨different, x, y, xc, yd, edge⟩
    exact ⟨fun same => different (R.trans (R.symm first) (R.trans same second)),
      x, y, R.trans xc (R.symm first), R.trans yd (R.symm second), edge⟩

theorem partition_cross_original {E : V → V → Prop} {R : Setoid V} {a b : V}
    (different : ¬ R.r a b) (edge : E a b) : PartitionCross E R a b :=
  ⟨different, a, b, R.refl a, R.refl b, edge⟩

theorem merged_partition_cross {E : V → V → Prop} {R : Setoid V} {p v a b : V}
    (edge : PartitionCross E R a b) (different : ¬ (mergePartition R p v).r a b) :
    PartitionCross E (mergePartition R p v) a b := by
  obtain ⟨_, x, y, xa, yb, original⟩ := edge
  exact ⟨different, x, y, Or.inl xa, Or.inl yb, original⟩

theorem partition_eligible_same_target {E : V → V → Prop} {R : Setoid V} {p v q w : V}
    (first : PartitionEligible E R p v) (second : PartitionEligible E R q w)
    (targets : R.r v w) : R.r p q :=
  second.2 p ((partition_cross_congr (R.refl p) targets).mp first.1)

def PartitionStep (E : V → V → Prop) (R S : Setoid V) : Prop :=
  ∃ p v, PartitionEligible E R p v ∧ S = mergePartition R p v

end ReducibleFlow.Formal

