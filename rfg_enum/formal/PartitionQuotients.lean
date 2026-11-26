module
public import UnpointedNormalForms
public import SinkHop

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def PartitionGraph (E : V → V → Prop) (R : Setoid V)
    (a b : Quotient R) : Prop :=
  a ≠ b ∧ ∃ x y, Quotient.mk R x = a ∧ Quotient.mk R y = b ∧ E x y

theorem partition_graph_mk_iff (E : V → V → Prop) (R : Setoid V) (a b : V) :
    PartitionGraph E R (Quotient.mk R a) (Quotient.mk R b) ↔ PartitionCross E R a b := by
  constructor
  · intro ⟨different, x, y, xa, yb, edge⟩
    exact ⟨fun same => different (Quotient.sound same), x, y,
      Quotient.exact xa, Quotient.exact yb, edge⟩
  · intro ⟨different, x, y, xa, yb, edge⟩
    exact ⟨fun same => different (Quotient.exact same), x, y,
      Quotient.sound xa, Quotient.sound yb, edge⟩

theorem partition_graph_loopless (E : V → V → Prop) (R : Setoid V) :
    Loopless (PartitionGraph E R) := fun _ edge => edge.1 rfl

theorem partition_graph_strong {E : V → V → Prop} (R : Setoid V) (strong : Strong E) :
    Strong (PartitionGraph E R) := by
  intro a b
  induction a using Quotient.inductionOn with
  | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
          apply reach_lift (Quotient.mk R) (path := strong a b)
          intro x y edge
          classical
          by_cases same : R.r x y
          · rw [Quotient.sound same]
            exact Reach.refl
          · exact reach_edge ((partition_graph_mk_iff E R x y).mpr
              (partition_cross_original same edge))

theorem partition_eligible_graph {E : V → V → Prop} {R : Setoid V} {p v : V} :
    PartitionEligible E R p v ↔
      UniquePredecessor (PartitionGraph E R) (Quotient.mk R p) (Quotient.mk R v) := by
  constructor
  · intro eligible
    refine ⟨(partition_graph_mk_iff E R p v).mpr eligible.1,
      fun same => eligible.1.1 (Quotient.exact same), ?_⟩
    intro x edge
    left
    induction x using Quotient.inductionOn with
    | h x => exact Quotient.sound (eligible.2 x ((partition_graph_mk_iff E R x v).mp edge))
  · intro predecessor
    refine ⟨(partition_graph_mk_iff E R p v).mp predecessor.1, ?_⟩
    intro x edge
    rcases predecessor.2.2 (Quotient.mk R x) ((partition_graph_mk_iff E R x v).mpr edge) with xp | xv
    · exact Quotient.exact xp
    · exact False.elim (edge.1 (Quotient.exact xv))

noncomputable def coarsenPartition (R S : Setoid V)
    (included : ∀ x y, R.r x y → S.r x y) : Quotient R → Quotient S :=
  Quotient.lift (Quotient.mk S) (fun _ _ same => Quotient.sound (included _ _ same))

noncomputable def mergeQuotientMap (R : Setoid V) (p v : V) :
    Quotient R → Quotient (mergePartition R p v) :=
  coarsenPartition R (mergePartition R p v) (fun _ _ same => Or.inl same)

theorem merge_quotient_map_injective_off_target (R : Setoid V) (p v : V)
    (a b : Quotient R) (notA : a ≠ Quotient.mk R v) (notB : b ≠ Quotient.mk R v)
    (same : mergeQuotientMap R p v a = mergeQuotientMap R p v b) : a = b := by
  induction a using Quotient.inductionOn with
  | h a =>
      induction b using Quotient.inductionOn with
      | h b =>
          have merged : (mergePartition R p v).r a b := Quotient.exact same
          apply Quotient.sound
          rcases merged with old | ⟨aGroup, bGroup⟩
          · exact old
          · rcases aGroup with ap | av
            · rcases bGroup with bp | bv
              · exact R.trans ap (R.symm bp)
              · exact False.elim (notB (Quotient.sound bv))
            · exact False.elim (notA (Quotient.sound av))

theorem merge_quotient_map_merge (R : Setoid V) (p v : V) (different : ¬ R.r p v)
    (a : Quotient R) :
    mergeQuotientMap R p v
        (mergeMap (Quotient.mk R p) (Quotient.mk R v)
          (fun same => different (Quotient.exact same)) a).val =
      mergeQuotientMap R p v a := by
  classical
  by_cases removed : a = Quotient.mk R v
  · subst a
    simp only [mergeMap_removed]
    exact Quotient.sound (merge_partition_pair R p v)
  · simp [mergeMap, removed]

noncomputable def mergeQuotientForward (R : Setoid V) (p v : V) :
    Survivors (Quotient.mk R v) → Quotient (mergePartition R p v) :=
  fun a => mergeQuotientMap R p v a.val

theorem merge_quotient_forward_injective (R : Setoid V) (p v : V)
    (a b : Survivors (Quotient.mk R v))
    (same : mergeQuotientForward R p v a = mergeQuotientForward R p v b) : a = b :=
  Subtype.ext (merge_quotient_map_injective_off_target R p v a.val b.val a.property b.property same)

theorem merge_quotient_forward_surjective (R : Setoid V) (p v : V) (different : ¬ R.r p v)
    (b : Quotient (mergePartition R p v)) : ∃ a, mergeQuotientForward R p v a = b := by
  induction b using Quotient.inductionOn with
  | h b =>
      exact ⟨mergeMap (Quotient.mk R p) (Quotient.mk R v)
        (fun same => different (Quotient.exact same)) (Quotient.mk R b),
        merge_quotient_map_merge R p v different (Quotient.mk R b)⟩

noncomputable def graphIsoOfBijective {E : V → V → Prop} {F : W → W → Prop}
    (f : V → W) (injective : ∀ a b, f a = f b → a = b)
    (onto : ∀ b, ∃ a, f a = b) (edges : ∀ a b, E a b ↔ F (f a) (f b)) : GraphIso E F where
  forward := f
  backward := fun b => Classical.choose (onto b)
  left_inverse := fun a => injective _ _ (Classical.choose_spec (onto (f a)))
  right_inverse := fun b => Classical.choose_spec (onto b)
  edge_iff := edges

theorem merge_quotient_edges (E : V → V → Prop) (R : Setoid V) (p v : V)
    (different : ¬ R.r p v) (a b : Survivors (Quotient.mk R v)) :
    withoutLoops (contractRelation (PartitionGraph E R) (Quotient.mk R p) (Quotient.mk R v)
      (fun same => different (Quotient.exact same))) a b ↔
    PartitionGraph E (mergePartition R p v)
      (mergeQuotientForward R p v a) (mergeQuotientForward R p v b) := by
  let neq : Quotient.mk R p ≠ Quotient.mk R v := fun same => different (Quotient.exact same)
  let merge := mergeMap (Quotient.mk R p) (Quotient.mk R v) neq
  have projected : ∀ x, mergeQuotientForward R p v (merge x) = mergeQuotientMap R p v x :=
    merge_quotient_map_merge R p v different
  constructor
  · intro ⟨distinct, x, y, edge, xa, yb⟩
    obtain ⟨_, s, t, sx, ty, original⟩ := edge
    refine ⟨fun same => distinct (merge_quotient_forward_injective R p v a b same), s, t, ?_, ?_, original⟩
    · exact (congrArg (mergeQuotientMap R p v) sx).trans ((projected x).symm.trans
        (congrArg (mergeQuotientForward R p v) xa))
    · exact (congrArg (mergeQuotientMap R p v) ty).trans ((projected y).symm.trans
        (congrArg (mergeQuotientForward R p v) yb))
  · intro ⟨distinct, s, t, sa, tb, original⟩
    have oldDifferent : ¬ R.r s t := by
      intro same
      exact distinct (sa.symm.trans ((Quotient.sound (Or.inl same :
        (mergePartition R p v).r s t)).trans tb))
    refine ⟨fun same => distinct (congrArg (mergeQuotientForward R p v) same),
      Quotient.mk R s, Quotient.mk R t,
      (partition_graph_mk_iff E R s t).mpr (partition_cross_original oldDifferent original), ?_, ?_⟩
    · exact merge_quotient_forward_injective R p v _ a ((projected _).trans sa)
    · exact merge_quotient_forward_injective R p v _ b ((projected _).trans tb)

/-- This is the actual T2 quotient graph, with only its generated loops
removed, not an abstract partition oracle. -/
noncomputable def mergeQuotientGraphIso (E : V → V → Prop) (R : Setoid V) (p v : V)
    (different : ¬ R.r p v) :
    GraphIso
      (withoutLoops (contractRelation (PartitionGraph E R) (Quotient.mk R p) (Quotient.mk R v)
        (fun same => different (Quotient.exact same))))
      (PartitionGraph E (mergePartition R p v)) :=
  graphIsoOfBijective (mergeQuotientForward R p v)
    (merge_quotient_forward_injective R p v)
    (merge_quotient_forward_surjective R p v different)
    (merge_quotient_edges E R p v different)

def discretePartition (V : Type u) : Setoid V where
  r := Eq
  iseqv := ⟨Eq.refl, Eq.symm, Eq.trans⟩

noncomputable def discretePartitionGraphIso (E : V → V → Prop) (loopless : Loopless E) :
    GraphIso E (PartitionGraph E (discretePartition V)) := by
  apply graphIsoOfBijective (Quotient.mk (discretePartition V))
  · intro a b same
    exact Quotient.exact same
  · intro b
    induction b using Quotient.inductionOn with
    | h b => exact ⟨b, rfl⟩
  · intro a b
    rw [partition_graph_mk_iff]
    constructor
    · intro edge
      refine ⟨?_, a, b, rfl, rfl, edge⟩
      intro same
      exact loopless a (same ▸ edge)
    · intro ⟨_, x, y, xa, yb, edge⟩
      exact xa ▸ yb ▸ edge

end ReducibleFlow.Formal

