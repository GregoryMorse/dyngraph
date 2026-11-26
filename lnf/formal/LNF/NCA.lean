module

public import LNF.DFS

public section

/-! A total reference construction of the unique NCA on a registered jungle.
This scan specifies the interface; the shipped parent-walk implementation
and its depth charge require their separate backend refinement. -/

set_option autoImplicit false

namespace LNF

open ReducibleFlow.Formal

universe u
variable {V : Type u}

@[expose] def treeInterval (J : Jungle V) (a b : Option V) : Prop :=
  J.pre a ≤ J.pre b ∧ J.post b ≤ J.post a

instance treeIntervalDecidable (J : Jungle V) (a b : Option V) :
    Decidable (treeInterval J a b) :=
  inferInstanceAs (Decidable (J.pre a ≤ J.pre b ∧ J.post b ≤ J.post a))

@[expose] def CommonInterval (J : Jungle V) (a b h : Option V) : Prop :=
  treeInterval J h a ∧ treeInterval J h b

instance commonIntervalDecidable (J : Jungle V) (a b h : Option V) :
    Decidable (CommonInterval J a b h) :=
  inferInstanceAs (Decidable (treeInterval J h a ∧ treeInterval J h b))

@[expose] def ncaScan (J : Jungle V) (a b : Option V) : List V → Option V → Option V
  | [], best => best
  | v :: rest, best =>
    if CommonInterval J a b (some v) ∧ J.pre best ≤ J.pre (some v)
    then ncaScan J a b rest (some v)
    else ncaScan J a b rest best

theorem ncaScan_spec (J : Jungle V) (a b : Option V) (vertices : List V)
    (best : Option V) (common : CommonInterval J a b best) :
    CommonInterval J a b (ncaScan J a b vertices best) ∧
    J.pre best ≤ J.pre (ncaScan J a b vertices best) ∧
    ∀ v, v ∈ vertices → CommonInterval J a b (some v) →
      J.pre (some v) ≤ J.pre (ncaScan J a b vertices best) := by
  induction vertices generalizing best with
  | nil =>
    simp only [ncaScan]
    exact ⟨common, Nat.le_refl _, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons v rest ih =>
    by_cases choose : CommonInterval J a b (some v) ∧ J.pre best ≤ J.pre (some v)
    · simp only [ncaScan, if_pos choose]
      have tailSpec := ih (some v) choose.1
      refine ⟨tailSpec.1, Nat.le_trans choose.2 tailSpec.2.1, ?_⟩
      intro w present commonW
      rcases List.mem_cons.mp present with same | earlier
      · subst w
        exact tailSpec.2.1
      · exact tailSpec.2.2 w earlier commonW
    · simp only [ncaScan, if_neg choose]
      have tailSpec := ih best common
      refine ⟨tailSpec.1, tailSpec.2.1, ?_⟩
      intro w present commonW
      rcases List.mem_cons.mp present with same | earlier
      · subst w
        have smaller : ¬ J.pre best ≤ J.pre (some v) :=
          fun wouldChoose => choose ⟨commonW, wouldChoose⟩
        exact Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge smaller)) tailSpec.2.1
      · exact tailSpec.2.2 w earlier commonW

@[expose] def CommonAncestor (J : Jungle V) (a b : V) (h : Option V) : Prop :=
  Reach (parentEdge J.parent) h (some a) ∧ Reach (parentEdge J.parent) h (some b)

@[expose] def NCASpec (J : Jungle V) (a b : V) (h : Option V) : Prop :=
  CommonAncestor J a b h ∧
    ∀ g, CommonAncestor J a b g → Reach (parentEdge J.parent) g h

theorem commonAncestor_iff_interval (J : Jungle V) (a b : V) (h : Option V) :
    CommonAncestor J a b h ↔ CommonInterval J (some a) (some b) h := by
  constructor
  · intro member
    exact ⟨(J.ancestry_intervals _ _).mp member.1,
      (J.ancestry_intervals _ _).mp member.2⟩
  · intro member
    exact ⟨(J.ancestry_intervals _ _).mpr member.1,
      (J.ancestry_intervals _ _).mpr member.2⟩

@[expose] def nca (J : Jungle V) (vertices : List V) (a b : V) : Option V :=
  ncaScan J (some a) (some b) vertices none

theorem nca_correct (J : Jungle V) (vertices : List V)
    (registered : ∀ v, v ∈ vertices) (a b : V) :
    NCASpec J a b (nca J vertices a b) := by
  have rootCommon : CommonInterval J (some a) (some b) none :=
    (commonAncestor_iff_interval J a b none).mp ⟨J.spans a, J.spans b⟩
  have scan := ncaScan_spec J (some a) (some b) vertices none rootCommon
  have outputCommon : CommonAncestor J a b (nca J vertices a b) :=
    (commonAncestor_iff_interval J a b _).mpr scan.1
  refine ⟨outputCommon, ?_⟩
  intro g commonG
  have upper : J.pre g ≤ J.pre (nca J vertices a b) := by
    cases g with
    | none => exact scan.2.1
    | some v =>
      exact scan.2.2 v (registered v)
        ((commonAncestor_iff_interval J a b (some v)).mp commonG)
  rcases tree_ancestors_comparable J commonG.1 outputCommon.1 with direct | reversed
  · exact direct
  · have lower := ((J.ancestry_intervals _ _).mp reversed).1
    have same := J.pre_injective g (nca J vertices a b) (Nat.le_antisymm upper lower)
    rw [same]
    exact Reach.refl

theorem nca_unique (J : Jungle V) (a b : V) {h k : Option V}
    (hs : NCASpec J a b h) (ks : NCASpec J a b k) : h = k := by
  apply J.pre_injective
  exact Nat.le_antisymm
    ((J.ancestry_intervals _ _).mp (ks.2 h hs.1)).1
    ((J.ancestry_intervals _ _).mp (hs.2 k ks.1)).1

end LNF
