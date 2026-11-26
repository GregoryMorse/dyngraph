module

public import LNF.JungleFacts

public section

/-! Partition algebra for the static reducible collapse. The representation
invariant is proved for the discrete partition and preserved by each merge.
Recorded-group laminarity is reduced to coarsening and header freshness;
the full reverse-preorder collapse still has to establish those stage facts. -/

set_option autoImplicit false

namespace LNF.Reducible

universe u
variable {V : Type u}

structure Partition (V : Type u) where
  owner : V → V
  idempotent : ∀ v, owner (owner v) = owner v

def discretePartition : Partition V where
  owner := id
  idempotent := fun _ => rfl

def Group (P : Partition V) (h v : V) : Prop := P.owner v = h

def Coarsens (P Q : Partition V) : Prop :=
  ∀ x y, P.owner x = P.owner y → Q.owner x = Q.owner y

theorem group_has_representative (P : Partition V) (v : V) :
    Group P (P.owner v) v ∧ Group P (P.owner v) (P.owner v) :=
  ⟨rfl, P.idempotent v⟩

theorem groups_disjoint (P : Partition V) (h k v : V)
    (left : Group P h v) (right : Group P k v) : h = k := left.symm.trans right

theorem coarsens_refl (P : Partition V) : Coarsens P P := fun _ _ same => same

theorem coarsens_trans {P Q R : Partition V} (pq : Coarsens P Q) (qr : Coarsens Q R) :
    Coarsens P R := fun x y same => qr x y (pq x y same)

theorem discrete_coarsens (P : Partition V) : Coarsens discretePartition P := by
  intro x y same
  change x = y at same
  rw [same]

variable [DecidableEq V]

@[expose] def Captured (P : Partition V) (h : V) (body : List V) (v : V) : Prop :=
  P.owner v = h ∨ P.owner v ∈ body

instance capturedDecidable (P : Partition V) (h : V) (body : List V) (v : V) :
    Decidable (Captured P h body v) :=
  inferInstanceAs (Decidable (P.owner v = h ∨ P.owner v ∈ body))

@[expose] def mergeOwner (P : Partition V) (h : V) (body : List V) (v : V) : V :=
  if Captured P h body v then h else P.owner v

theorem mergeOwner_at_header (P : Partition V) (h : V) (body : List V)
    (root : P.owner h = h) : mergeOwner P h body h = h := by
  simp [mergeOwner, Captured, root]

theorem mergeOwner_idempotent (P : Partition V) (h : V) (body : List V)
    (root : P.owner h = h) (v : V) :
    mergeOwner P h body (mergeOwner P h body v) = mergeOwner P h body v := by
  by_cases captured : Captured P h body v
  · have output : mergeOwner P h body v = h := by simp [mergeOwner, captured]
    rw [output]
    exact mergeOwner_at_header P h body root
  · have output : mergeOwner P h body v = P.owner v := by simp [mergeOwner, captured]
    have remains : ¬ Captured P h body (P.owner v) := by
      simpa [Captured, P.idempotent] using captured
    rw [output]
    simp [mergeOwner, remains, P.idempotent]

def mergePartition (P : Partition V) (h : V) (body : List V)
    (root : P.owner h = h) : Partition V where
  owner := mergeOwner P h body
  idempotent := mergeOwner_idempotent P h body root

theorem merged_group_exact (P : Partition V) (h : V) (body : List V)
    (root : P.owner h = h) (v : V) :
    Group (mergePartition P h body root) h v ↔ Captured P h body v := by
  change mergeOwner P h body v = h ↔ _
  by_cases captured : Captured P h body v
  · simp [mergeOwner, captured]
  · rw [mergeOwner, if_neg captured]
    constructor
    · intro same
      exact False.elim (captured (Or.inl same))
    · intro impossible
      exact False.elim (captured impossible)

theorem merged_surviving_group (P : Partition V) (h : V) (body : List V)
    (root : P.owner h = h) (k v : V) (different : k ≠ h) :
    Group (mergePartition P h body root) k v ↔ Group P k v ∧ k ∉ body := by
  change mergeOwner P h body v = k ↔ P.owner v = k ∧ k ∉ body
  by_cases captured : Captured P h body v
  · rw [mergeOwner, if_pos captured]
    constructor
    · intro same
      exact False.elim (different same.symm)
    · rintro ⟨same, excluded⟩
      rcases captured with atHead | inBody
      · exact False.elim (different (same.symm.trans atHead))
      · rw [same] at inBody
        exact False.elim (excluded inBody)
  · rw [mergeOwner, if_neg captured]
    constructor
    · intro same
      refine ⟨same, ?_⟩
      intro included
      exact captured (Or.inr (same.symm ▸ included))
    · intro result
      exact result.1

theorem merge_coarsens (P : Partition V) (h : V) (body : List V)
    (root : P.owner h = h) : Coarsens P (mergePartition P h body root) := by
  intro x y same
  change mergeOwner P h body x = mergeOwner P h body y
  simp only [mergeOwner, Captured, same]
  rfl

omit [DecidableEq V]

/-- A past group can never be partly captured by a later union of current groups. -/
theorem past_group_whole_or_disjoint (P Q : Partition V) (oldHead newHead : V)
    (body : List V) (later : Coarsens P Q) :
    (∀ v, Group P oldHead v → Captured Q newHead body v) ∨
    (∀ v, Group P oldHead v → ¬ Captured Q newHead body v) := by
  classical
  by_cases overlaps : ∃ v, Group P oldHead v ∧ Captured Q newHead body v
  · obtain ⟨w, inPast, captured⟩ := overlaps
    apply Or.inl
    intro v member
    have same : Q.owner v = Q.owner w := later v w (member.trans inPast.symm)
    unfold Captured at *
    rwa [same]
  · apply Or.inr
    intro v member captured
    exact overlaps ⟨v, member, captured⟩

/-- Header freshness makes every non-disjoint containment strict. -/
theorem past_group_strict_or_disjoint (P Q : Partition V) (oldHead newHead : V)
    (body : List V) (later : Coarsens P Q) (root : Q.owner newHead = newHead)
    (fresh : ¬ Group P oldHead newHead) :
    ((∀ v, Group P oldHead v → Captured Q newHead body v) ∧
      ∃ v, Captured Q newHead body v ∧ ¬ Group P oldHead v) ∨
    (∀ v, Group P oldHead v → ¬ Captured Q newHead body v) := by
  rcases past_group_whole_or_disjoint P Q oldHead newHead body later with subset | disjoint
  · exact Or.inl ⟨subset, newHead, Or.inl root, fresh⟩
  · exact Or.inr disjoint

theorem earlier_header_fresh (J : LNF.Jungle V) (P : Partition V) (oldHead newHead : V)
    (membersLater : ∀ v, Group P oldHead v → J.pre (some oldHead) ≤ J.pre (some v))
    (earlier : J.pre (some newHead) < J.pre (some oldHead)) :
    ¬ Group P oldHead newHead := by
  intro member
  have order := membersLater newHead member
  omega

end LNF.Reducible