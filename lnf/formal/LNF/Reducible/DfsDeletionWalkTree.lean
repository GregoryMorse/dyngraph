module

public import LNF.Reducible.DfsDeletionWalkMark
public import LNF.Reducible.DfsDeletionRose

public section

/-! The oracle walk's call tree.  `walkT`/`blockT` run the same recursion as `walkW`/`blockW` but
    return the tree of calls; its Euler tour is exactly the walk's event list and the marked lists
    agree.  So `T_W` (parents, ordered kids) is read off a rose tree whose tour is `walkEv`. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

@[expose] def blockT (c : Cfg W) (inC : W → Bool) : Nat → W → List W → List (RT W) × List W
  | 0, _, M => ([], M)
  | n + 1, z, M =>
    let r := blkL inC (blockT c inC n) (c.gsucc z) (z :: M)
    ([RT.node z r.1], r.2)

@[expose] def walkT (c : Cfg W) (I : WIn W) (nb : Nat) : Nat → W → List W → List (RT W) × List W
  | 0, _, M => ([], M)
  | n + 1, q, M =>
    let r1 := seqL (walkT c I nb n) (kidsBefore c I q) M
    let r2 := blkL (inCW I) (blockT c (inCW I) nb) (grpOf c I q) r1.2
    let r3 := seqL (walkT c I nb n) (kidsAfter c I q) r2.2
    ([RT.node q (r1.1 ++ r2.1 ++ r3.1)], r3.2)

/-- a tree result corresponds to an event result -/
@[expose] def Corr (rt : List (RT W) × List W) (re : WRes W) : Prop := RT.eulerL rt.1 = re.1 ∧ rt.2 = re.2

theorem seqL_corr (recT : W → List W → List (RT W) × List W) (recE : W → List W → WRes W)
    (h : ∀ v M, Corr (recT v M) (recE v M)) :
    ∀ (l M : List W), Corr (seqL recT l M) (seqL recE l M) := by
  intro l
  induction l with
  | nil => intro M; exact ⟨by simp [seqL, RT.eulerL_nil], rfl⟩
  | cons v l ih =>
    intro M
    obtain ⟨h1, h2⟩ := h v M
    simp only [seqL]
    rw [h2]
    obtain ⟨h3, h4⟩ := ih (recE v M).2
    exact ⟨by rw [RT.eulerL_append, h1, h3], h4⟩

theorem blkL_corr (inC : W → Bool) (recT : W → List W → List (RT W) × List W) (recE : W → List W → WRes W)
    (h : ∀ v M, Corr (recT v M) (recE v M)) :
    ∀ (l M : List W), Corr (blkL inC recT l M) (blkL inC recE l M) := by
  intro l
  induction l with
  | nil => intro M; exact ⟨by simp [blkL, RT.eulerL_nil], rfl⟩
  | cons v l ih =>
    intro M
    simp only [blkL]
    split
    · obtain ⟨h1, h2⟩ := h v M
      rw [h2]
      obtain ⟨h3, h4⟩ := ih (recE v M).2
      exact ⟨by rw [RT.eulerL_append, h1, h3], h4⟩
    · exact ih M

theorem blockT_corr (c : Cfg W) (inC : W → Bool) :
    ∀ (n : Nat) (z : W) (M : List W), Corr (blockT c inC n z M) (blockW c inC n z M) := by
  intro n
  induction n with
  | zero => intro z M; exact ⟨by simp [blockT, blockW, RT.eulerL_nil], rfl⟩
  | succ n ih =>
    intro z M
    obtain ⟨h1, h2⟩ := blkL_corr inC (blockT c inC n) (blockW c inC n) ih (c.gsucc z) (z :: M)
    simp only [blockT, blockW]
    exact ⟨by rw [RT.eulerL_cons, RT.eulerL_nil, RT.euler_node, h1, List.append_nil], h2⟩

theorem walkT_corr (c : Cfg W) (I : WIn W) (nb : Nat) :
    ∀ (n : Nat) (q : W) (M : List W), Corr (walkT c I nb n q M) (walkW c I nb n q M) := by
  intro n
  induction n with
  | zero => intro q M; exact ⟨by simp [walkT, walkW, RT.eulerL_nil], rfl⟩
  | succ n ih =>
    intro q M
    have c1 := seqL_corr (walkT c I nb n) (walkW c I nb n) ih (kidsBefore c I q) M
    have hb := blockT_corr c (inCW I) nb
    simp only [walkT, walkW]
    rw [c1.2]
    have c2 := blkL_corr (inCW I) (blockT c (inCW I) nb) (blockW c (inCW I) nb) hb (grpOf c I q)
      (seqL (walkW c I nb n) (kidsBefore c I q) M).2
    rw [c2.2]
    have c3 := seqL_corr (walkT c I nb n) (walkW c I nb n) ih (kidsAfter c I q)
      (blkL (inCW I) (blockW c (inCW I) nb) (grpOf c I q) (seqL (walkW c I nb n) (kidsBefore c I q) M).2).2
    refine ⟨?_, c3.2⟩
    rw [RT.eulerL_cons, RT.eulerL_nil, RT.euler_node, RT.eulerL_append, RT.eulerL_append, c1.1, c2.1, c3.1]
    simp [List.append_assoc]

/-- the oracle walk's tree (the root call) -/
@[expose] def walkTree (c : Cfg W) (I : WIn W) (n nb : Nat) : RT W :=
  RT.node c.root (match (walkT c I nb n c.root []).1 with
    | [RT.node _ ks] => ks
    | _ => [])

/-- the walk tree's tour is the walk's event list (fuel at least one) -/
theorem walkTree_euler (c : Cfg W) (I : WIn W) (n nb : Nat) :
    (walkTree c I (n + 1) nb).euler = walkEv c I (n + 1) nb := by
  have h := (walkT_corr c I nb (n + 1) c.root []).1
  unfold walkEv
  rw [← h]
  simp [walkTree, walkT, RT.eulerL_cons, RT.eulerL_nil]

end LNF.Reducible.DfsDel
