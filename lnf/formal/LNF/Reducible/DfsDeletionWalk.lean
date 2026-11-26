module

public import LNF.Reducible.DfsDeletionSemantics

public section

/-! The oracle walk `W` of `DFS_DELETION_PROOF.md` Section 3: the old Euler tour with the deleted
    subtree `C = T(y)` cut out and re-inserted as graph-DFS blocks.  `walkW q` emits `(q,in)`, walks
    the old kids of `q` that start before `c0 = a y`, then runs the group loop of `q` (the `C`-successors
    of `q` in increasing old preorder, each still unmarked one starting a block), then walks the old kids
    that start after `b y`, and emits `(q,out)`.  `blockW z` is the graph DFS over `C` in adjacency-list
    order (`c.gsucc`).  Theorem 1 of the proof document: the deletion run ends in exactly this state.

    Events are `(v, false)` = entry and `(v, true)` = exit, as in the ghost log `lg`.  Both procedures
    thread the list `M` of marked `C`-vertices; fuel arguments bound the recursion depth only. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

/-- the old data the walk reads: old tree, old stamps, and `C` listed in increasing old preorder -/
structure WIn (W : Type u) where
  T0 : TreeS W
  a : W → Nat
  b : W → Nat
  cl : List W

/-- emitted events and the marked list -/
abbrev WRes (W : Type u) := List (W × Bool) × List W

/-- run `rec` on every element of a list in order (a children loop of `walkW`) -/
@[expose] def seqL {β : Type u} (rec : W → List W → List β × List W) : List W → List W → List β × List W
  | [], M => ([], M)
  | v :: l, M =>
    let r1 := rec v M
    let r2 := seqL rec l r1.2
    (r1.1 ++ r2.1, r2.2)

/-- graph-search loop: enter every unmarked `C`-element of the list, in order -/
@[expose] def blkL {β : Type u} (inC : W → Bool) (rec : W → List W → List β × List W) : List W → List W → List β × List W
  | [], M => ([], M)
  | v :: l, M =>
    if inC v = true ∧ v ∉ M then
      let r1 := rec v M
      let r2 := blkL inC rec l r1.2
      (r1.1 ++ r2.1, r2.2)
    else blkL inC rec l M

/-- a block: graph DFS over `C` from `z` in adjacency-list order (`z` is marked on entry) -/
@[expose] def blockW (c : Cfg W) (inC : W → Bool) : Nat → W → List W → WRes W
  | 0, _, M => ([], M)
  | n + 1, z, M =>
    let r := blkL inC (blockW c inC n) (c.gsucc z) (z :: M)
    ((z, false) :: (r.1 ++ [(z, true)]), r.2)

/-- membership in `C` -/
@[expose] def inCW (I : WIn W) (z : W) : Bool := decide (z ∈ I.cl)

theorem inCW_iff2 (I : WIn W) (z : W) : inCW I z = true ↔ z ∈ I.cl := by
  unfold inCW; exact decide_eq_true_iff

/-- the group of `q`: its `C`-successors (all of `C` for the virtual root) in increasing old preorder -/
@[expose] def grpOf (c : Cfg W) (I : WIn W) (q : W) : List W :=
  I.cl.filter (fun z => decide (q = c.root ∨ z ∈ c.gsucc q))

/-- old kids of `q` without `y`, split at the deleted block `[a y, b y]` -/
@[expose] def kidsBefore (c : Cfg W) (I : WIn W) (q : W) : List W :=
  ((kidsOf c I.T0 q).filter (fun k => decide (k ≠ c.y))).filter (fun k => decide (I.a k < I.a c.y))

@[expose] def kidsAfter (c : Cfg W) (I : WIn W) (q : W) : List W :=
  ((kidsOf c I.T0 q).filter (fun k => decide (k ≠ c.y))).filter (fun k => decide (I.b c.y < I.a k))

/-- the walk of a `P`-vertex; `nb` is the block fuel -/
@[expose] def walkW (c : Cfg W) (I : WIn W) (nb : Nat) : Nat → W → List W → WRes W
  | 0, _, M => ([], M)
  | n + 1, q, M =>
    let r1 := seqL (walkW c I nb n) (kidsBefore c I q) M
    let r2 := blkL (inCW I) (blockW c (inCW I) nb) (grpOf c I q) r1.2
    let r3 := seqL (walkW c I nb n) (kidsAfter c I q) r2.2
    ((q, false) :: (r1.1 ++ r2.1 ++ r3.1 ++ [(q, true)]), r3.2)

/-- the event list of `W` (fuel `n` for the walk depth, `nb` for the block depth) -/
@[expose] def walkEv (c : Cfg W) (I : WIn W) (n nb : Nat) : List (W × Bool) :=
  (walkW c I nb n c.root []).1

/-- time of an event of `W`: position plus the start time `a root` -/
@[expose] def wTime (c : Cfg W) (I : WIn W) (n nb : Nat) (e : W × Bool) : Nat :=
  I.a c.root + (walkEv c I n nb).idxOf e

/-- the vertex at time `i` in `W` (the root when out of range) -/
def wRev (c : Cfg W) (I : WIn W) (n nb : Nat) (i : Nat) : W :=
  match (walkEv c I n nb)[i - I.a c.root]? with
  | some e => e.1
  | none => c.root

/-! Basic structural facts used throughout: the loops only append, and marking only grows. -/

theorem seqL_mono {β : Type u} (rec : W → List W → List β × List W) (hrec : ∀ v M, ∀ z ∈ M, z ∈ (rec v M).2) :
    ∀ (l M : List W), ∀ z ∈ M, z ∈ (seqL rec l M).2 := by
  intro l
  induction l with
  | nil => intro M z hz; exact hz
  | cons v l ih => intro M z hz; exact ih _ z (hrec v M z hz)

theorem blkL_mono {β : Type u} (inC : W → Bool) (rec : W → List W → List β × List W)
    (hrec : ∀ v M, ∀ z ∈ M, z ∈ (rec v M).2) :
    ∀ (l M : List W), ∀ z ∈ M, z ∈ (blkL inC rec l M).2 := by
  intro l
  induction l with
  | nil => intro M z hz; exact hz
  | cons v l ih =>
    intro M z hz
    unfold blkL
    split
    · exact ih _ z (hrec v M z hz)
    · exact ih M z hz

theorem blockW_mono (c : Cfg W) (inC : W → Bool) :
    ∀ (n : Nat) (z : W) (M : List W), ∀ w ∈ M, w ∈ (blockW c inC n z M).2 := by
  intro n
  induction n with
  | zero => intro z M w hw; exact hw
  | succ n ih =>
    intro z M w hw
    exact blkL_mono inC _ ih _ _ w (List.mem_cons_of_mem _ hw)

theorem walkW_mono (c : Cfg W) (I : WIn W) (nb : Nat) :
    ∀ (n : Nat) (q : W) (M : List W), ∀ w ∈ M, w ∈ (walkW c I nb n q M).2 := by
  intro n
  induction n with
  | zero => intro q M w hw; exact hw
  | succ n ih =>
    intro q M w hw
    exact seqL_mono _ ih _ _ w (blkL_mono _ _ (blockW_mono c _ nb) _ _ w (seqL_mono _ ih _ _ w hw))

/-- a block marks its root -/
theorem blockW_marks (c : Cfg W) (inC : W → Bool) (n : Nat) (z : W) (M : List W) :
    z ∈ (blockW c inC (n + 1) z M).2 :=
  blkL_mono inC _ (blockW_mono c inC n) _ _ z List.mem_cons_self

/-- the group loop marks every `C`-element of its list (each is entered or was already marked) -/
theorem blkL_marks_all {β : Type u} (inC : W → Bool) (rec : W → List W → List β × List W)
    (hrec : ∀ v M, ∀ z ∈ M, z ∈ (rec v M).2) (hroot : ∀ v M, v ∈ (rec v M).2) :
    ∀ (l M : List W), ∀ v ∈ l, inC v = true → v ∈ (blkL inC rec l M).2 := by
  intro l
  induction l with
  | nil => intro M v hv; exact absurd hv (by simp)
  | cons w l ih =>
    intro M v hv hc
    unfold blkL
    by_cases h : inC w = true ∧ w ∉ M
    · rw [if_pos h]
      rcases List.mem_cons.mp hv with e | m
      · subst e; exact blkL_mono inC rec hrec l _ v (hroot v M)
      · exact ih _ v m hc
    · rw [if_neg h]
      rcases List.mem_cons.mp hv with e | m
      · subst e
        have hm : v ∈ M := by
          by_cases hm : v ∈ M
          · exact hm
          · exact absurd ⟨hc, hm⟩ h
        exact blkL_mono inC rec hrec l M v hm
      · exact ih M v m hc

end LNF.Reducible.DfsDel
