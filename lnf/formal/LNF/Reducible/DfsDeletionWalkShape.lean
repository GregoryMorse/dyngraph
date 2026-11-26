module

public import LNF.Reducible.DfsDeletionWalkLegal
import LNF.Reducible.DfsDeletionRTT

public section

/-! The local shape of every node of the oracle walk's tree, in the global tour `E` (W0, W2.2, W5):
    * a block node `z ∈ C`: its kids are `C`-successors, and when a kid is entered every `C`-successor
      listed before it was already entered;
    * a walk node `q ∈ P`: its kids are the before-kids, the block roots (members of the group, entered
      in the same way), then the after-kids; every group member is entered before the group ends.
    Proved by one induction over the calls, carrying the prefix of `E` before each call (the marks lie
    in it). -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

/-- the shape of a block node -/
@[expose] def NC (c : Cfg W) (I : WIn W) (E : List (W × Bool)) (s : RT W) : Prop :=
  (∀ k ∈ s.kids, k.lab ∈ c.gsucc s.lab ∧ inCW I k.lab = true) ∧
  (∀ X k Y, s.kids = X ++ k :: Y → ∀ l1 l2, c.gsucc s.lab = l1 ++ k.lab :: l2 → k.lab ∉ l1 →
    ∀ v ∈ l1, inCW I v = true → E.idxOf (v, false) < E.idxOf (k.lab, false)) ∧
  ∀ v ∈ c.gsucc s.lab, inCW I v = true → E.idxOf (v, false) < E.idxOf (s.lab, true)

/-- the shape of a walk node -/
@[expose] def NP (c : Cfg W) (I : WIn W) (E : List (W × Bool)) (s : RT W) : Prop :=
  ∃ KB KG KA, s.kids = KB ++ KG ++ KA ∧ KB.map RT.lab = kidsBefore c I s.lab ∧
    KA.map RT.lab = kidsAfter c I s.lab ∧ (∀ k ∈ KG, k.lab ∈ grpOf c I s.lab ∧ inCW I k.lab = true) ∧
    (∀ X k Y, KG = X ++ k :: Y → ∀ l1 l2, grpOf c I s.lab = l1 ++ k.lab :: l2 → k.lab ∉ l1 →
      ∀ v ∈ l1, E.idxOf (v, false) < E.idxOf (k.lab, false)) ∧
    ∀ v ∈ grpOf c I s.lab,
      E.idxOf (v, false) < E.idxOf (s.lab, false) + 1 + (RT.eulerL KB).length + (RT.eulerL KG).length

@[expose] def WGood (c : Cfg W) (I : WIn W) (E : List (W × Bool)) (s : RT W) : Prop :=
  (inCW I s.lab = true → NC c I E s) ∧ (inCW I s.lab = false → NP c I E s)

/-- `Q` holds at every subtree -/
@[expose] def RT.AllS (Q : RT W → Prop) (t : RT W) : Prop := ∀ s, RT.Sub s t → Q s

omit [DecidableEq W] in
theorem RT.allS_node (Q : RT W → Prop) (p : W) (ks : List (RT W)) (h1 : Q (RT.node p ks))
    (h2 : ∀ k ∈ ks, RT.AllS Q k) : RT.AllS Q (RT.node p ks) := by
  intro s hs
  cases hs with
  | refl => exact h1
  | child _ _ k hk hsk => exact h2 k hk s hsk

theorem idxOf_app_mem {α : Type _} [DecidableEq α] (R : List α) (x : α) :
    ∀ (P : List α), x ∈ P → (P ++ R).idxOf x = P.idxOf x := by
  intro P
  induction P with
  | nil => intro hx; simp at hx
  | cons a P ih =>
    intro hx
    by_cases hax : a = x
    · subst hax; simp [List.idxOf_cons_self]
    · have hx' : x ∈ P := (List.mem_cons.mp hx).resolve_left (fun e => hax e.symm)
      rw [List.cons_append]
      simp [List.idxOf_cons, hax, ih hx']

theorem idx_lt_of_prefix {α : Type _} [DecidableEq α] (E P R : List α) (x e : α) (hE : E = P ++ e :: R)
    (hx : x ∈ P) (hnd : E.Nodup) : E.idxOf x < E.idxOf e := by
  have he : E.idxOf e = P.length := by rw [hE]; exact idxOf_mid e P R (not_mem_pre E P R e hE hnd)
  rw [he, hE, idxOf_app_mem _ _ P hx]
  exact List.idxOf_lt_length_of_mem hx

theorem idx_lt_len {α : Type _} [DecidableEq α] (E P R : List α) (x : α) (hE : E = P ++ R) (hx : x ∈ P) :
    E.idxOf x < P.length := by
  rw [hE, idxOf_app_mem _ _ P hx]
  exact List.idxOf_lt_length_of_mem hx

theorem blockT_mono2 (c : Cfg W) (inC : W → Bool) (m : Nat) (z : W) (M : List W) :
    ∀ w ∈ M, w ∈ (blockT c inC m z M).2 := by
  rw [(blockT_corr c inC m z M).2]; exact blockW_mono c inC m z M

theorem blockT_root (c : Cfg W) (inC : W → Bool) (m : Nat) (z : W) (M : List W) :
    z ∈ (blockT c inC (m + 1) z M).2 := by
  rw [(blockT_corr c inC (m + 1) z M).2]; exact blockW_marks c inC m z M

section
variable (c : Cfg W) (I : WIn W) (E : List (W × Bool)) (hnd : E.Nodup)

/-- the graph-search loop over blocks (fuel `m` for each block) -/
theorem blkL_ok (m : Nat)
    (hrec : ∀ z M (A B : List (W × Bool)), inCW I z = true → z ∉ M → unmarked I M ≤ m →
      (∀ w ∈ M, (w, false) ∈ A) → E = A ++ RT.eulerL (blockT c (inCW I) m z M).1 ++ B →
      ∃ s, (blockT c (inCW I) m z M).1 = [s] ∧ s.lab = z ∧ RT.AllS (WGood c I E) s ∧
        z ∈ (blockT c (inCW I) m z M).2 ∧ (∀ w ∈ (blockT c (inCW I) m z M).2, (w, false) ∈ A ++ s.euler)) :
    ∀ (l M : List W) (A B : List (W × Bool)), unmarked I M ≤ m → (∀ w ∈ M, (w, false) ∈ A) →
      E = A ++ RT.eulerL (blkL (inCW I) (blockT c (inCW I) m) l M).1 ++ B →
      (∀ k ∈ (blkL (inCW I) (blockT c (inCW I) m) l M).1,
        k.lab ∈ l ∧ inCW I k.lab = true ∧ k.lab ∉ M ∧ RT.AllS (WGood c I E) k) ∧
      (∀ X k Y, (blkL (inCW I) (blockT c (inCW I) m) l M).1 = X ++ k :: Y → ∀ l1 l2, l = l1 ++ k.lab :: l2 →
        k.lab ∉ l1 → ∀ v ∈ l1, inCW I v = true → (v, false) ∈ A ++ RT.eulerL X) ∧
      (∀ v ∈ l, inCW I v = true → (v, false) ∈ A ++ RT.eulerL (blkL (inCW I) (blockT c (inCW I) m) l M).1) ∧
      (∀ w ∈ (blkL (inCW I) (blockT c (inCW I) m) l M).2,
        (w, false) ∈ A ++ RT.eulerL (blkL (inCW I) (blockT c (inCW I) m) l M).1) ∧
      (∀ w ∈ M, w ∈ (blkL (inCW I) (blockT c (inCW I) m) l M).2) ∧
      unmarked I (blkL (inCW I) (blockT c (inCW I) m) l M).2 ≤ m := by
  intro l
  induction l with
  | nil =>
    intro M A B hf hA _
    refine ⟨fun k hk => by simp [blkL] at hk, fun X k Y h => ?_, fun v hv => by simp at hv,
      fun w hw => by simp only [blkL, RT.eulerL_nil, List.append_nil]; exact hA w hw, fun w hw => hw, hf⟩
    simp [blkL] at h
  | cons v l ih =>
    intro M A B hf hA hE
    by_cases h : inCW I v = true ∧ v ∉ M
    · have e : blkL (inCW I) (blockT c (inCW I) m) (v :: l) M =
          ((blockT c (inCW I) m v M).1 ++ (blkL (inCW I) (blockT c (inCW I) m) l (blockT c (inCW I) m v M).2).1,
            (blkL (inCW I) (blockT c (inCW I) m) l (blockT c (inCW I) m v M).2).2) := by
        conv => lhs; unfold blkL
        rw [ite_eq_left h]
      rw [e] at hE ⊢
      generalize hr1 : blockT c (inCW I) m v M = r1 at hE ⊢
      have hE1 : E = A ++ RT.eulerL r1.1 ++
          (RT.eulerL (blkL (inCW I) (blockT c (inCW I) m) l r1.2).1 ++ B) := by
        rw [hE, RT.eulerL_append]; simp [List.append_assoc]
      obtain ⟨s, hs1, hsl, hsg, hvm, hm1⟩ := hrec v M A _ h.1 h.2 hf hA (hr1 ▸ hE1)
      rw [hr1] at hs1 hvm hm1
      have hmono : ∀ w ∈ M, w ∈ r1.2 := fun w hw => hr1 ▸ blockT_mono2 c (inCW I) m v M w hw
      rw [hs1] at hE ⊢
      have hE2 : E = (A ++ s.euler) ++ RT.eulerL (blkL (inCW I) (blockT c (inCW I) m) l r1.2).1 ++ B := by
        rw [hE, RT.eulerL_append, RT.eulerL_cons, RT.eulerL_nil]; simp [List.append_assoc]
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih r1.2 (A ++ s.euler) B
        (Nat.le_trans (unmarked_mono I _ _ hmono) hf) hm1 hE2
      have hsv : (v, false) ∈ s.euler := by rw [RT.euler_eq s, hsl]; simp
      refine ⟨?_, ?_, ?_, ?_, fun w hw => i5 w (hmono w hw), i6⟩
      · intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · rw [List.mem_singleton.mp hk, hsl]; exact ⟨List.mem_cons_self, h.1, h.2, hsg⟩
        · obtain ⟨a1, a2, a3, a4⟩ := i1 k hk
          exact ⟨List.mem_cons_of_mem _ a1, a2, fun m => a3 (hmono _ m), a4⟩
      · intro X k Y hXY l1 l2 hl hk1 u hu huC
        cases X with
        | nil =>
          -- `k = s`: nothing is listed before `v`
          have hk : k = s := (List.cons.inj hXY).1.symm
          cases l1 with
          | nil => simp at hu
          | cons u' l1' =>
            have := (List.cons.inj hl).1
            rw [hk, hsl] at hk1
            exact absurd (this ▸ List.mem_cons_self) hk1
        | cons x X' =>
          have hx : x = s := (List.cons.inj hXY).1.symm
          have hX' : (blkL (inCW I) (blockT c (inCW I) m) l r1.2).1 = X' ++ k :: Y := (List.cons.inj hXY).2
          have hkm : k ∈ (blkL (inCW I) (blockT c (inCW I) m) l r1.2).1 := by rw [hX']; simp
          cases l1 with
          | nil =>
            have := (List.cons.inj hl).1
            exact absurd (this ▸ hvm) (i1 k hkm).2.2.1
          | cons u' l1' =>
            have hu' : v = u' := (List.cons.inj hl).1
            have hl' : l = l1' ++ k.lab :: l2 := (List.cons.inj hl).2
            rw [hx, RT.eulerL_cons, ← List.append_assoc]
            rcases List.mem_cons.mp hu with e | e
            · rw [e, ← hu']; exact List.mem_append_left _ (List.mem_append_right _ hsv)
            · exact i2 X' k Y hX' l1' l2 hl' (fun m => hk1 (List.mem_cons_of_mem _ m)) u e huC
      · intro u hu huC
        rw [RT.eulerL_append, RT.eulerL_cons, RT.eulerL_nil, List.append_nil, ← List.append_assoc]
        rcases List.mem_cons.mp hu with e | e
        · rw [e]; exact List.mem_append_left _ (List.mem_append_right _ hsv)
        · exact i3 u e huC
      · intro w hw
        rw [RT.eulerL_append, RT.eulerL_cons, RT.eulerL_nil, List.append_nil, ← List.append_assoc]
        exact i4 w hw
    · have e : blkL (inCW I) (blockT c (inCW I) m) (v :: l) M = blkL (inCW I) (blockT c (inCW I) m) l M := by
        conv => lhs; unfold blkL
        rw [ite_eq_right h]
      rw [e] at hE ⊢
      obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih M A B hf hA hE
      have hvM : inCW I v = true → v ∈ M := fun hC => by
        by_cases hm : v ∈ M
        · exact hm
        · exact absurd ⟨hC, hm⟩ h
      refine ⟨fun k hk => ?_, ?_, ?_, i4, i5, i6⟩
      · obtain ⟨a1, a2, a3, a4⟩ := i1 k hk
        exact ⟨List.mem_cons_of_mem _ a1, a2, a3, a4⟩
      · intro X k Y hXY l1 l2 hl hk1 u hu huC
        have hkm : k ∈ (blkL (inCW I) (blockT c (inCW I) m) l M).1 := by rw [hXY]; simp
        cases l1 with
        | nil => simp at hu
        | cons u' l1' =>
          have hu' : v = u' := (List.cons.inj hl).1
          have hl' : l = l1' ++ k.lab :: l2 := (List.cons.inj hl).2
          rcases List.mem_cons.mp hu with e | e
          · rw [e, ← hu'] at huC ⊢
            exact List.mem_append_left _ (hA v (hvM huC))
          · exact i2 X k Y hXY l1' l2 hl' (fun m => hk1 (List.mem_cons_of_mem _ m)) u e huC
      · intro u hu huC
        rcases List.mem_cons.mp hu with e | e
        · rw [e] at huC ⊢; exact List.mem_append_left _ (hA v (hvM huC))
        · exact i3 u e huC

include hnd in
/-- block calls: one node, labelled by the root, every subtree has its shape -/
theorem blockT_ok : ∀ (m : Nat) (z : W) (M : List W) (A B : List (W × Bool)), inCW I z = true → z ∉ M →
    unmarked I M ≤ m → (∀ w ∈ M, (w, false) ∈ A) → E = A ++ RT.eulerL (blockT c (inCW I) m z M).1 ++ B →
    ∃ s, (blockT c (inCW I) m z M).1 = [s] ∧ s.lab = z ∧ RT.AllS (WGood c I E) s ∧
      z ∈ (blockT c (inCW I) m z M).2 ∧ (∀ w ∈ (blockT c (inCW I) m z M).2, (w, false) ∈ A ++ s.euler) := by
  intro m
  induction m with
  | zero =>
    intro z M A B hz hzM hf _ _
    have := unmarked_cons_lt I M z ((inCW_iff2 I z).mp hz) hzM
    omega
  | succ m ih =>
    intro z M A B hz hzM hf hA hE
    have hf0 : unmarked I (z :: M) ≤ m := by
      have := unmarked_cons_lt I M z ((inCW_iff2 I z).mp hz) hzM; omega
    have hA0 : ∀ w ∈ z :: M, (w, false) ∈ A ++ [(z, false)] := by
      intro w hw
      rcases List.mem_cons.mp hw with e | e
      · rw [e]; simp
      · exact List.mem_append_left _ (hA w e)
    have eb : blockT c (inCW I) (m + 1) z M =
        ([RT.node z (blkL (inCW I) (blockT c (inCW I) m) (c.gsucc z) (z :: M)).1],
          (blkL (inCW I) (blockT c (inCW I) m) (c.gsucc z) (z :: M)).2) := rfl
    rw [eb] at hE ⊢
    generalize hout : blkL (inCW I) (blockT c (inCW I) m) (c.gsucc z) (z :: M) = out at hE ⊢
    have hE0 : E = (A ++ [(z, false)]) ++ RT.eulerL out.1 ++ ([(z, true)] ++ B) := by
      rw [hE, RT.eulerL_cons, RT.eulerL_nil, RT.euler_node]; simp [List.append_assoc]
    obtain ⟨i1, i2, i3, i4, i5, _⟩ := blkL_ok c I E m ih (c.gsucc z) (z :: M) (A ++ [(z, false)]) _ hf0 hA0
      (hout ▸ hE0)
    rw [hout] at i1 i2 i3 i4 i5
    refine ⟨RT.node z out.1, rfl, rfl, RT.allS_node _ _ _ ⟨fun _ => ⟨?_, ?_, ?_⟩, fun h => ?_⟩
      (fun k hk => (i1 k hk).2.2.2), i5 z List.mem_cons_self, ?_⟩
    · intro k hk
      exact ⟨(i1 k hk).1, (i1 k hk).2.1⟩
    · intro X k Y hXY l1 l2 hl hk1 v hv hvC
      have hXY' : out.1 = X ++ k :: Y := hXY
      have hin := i2 X k Y hXY' l1 l2 hl hk1 v hv hvC
      have hEk : E = (A ++ [(z, false)] ++ RT.eulerL X) ++ (k.lab, false) ::
          (RT.eulerL k.kids ++ [(k.lab, true)] ++ RT.eulerL Y ++ ([(z, true)] ++ B)) := by
        rw [hE0]
        show _ = _ ++ (k.lab, false) :: _
        rw [hXY', RT.eulerL_append, RT.eulerL_cons,
          RT.euler_eq k]
        simp [List.append_assoc]
      exact idx_lt_of_prefix E _ _ _ _ hEk hin hnd
    · intro v hv hvC
      have hEz : E = (A ++ [(z, false)] ++ RT.eulerL out.1) ++ (z, true) :: B := by
        rw [hE0]; simp [List.append_assoc]
      exact idx_lt_of_prefix E _ _ _ _ hEz (i3 v hv hvC) hnd
    · simp only [RT.lab] at h; rw [hz] at h; cases h
    · intro w hw
      have := i4 w hw
      rw [RT.euler_node]
      have e2 : A ++ (z, false) :: (RT.eulerL out.1 ++ [(z, true)]) =
          (A ++ [(z, false)] ++ RT.eulerL out.1) ++ [(z, true)] := by simp [List.append_assoc]
      rw [e2]; exact List.mem_append_left _ this

/-- the walk's loop over old kids (fuel `n` for each walk call) -/
theorem seqL_ok (nb n : Nat)
    (hrec : ∀ q M (A B : List (W × Bool)), inCW I q = false → I.b q - I.a q < n →
      (∀ w ∈ M, (w, false) ∈ A) → E = A ++ RT.eulerL (walkT c I nb n q M).1 ++ B →
      ∃ s, (walkT c I nb n q M).1 = [s] ∧ s.lab = q ∧ RT.AllS (WGood c I E) s ∧
        (∀ w ∈ (walkT c I nb n q M).2, (w, false) ∈ A ++ s.euler)) :
    ∀ (l M : List W) (A B : List (W × Bool)), (∀ k ∈ l, inCW I k = false ∧ I.b k - I.a k < n) →
      (∀ w ∈ M, (w, false) ∈ A) → E = A ++ RT.eulerL (seqL (walkT c I nb n) l M).1 ++ B →
      (seqL (walkT c I nb n) l M).1.map RT.lab = l ∧
      (∀ k ∈ (seqL (walkT c I nb n) l M).1, RT.AllS (WGood c I E) k) ∧
      ∀ w ∈ (seqL (walkT c I nb n) l M).2, (w, false) ∈ A ++ RT.eulerL (seqL (walkT c I nb n) l M).1 := by
  intro l
  induction l with
  | nil =>
    intro M A B _ hA _
    refine ⟨rfl, fun k hk => by simp [seqL] at hk, fun w hw => ?_⟩
    simp only [seqL, RT.eulerL_nil, List.append_nil]; exact hA w hw
  | cons v l ih =>
    intro M A B hl hA hE
    have e : seqL (walkT c I nb n) (v :: l) M =
        ((walkT c I nb n v M).1 ++ (seqL (walkT c I nb n) l (walkT c I nb n v M).2).1,
          (seqL (walkT c I nb n) l (walkT c I nb n v M).2).2) := rfl
    rw [e] at hE ⊢
    generalize hr1 : walkT c I nb n v M = r1 at hE ⊢
    have hE1 : E = A ++ RT.eulerL r1.1 ++ (RT.eulerL (seqL (walkT c I nb n) l r1.2).1 ++ B) := by
      rw [hE, RT.eulerL_append]; simp [List.append_assoc]
    obtain ⟨s, hs1, hsl, hsg, hm1⟩ :=
      hrec v M A _ (hl v List.mem_cons_self).1 (hl v List.mem_cons_self).2 hA (hr1 ▸ hE1)
    rw [hr1] at hs1 hm1
    rw [hs1] at hE ⊢
    have hE2 : E = (A ++ s.euler) ++ RT.eulerL (seqL (walkT c I nb n) l r1.2).1 ++ B := by
      rw [hE, RT.eulerL_append, RT.eulerL_cons, RT.eulerL_nil]; simp [List.append_assoc]
    obtain ⟨i1, i2, i3⟩ := ih r1.2 (A ++ s.euler) B (fun k hk => hl k (List.mem_cons_of_mem _ hk)) hm1 hE2
    refine ⟨?_, ?_, ?_⟩
    · rw [List.map_append, i1]; simp [hsl]
    · intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · rw [List.mem_singleton.mp hk]; exact hsg
      · exact i2 k hk
    · intro w hw
      rw [RT.eulerL_append, RT.eulerL_cons, RT.eulerL_nil, List.append_nil, ← List.append_assoc]
      exact i3 w hw

include hnd in
/-- walk calls (fuel above the old span): one node, labelled by the vertex, every subtree has its shape -/
theorem walkT_ok (H : WHyp c I) (nb : Nat) (hnb : I.cl.length ≤ nb) :
    ∀ (n : Nat) (q : W) (M : List W) (A B : List (W × Bool)), inCW I q = false → I.b q - I.a q < n →
      (∀ w ∈ M, (w, false) ∈ A) → E = A ++ RT.eulerL (walkT c I nb n q M).1 ++ B →
      ∃ s, (walkT c I nb n q M).1 = [s] ∧ s.lab = q ∧ RT.AllS (WGood c I E) s ∧
        (∀ w ∈ (walkT c I nb n q M).2, (w, false) ∈ A ++ s.euler) := by
  intro n
  induction n with
  | zero => intro q M A B _ h; omega
  | succ n ih =>
    intro q M A B hq hfq hA hE
    have hseq := seqL_ok c I E nb n ih
    have hkb : ∀ k ∈ kidsBefore c I q, inCW I k = false ∧ I.b k - I.a k < n := by
      intro k hk
      obtain ⟨h1, h2, _⟩ := kid_before_mem c I q k hk
      have := H.old.kidIn q k h1
      have := H.old.ab k
      exact ⟨kid_notC c I H q hq k h1 h2, by omega⟩
    have hka : ∀ k ∈ kidsAfter c I q, inCW I k = false ∧ I.b k - I.a k < n := by
      intro k hk
      obtain ⟨h1, h2, _⟩ := kid_after_mem c I q k hk
      have := H.old.kidIn q k h1
      have := H.old.ab k
      exact ⟨kid_notC c I H q hq k h1 h2, by omega⟩
    generalize hr1 : seqL (walkT c I nb n) (kidsBefore c I q) M = r1
    generalize hr2 : blkL (inCW I) (blockT c (inCW I) nb) (grpOf c I q) r1.2 = r2
    generalize hr3 : seqL (walkT c I nb n) (kidsAfter c I q) r2.2 = r3
    have ew : walkT c I nb (n + 1) q M = ([RT.node q (r1.1 ++ r2.1 ++ r3.1)], r3.2) := by
      rw [← hr3, ← hr2, ← hr1]; rfl
    rw [ew] at hE ⊢
    have hE0 : E = A ++ (q, false) :: (RT.eulerL r1.1 ++ RT.eulerL r2.1 ++ RT.eulerL r3.1 ++ ([(q, true)] ++ B)) := by
      rw [hE, RT.eulerL_cons, RT.eulerL_nil, RT.euler_node, RT.eulerL_append, RT.eulerL_append]
      simp [List.append_assoc]
    have hA1 : ∀ w ∈ M, (w, false) ∈ A ++ [(q, false)] := fun w hw => List.mem_append_left _ (hA w hw)
    obtain ⟨b1, b2, b3⟩ := hseq (kidsBefore c I q) M (A ++ [(q, false)])
      (RT.eulerL r2.1 ++ RT.eulerL r3.1 ++ ([(q, true)] ++ B)) hkb hA1
      (by rw [hr1, hE0]; simp [List.append_assoc])
    rw [hr1] at b1 b2 b3
    obtain ⟨g1, g2, g3, g4, _, _⟩ := blkL_ok c I E nb (blockT_ok c I E hnd nb) (grpOf c I q) r1.2
      (A ++ [(q, false)] ++ RT.eulerL r1.1) (RT.eulerL r3.1 ++ ([(q, true)] ++ B))
      (Nat.le_trans (unmarked_le_len I _) hnb) b3 (by rw [hr2, hE0]; simp [List.append_assoc])
    rw [hr2] at g1 g2 g3 g4
    obtain ⟨c1, c2, c3⟩ := hseq (kidsAfter c I q) r2.2 (A ++ [(q, false)] ++ RT.eulerL r1.1 ++ RT.eulerL r2.1)
      ([(q, true)] ++ B) hka g4 (by rw [hr3, hE0]; simp [List.append_assoc])
    rw [hr3] at c1 c2 c3
    have hqi : E.idxOf (q, false) = A.length := by
      rw [hE0]; exact idxOf_mid _ A _ (not_mem_pre E A _ _ hE0 hnd)
    refine ⟨RT.node q (r1.1 ++ r2.1 ++ r3.1), rfl, rfl, RT.allS_node _ _ _ ⟨fun h => ?_, fun _ => ?_⟩ ?_, ?_⟩
    · simp only [RT.lab] at h; rw [hq] at h; cases h
    · refine ⟨r1.1, r2.1, r3.1, rfl, b1, c1, fun k hk => ⟨(g1 k hk).1, (g1 k hk).2.1⟩, ?_, ?_⟩
      · intro X k Y hXY l1 l2 hl hk1 v hv
        have hl' : grpOf c I q = l1 ++ k.lab :: l2 := hl
        have hvg : v ∈ grpOf c I q := by rw [hl']; exact List.mem_append_left _ hv
        have hin := g2 X k Y hXY l1 l2 hl' hk1 v hv (grpOf_inC c I q v hvg)
        have hEk : E = (A ++ [(q, false)] ++ RT.eulerL r1.1 ++ RT.eulerL X) ++ (k.lab, false) ::
            (RT.eulerL k.kids ++ [(k.lab, true)] ++ RT.eulerL Y ++ RT.eulerL r3.1 ++ ([(q, true)] ++ B)) := by
          rw [hE0, hXY, RT.eulerL_append, RT.eulerL_cons, RT.euler_eq k]
          simp [List.append_assoc]
        exact idx_lt_of_prefix E _ _ _ _ hEk hin hnd
      · intro v hv
        have hin := g3 v hv (grpOf_inC c I q v hv)
        have hlt := idx_lt_len E (A ++ [(q, false)] ++ RT.eulerL r1.1 ++ RT.eulerL r2.1)
          (RT.eulerL r3.1 ++ ([(q, true)] ++ B)) (v, false) (by rw [hE0]; simp [List.append_assoc]) hin
        show E.idxOf (v, false) < E.idxOf (q, false) + 1 + (RT.eulerL r1.1).length + (RT.eulerL r2.1).length
        rw [hqi]; simp only [List.length_append, List.length_singleton] at hlt; omega
    · intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · rcases List.mem_append.mp hk with hk | hk
        · exact b2 k hk
        · exact (g1 k hk).2.2.2
      · exact c2 k hk
    · intro w hw
      have := c3 w hw
      rw [RT.euler_node, RT.eulerL_append, RT.eulerL_append]
      have e2 : A ++ (q, false) :: (RT.eulerL r1.1 ++ RT.eulerL r2.1 ++ RT.eulerL r3.1 ++ [(q, true)]) =
          (A ++ [(q, false)] ++ RT.eulerL r1.1 ++ RT.eulerL r2.1 ++ RT.eulerL r3.1) ++ [(q, true)] := by
        simp [List.append_assoc]
      rw [e2]; exact List.mem_append_left _ this

end

/-- the walk tree: every subtree has its local shape in the walk's tour -/
theorem walkTree_shape (c : Cfg W) (I : WIn W) (H : WHyp c I) (n nb : Nat) (hn : I.b c.root - I.a c.root < n + 1)
    (hnb : I.cl.length ≤ nb) (hnd : (walkEv c I (n + 1) nb).Nodup) :
    RT.AllS (WGood c I (walkEv c I (n + 1) nb)) (walkTree c I (n + 1) nb) := by
  have hE : walkEv c I (n + 1) nb = [] ++ RT.eulerL (walkT c I nb (n + 1) c.root []).1 ++ [] := by
    rw [(walkT_corr c I nb (n + 1) c.root []).1]; simp [walkEv]
  obtain ⟨s, hs, _, hg, _⟩ := walkT_ok c I _ hnd H nb hnb (n + 1) c.root [] [] [] (root_notC c I H) hn
    (fun w hw => by simp at hw) hE
  have hm := walkTree_mem c I n nb
  rw [hs, List.mem_singleton] at hm
  rw [hm]; exact hg

end LNF.Reducible.DfsDel
