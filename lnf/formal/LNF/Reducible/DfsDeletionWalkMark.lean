module

public import LNF.Reducible.DfsDeletionWalkTI

public section

/-! Marking discipline of the oracle walk: a block enters only unmarked `C`-vertices, the marked list
    after a call is the marked list before it plus the vertices entered by the call, and the events a
    block emits are pairwise distinct.  (`DFS_DELETION_PROOF.md` W0: each `C`-vertex is entered once.) -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

/-- the marking contract of a call `f` started on the marked list `M` -/
structure MarkOK (inC : W → Bool) (M : List W) (r : WRes W) : Prop where
  marks : ∀ z, z ∈ r.2 ↔ z ∈ M ∨ (z, false) ∈ r.1
  fresh : ∀ z, (z, false) ∈ r.1 → z ∉ M ∧ inC z = true
  exits : ∀ z, (z, true) ∈ r.1 → (z, false) ∈ r.1
  nodup : r.1.Nodup

theorem markOK_nil (inC : W → Bool) (M : List W) : MarkOK inC M ([], M) :=
  ⟨fun z => by simp, fun z h => by simp at h, fun z h => by simp at h, List.nodup_nil⟩

/-- sequencing two calls whose contracts hold -/
theorem markOK_seq (inC : W → Bool) (M : List W) (r1 r2 : WRes W)
    (h1 : MarkOK inC M r1) (h2 : MarkOK inC r1.2 r2) : MarkOK inC M (r1.1 ++ r2.1, r2.2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    rw [h2.marks z, h1.marks z]
    simp only [List.mem_append]
    exact or_assoc
  · intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact h1.fresh z h
    · have := h2.fresh z h
      refine ⟨fun hm => this.1 ((h1.marks z).mpr (Or.inl hm)), this.2⟩
  · intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact List.mem_append_left _ (h1.exits z h)
    · exact List.mem_append_right _ (h2.exits z h)
  · rw [List.nodup_append]
    refine ⟨h1.nodup, h2.nodup, ?_⟩
    intro e he e' he' heq
    subst heq
    -- an event of the second call is never an event of the first one
    rcases e with ⟨z, k⟩
    have hent2 : (z, false) ∈ r2.1 := by
      cases k
      · exact he'
      · exact h2.exits z he'
    have hfr := (h2.fresh z hent2).1
    have hent1 : (z, false) ∈ r1.1 := by
      cases k
      · exact he
      · exact h1.exits z he
    exact hfr ((h1.marks z).mpr (Or.inr hent1))

theorem blkL_markOK (inC : W → Bool) (rec : W → List W → WRes W)
    (hrec : ∀ v M, inC v = true → v ∉ M → MarkOK inC M (rec v M)) :
    ∀ (l M : List W), MarkOK inC M (blkL inC rec l M) := by
  intro l
  induction l with
  | nil => intro M; exact markOK_nil inC M
  | cons v l ih =>
    intro M
    unfold blkL
    split
    · rename_i h
      exact markOK_seq inC M _ _ (hrec v M h.1 h.2) (ih _)
    · exact ih M

theorem mem_ev_false (z w : W) (l : List (W × Bool)) :
    (w, false) ∈ (z, false) :: (l ++ [(z, true)]) ↔ w = z ∨ (w, false) ∈ l := by
  simp

theorem mem_ev_true (z w : W) (l : List (W × Bool)) :
    (w, true) ∈ (z, false) :: (l ++ [(z, true)]) ↔ w = z ∨ (w, true) ∈ l := by
  simp [or_comm]

theorem blockW_markOK (c : Cfg W) (inC : W → Bool) :
    ∀ (n : Nat) (z : W) (M : List W), inC z = true → z ∉ M → MarkOK inC M (blockW c inC n z M) := by
  intro n
  induction n with
  | zero => intro z M _ _; exact markOK_nil inC M
  | succ n ih =>
    intro z M hz hzM
    have hL := blkL_markOK inC (blockW c inC n) (fun v M hv hvM => ih v M hv hvM) (c.gsucc z) (z :: M)
    simp only [blockW]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w
      rw [hL.marks w, mem_ev_false]
      constructor
      · rintro (h | h)
        · rcases List.mem_cons.mp h with h | h
          · right; left; exact h
          · left; exact h
        · right; right; exact h
      · rintro (h | h | h)
        · left; exact List.mem_cons_of_mem _ h
        · left; rw [h]; exact List.mem_cons_self
        · right; exact h
    · intro w hw
      rcases (mem_ev_false z w _).mp hw with h | h
      · subst h; exact ⟨hzM, hz⟩
      · have := hL.fresh w h
        exact ⟨fun hm => this.1 (List.mem_cons_of_mem _ hm), this.2⟩
    · intro w hw
      rcases (mem_ev_true z w _).mp hw with h | h
      · exact (mem_ev_false z w _).mpr (Or.inl h)
      · exact (mem_ev_false z w _).mpr (Or.inr (hL.exits w h))
    · rw [List.nodup_cons, List.nodup_append]
      refine ⟨?_, ⟨hL.nodup, by simp, ?_⟩⟩
      · intro hm
        rcases List.mem_append.mp hm with h | h
        · exact (hL.fresh z h).1 List.mem_cons_self
        · simp at h
      · intro e he e' he' heq
        simp at he'
        subst he'
        subst heq
        have := (hL.fresh z (hL.exits z he)).1
        exact this List.mem_cons_self

/-- `C`-events of a result -/
@[expose] def cpart (I : WIn W) (r : WRes W) : WRes W := (r.1.filter (fun e => inCW I e.1), r.2)

theorem blkL_events_all (c : Cfg W) (I : WIn W) (nb : Nat) (l M : List W) :
    (blkL (inCW I) (blockW c (inCW I) nb) l M).1.filter (fun e => inCW I e.1) =
      (blkL (inCW I) (blockW c (inCW I) nb) l M).1 := by
  rw [List.filter_eq_self]
  intro e he
  exact blkL_events c (inCW I) nb l M e he

/-- the walk's `C`-events obey the marking contract -/
theorem walkW_markC (c : Cfg W) (I : WIn W) (H : WHyp c I) (nb : Nat) :
    ∀ (n : Nat) (q : W) (M : List W), inCW I q = false → MarkOK (inCW I) M (cpart I (walkW c I nb n q M)) := by
  intro n
  induction n with
  | zero => intro q M _; exact markOK_nil _ M
  | succ n ih =>
    intro q M hq
    have hseq : ∀ (l : List W), (∀ k ∈ l, inCW I k = false) → ∀ (M' : List W),
        MarkOK (inCW I) M' (cpart I (seqL (walkW c I nb n) l M')) := by
      intro l
      induction l with
      | nil => intro _ M'; exact markOK_nil _ M'
      | cons v l ihl =>
        intro hl M'
        have h1 := ih v M' (hl v List.mem_cons_self)
        have h2 := ihl (fun k hk => hl k (List.mem_cons_of_mem _ hk)) (walkW c I nb n v M').2
        have := markOK_seq (inCW I) M' _ _ h1 h2
        simpa [cpart, seqL, List.filter_append] using this
    have hkb : ∀ k ∈ kidsBefore c I q, inCW I k = false := by
      intro k hk
      have hk' := (List.mem_filter.mp hk).1
      have := List.mem_filter.mp hk'
      exact kid_notC c I H q hq k this.1 (by simpa using this.2)
    have hka : ∀ k ∈ kidsAfter c I q, inCW I k = false := by
      intro k hk
      have hk' := (List.mem_filter.mp hk).1
      have := List.mem_filter.mp hk'
      exact kid_notC c I H q hq k this.1 (by simpa using this.2)
    have hb := blkL_markOK (inCW I) (blockW c (inCW I) nb)
      (fun v M hv hvM => blockW_markOK c (inCW I) nb v M hv hvM)
    let r1 := seqL (walkW c I nb n) (kidsBefore c I q) M
    let r2 := blkL (inCW I) (blockW c (inCW I) nb) (grpOf c I q) r1.2
    let r3 := seqL (walkW c I nb n) (kidsAfter c I q) r2.2
    have h1 := hseq _ hkb M
    have h2 : MarkOK (inCW I) r1.2 (cpart I r2) := by
      have := hb (grpOf c I q) r1.2
      simpa [cpart, r2, blkL_events_all] using this
    have h3 := hseq _ hka r2.2
    have h12 := markOK_seq (inCW I) M _ _ h1 h2
    have h123 := markOK_seq (inCW I) M _ _ h12 h3
    have hq1 : inCW I q = false := hq
    simp only [walkW, cpart, List.filter_cons, List.filter_append, hq1, Bool.false_eq_true, if_false,
      List.filter_nil, List.append_nil]
    simpa [cpart, r1, r2, r3, List.append_assoc] using h123

/-- a list is nodup when both halves of a split are -/
theorem nodup_of_filters {α : Type _} (p : α → Bool) :
    ∀ (l : List α), (l.filter p).Nodup → (l.filter (fun x => !p x)).Nodup → l.Nodup := by
  intro l
  induction l with
  | nil => intro _ _; exact List.nodup_nil
  | cons x l ih =>
    intro h1 h2
    rw [List.nodup_cons]
    cases hp : p x
    · simp only [List.filter_cons, hp, Bool.false_eq_true, if_false, Bool.not_false, if_true] at h1 h2
      rw [List.nodup_cons] at h2
      refine ⟨fun hm => h2.1 (List.mem_filter.mpr ⟨hm, by simp [hp]⟩), ih h1 h2.2⟩
    · simp only [List.filter_cons, hp, if_true, Bool.not_true, Bool.false_eq_true, if_false] at h1 h2
      rw [List.nodup_cons] at h1
      refine ⟨fun hm => h1.1 (List.mem_filter.mpr ⟨hm, hp⟩), ih h1.2 h2⟩

/-- the oracle walk lists every event at most once -/
theorem walkEv_nodup (c : Cfg W) (I : WIn W) (H : WHyp c I) (hd : Dense c I.a I.b) (N nb : Nat)
    (hN : I.b c.root - I.a c.root < N) (hroot : inCW I c.root = false) : (walkEv c I N nb).Nodup := by
  apply nodup_of_filters (fun e => inCW I e.1)
  · exact (walkW_markC c I H nb N c.root [] hroot).nodup
  · have hP := walk_filter_eq c I H N nb hroot
    have e1 : (walkEv c I N nb).filter (fun x => !inCW I x.1) = (walkEv c I N nb).filter (notCEv I) := rfl
    rw [e1, hP]
    exact (otour_nodup c I.T0 I.a I.b H.old hd N c.root hN).filter _

end LNF.Reducible.DfsDel
