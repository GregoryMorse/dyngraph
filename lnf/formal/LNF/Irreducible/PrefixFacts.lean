module

public import LNF.Irreducible.LevelClosure

public section

/-! Relating the prefix state of the construction to its final header map. -/

set_option autoImplicit false

namespace LNF.Irreducible

section
variable {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}

theorem prefix_stage (c : Ctx G O done h R') :
    Stage G O (done.foldl (step G) CState.init) (h :: R') ∧
    HStage G O (done.foldl (step G) CState.init) (h :: R') := by
  have s0 : Stage G O CState.init (done ++ h :: R') := by rw [← c.eq]; exact stage_init G O
  have hs0 : HStage G O CState.init (done ++ h :: R') := by rw [← c.eq]; exact hstage_init G O
  exact hstage_prefix c.good c.memO c.sort done [] (h :: R') CState.init
    (by simpa using c.eq) s0 hs0

/-- A header assigned in the prefix is final and names a processed stage. -/
theorem prefix_hdr_final (c : Ctx G O done h R') {u p : Nat}
    (e : (done.foldl (step G) CState.init).hdr u = some p) :
    (collapse G O).hdr u = some p ∧ p ∈ done := by
  have pre := prefix_stage c
  refine ⟨keep_fold c.good c.memO c.sort (h :: R') done c.eq u p e, ?_⟩
  obtain ⟨pO, pn⟩ := pre.2.hdrDone u p e
  rcases c.mem_split pO with d | m
  · exact d
  · exact absurd m pn

/-- A header not yet assigned in the prefix is, if it is ever assigned, the current or a later
stage. -/
theorem prefix_hdr_new (c : Ctx G O done h R') {u p : Nat}
    (e0 : (done.foldl (step G) CState.init).hdr u = none) (e : (collapse G O).hdr u = some p) :
    p ∈ h :: R' := by
  have split : collapse G O = (h :: R').foldl (step G) (done.foldl (step G) CState.init) := by
    unfold collapse; rw [c.eq, List.foldl_append]
  rw [split] at e
  rcases fold_hdr_new G (h :: R') _ u p e with e1 | m
  · rw [e0] at e1; cases e1
  · exact m

/-- A processed stage's header is not a current-or-later stage. -/
theorem done_not_rest (c : Ctx G O done h R') {p : Nat} (pd : p ∈ done) : p ∉ h :: R' := by
  have := c.sort
  rw [c.eq] at this
  have nd := List.Pairwise.imp (fun {a b} (hab : G.pre b < G.pre a) => (fun e => by subst e; omega : a ≠ b)) this
  rw [List.nodup_iff_pairwise_ne.symm] at nd
  intro m
  rw [List.nodup_append] at nd
  exact nd.2.2 p pd p m rfl

/-- A body representative found by the closure at stage `h` gets final header `h`. -/
theorem fact_hdr_final (c : Ctx G O done h R') {r : Nat}
    (f : Fact G (done.foldl (step G) CState.init) h (.b r)) (rh : r ≠ h) :
    (collapse G O).hdr r = some h := by
  have pre := prefix_stage c
  have wf := pre.1.wf c.good c.memO
  have hex : ∀ x, x ∈ closure G (done.foldl (step G) CState.init) h ↔
      Fact G (done.foldl (step G) CState.init) h x := closureIter_fuel_exact wf
  have mem : r ∈ bodyOf (closure G (done.foldl (step G) CState.init) h) :=
    mem_bodyOf.mpr ((hex _).mpr f)
  have e : ((done ++ [h]).foldl (step G) CState.init).hdr r = some h := by
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have : (bodyOf (closure G (done.foldl (step G) CState.init) h)).contains r = true := by
      simpa using mem
    show (if ((bodyOf (closure G (done.foldl (step G) CState.init) h)).contains r && r != h)
        = true then some h else _) = some h
    rw [if_pos (by simp [this, rh, mem])]
  exact keep_fold c.good c.memO c.sort R' (done ++ [h]) (by rw [c.eq]; simp) r h e


/-- Only vertices of the order carry headers. -/
theorem hdr_mem_O' {G : Flow} {O : List Nat} (good : G.Good)
    (memO : ∀ v, v ∈ O ↔ v ∈ G.verts) (sort : O.Pairwise (fun a b => G.pre b < G.pre a)) :
    ∀ (L done : List Nat), O = done ++ L →
      (∀ v p, (done.foldl (step G) CState.init).hdr v = some p → v ∈ O) →
      ∀ v p, (O.foldl (step G) CState.init).hdr v = some p → v ∈ O := by
  intro L
  induction L with
  | nil => intro done eq H v p e; exact H v p (by rw [eq] at e; simpa using e)
  | cons g L ih =>
    intro done eq H
    have c : Ctx G O done g L := ⟨good, memO, eq, sort⟩
    have pre := prefix_stage c
    have wf := pre.1.wf good memO
    have hex : ∀ x, x ∈ closure G (done.foldl (step G) CState.init) g ↔
        Fact G (done.foldl (step G) CState.init) g x := closureIter_fuel_exact wf
    refine ih (done ++ [g]) (by simpa using eq) ?_
    intro v p e
    rw [List.foldl_append] at e
    have e2 : (step G (done.foldl (step G) CState.init) g).hdr v = some p := by simpa using e
    have hdr : (step G (done.foldl (step G) CState.init) g).hdr v =
        if (bodyOf (closure G (done.foldl (step G) CState.init) g)).contains v = true ∧ v ≠ g
        then some g else (done.foldl (step G) CState.init).hdr v := by
      show (if ((bodyOf (closure G _ g)).contains v && v != g) = true then some g else _) = _
      simp
    rw [hdr] at e2
    by_cases hb : (bodyOf (closure G (done.foldl (step G) CState.init) g)).contains v = true ∧ v ≠ g
    · have mem : v ∈ bodyOf (closure G (done.foldl (step G) CState.init) g) := by simpa using hb.1
      have f : Fact G (done.foldl (step G) CState.init) g (.b v) :=
        (hex _).mp (mem_bodyOf.mp mem)
      obtain ⟨_, gd, _, _⟩ := fact_ok c pre.1 f
      rw [eq]; simp [gd]
    · rw [if_neg hb] at e2; exact H v p e2

theorem collapse_hdr_mem {G : Flow} {O : List Nat} (good : G.Good)
    (memO : ∀ v, v ∈ O ↔ v ∈ G.verts) (sort : O.Pairwise (fun a b => G.pre b < G.pre a))
    {v p : Nat} (e : (collapse G O).hdr v = some p) : v ∈ O :=
  hdr_mem_O' good memO sort O [] (by simp)
    (fun v p e => by simp [CState.init] at e) v p e

end

end LNF.Irreducible
