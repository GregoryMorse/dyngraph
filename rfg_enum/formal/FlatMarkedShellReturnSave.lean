module
public import FlatMarkedReturnRemainingStrong
public import FlatMarkedShellFlatness

@[expose] public section

/-! Actual shell escape bits characterize physical-return deletion strongness.
The core only-R obstruction is saved by an entry arc, a portal hit, OR a
pool-to-limbo matrix arc. No matrix orientation or path assumption is hidden. -/
namespace ReducibleFlow.Formal
universe u
variable {C L P : Type u}

theorem flat_marked_shell_return_only_entry {portal : C} {entry focus r : P}
    (data : FlatMarkedShellData C L P portal entry focus)
    (coreReturn : ∀ b, data.core.val r b → b = entry)
    (noPortal : ¬ data.portalHits r) (noLimbo : ∀ l, ¬ data.limbo.snd.snd.val r l)
    (b : Sum C (Sum L P)) :
    flatMarkedShellRelation data (.inr (.inr r)) b → b = .inr (.inr entry) := by
  intro edge
  rcases b with c | (l | p)
  · exact False.elim (noPortal edge.2)
  · exact False.elim (noLimbo l edge)
  · exact congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) (coreReturn p edge)

theorem flat_marked_shell_old_onlyR_iff {portal : C} {entry focus r : P}
    (data : FlatMarkedShellData C L P portal entry focus) (focusDifferent : focus ≠ r)
    (v : Sum C (Sum L P)) :
    OnlyOutputNeighbor (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry)))
      (.inr (.inr r)) v ↔
    ∃ p, v = .inr (.inr p) ∧ OnlyOutputNeighbor (deleteVertex data.core.val entry) r p ∧
      ¬ data.portalHits p ∧ ∀ l, ¬ data.limbo.snd.snd.val p l := by
  rcases v with c | (l | p)
  · constructor
    · intro only
      exact False.elim (focusDifferent only.1.2.2.1.symm)
    · rintro ⟨p, same, _⟩; cases same
  · constructor
    · intro only
      exact False.elim only.1.2.2
    · rintro ⟨p, same, _⟩; cases same
  · constructor
    · intro only
      have sourceDifferent : p ≠ entry := fun same => only.1.1
        (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same)
      have returnDifferent : r ≠ entry := fun same => only.1.2.1
        (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same)
      refine ⟨p, rfl, ⟨⟨sourceDifferent, returnDifferent, only.1.2.2⟩, ?_⟩, ?_, ?_⟩
      · intro q edge
        have same := only.2 (.inr (.inr q)) ⟨only.1.1,
          fun same => edge.2.1 (Sum.inr.inj (Sum.inr.inj same)), edge.2.2⟩
        exact Sum.inr.inj (Sum.inr.inj same)
      · intro hit
        have same := only.2 (.inl portal) ⟨only.1.1, (by intro same; cases same), rfl, hit⟩
        cases same
      · intro l hit
        have same := only.2 (.inr (.inl l)) ⟨only.1.1, (by intro same; cases same), hit⟩
        cases same
    · rintro ⟨q, same, only, noPortal, noLimbo⟩
      have equal : p = q := Sum.inr.inj (Sum.inr.inj same)
      subst q
      refine ⟨⟨fun same => only.1.1 (Sum.inr.inj (Sum.inr.inj same)),
        fun same => only.1.2.1 (Sum.inr.inj (Sum.inr.inj same)), only.1.2.2⟩, ?_⟩
      intro b edge
      rcases b with c | (l | q)
      · exact False.elim (noPortal edge.2.2.2)
      · exact False.elim (noLimbo l edge.2.2)
      · exact congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P)))
          (only.2 q ⟨only.1.1, fun same => edge.2.1
            (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same), edge.2.2⟩)

theorem flat_marked_shell_return_remaining_strong_iff (cones : FiniteListing C)
    (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal : C} {entry focus r : P}
    (data : FlatMarkedShellData C L P portal entry focus) (returnDifferent : entry ≠ r)
    (focusDifferent : focus ≠ r) (coreReturn : ∀ b, data.core.val r b → b = entry)
    (noPortal : ¬ data.portalHits r) (noLimbo : ∀ l, ¬ data.limbo.snd.snd.val r l) :
    Strong (inducedRelation (flatMarkedShellRelation data)
      (fun v => v ≠ .inr (.inr r))) ↔
    ∀ p, OnlyOutputNeighbor (deleteVertex data.core.val entry) r p →
      data.core.val p entry ∨ data.portalHits p ∨ ∃ l, data.limbo.snd.snd.val p l := by
  let graph : FlatStrongGraph (Sum C (Sum L P)) (.inr (.inr entry)) :=
    ⟨flatMarkedShellRelation data, flat_marked_shell_assembly_strong cones limbos data,
      flat_marked_shell_assembly_flat data, flat_marked_shell_assembly_loopless data⟩
  have different : (Sum.inr (Sum.inr entry) : Sum C (Sum L P)) ≠ .inr (.inr r) :=
    fun same => returnDifferent (Sum.inr.inj (Sum.inr.inj same))
  rw [flat_marked_arbitrary_physical_return_remaining_strong_iff
    (sumListing cones (sumListing limbos cores)) graph different
    (flat_marked_shell_return_only_entry data coreReturn noPortal noLimbo)]
  constructor
  · intro saved p only
    classical
    by_cases hit : data.portalHits p
    · exact Or.inr (Or.inl hit)
    · by_cases matrix : ∃ l, data.limbo.snd.snd.val p l
      · exact Or.inr (Or.inr matrix)
      · exact Or.inl (saved (.inr (.inr p))
          ((flat_marked_shell_old_onlyR_iff data focusDifferent _).mpr
            ⟨p, rfl, only, hit, fun l edge => matrix ⟨l, edge⟩⟩))
  · intro saved v only
    obtain ⟨p, rfl, childOnly, noHit, noMatrix⟩ :=
      (flat_marked_shell_old_onlyR_iff data focusDifferent v).mp only
    rcases saved p childOnly with returned | hit | ⟨l, edge⟩
    · exact returned
    · exact False.elim (noHit hit)
    · exact False.elim (noMatrix l edge)

theorem flat_marked_completed_core_old_onlyR_iff {V : Type u} (vertices : FiniteListing V)
    (r : V) (code : FlatMarkedReturnCoreCode V r) (bits : FlatMarkedOnlyRBits code.1.val.val r) (a : V) :
    OnlyOutputNeighbor (deleteVertex (flatMarkedCompletedReturnCoreGraph vertices r code bits).val none)
      (some r) (some a) ↔ OnlyOutputNeighbor code.1.val.val r a := by
  constructor
  · intro only
    refine ⟨only.1.2.2, ?_⟩
    intro b edge
    have same := only.2 (some b) ⟨by simp, by simp, edge⟩
    exact Option.some.inj same
  · intro only
    refine ⟨⟨by simp, by simp, only.1⟩, ?_⟩
    intro b edge
    cases b with
    | none => exact False.elim (edge.2.1 rfl)
    | some b => exact congrArg some (only.2 b edge.2.2)

theorem flat_marked_completed_core_shell_remaining_strong_iff {V C L : Type u}
    (vertices : FiniteListing V) (cones : FiniteListing C) (limbos : FiniteListing L)
    (r : V) (code : FlatMarkedReturnCoreCode V r) (bits : FlatMarkedOnlyRBits code.1.val.val r)
    {portal : C} {focus : Option V}
    (shell : FlatMarkedShellData C L (Option V) portal none focus)
    (core : shell.core = flatMarkedCompletedReturnCoreGraph vertices r code bits)
    (focusDifferent : focus ≠ some r) (noPortal : ¬ shell.portalHits (some r))
    (noLimbo : ∀ l, ¬ shell.limbo.snd.snd.val (some r) l) :
    Strong (inducedRelation (flatMarkedShellRelation shell)
      (fun v => v ≠ .inr (.inr (some r)))) ↔
      ∀ a : {a // OnlyOutputNeighbor code.1.val.val r a},
        bits a ∨ shell.portalHits (some a.val) ∨ ∃ l, shell.limbo.snd.snd.val (some a.val) l := by
  have coreReturn : ∀ b, shell.core.val (some r) b → b = none := by
    intro b edge
    rw [core] at edge
    exact (flat_marked_completed_return_core_only_entry vertices r code bits b).mp edge
  rw [flat_marked_shell_return_remaining_strong_iff cones limbos (optionListing vertices) shell
    (by intro same; cases same) focusDifferent coreReturn noPortal noLimbo]
  constructor
  · intro saved a
    have only : OnlyOutputNeighbor (deleteVertex shell.core.val none) (some r) (some a.val) := by
      rw [core]
      exact (flat_marked_completed_core_old_onlyR_iff vertices r code bits a.val).mpr a.property
    rcases saved (some a.val) only with returned | hit | crossed
    · rw [core] at returned
      exact Or.inl ((flat_marked_completed_onlyR_return_iff vertices r code bits a).mp returned)
    · exact Or.inr (Or.inl hit)
    · exact Or.inr (Or.inr crossed)
  · intro saved p only
    cases p with
    | none => exact False.elim (only.1.1 rfl)
    | some p =>
      rw [core] at only
      have oldOnly := (flat_marked_completed_core_old_onlyR_iff vertices r code bits p).mp only
      rcases saved ⟨p, oldOnly⟩ with returned | hit | crossed
      · left
        rw [core]
        exact (flat_marked_completed_onlyR_return_iff vertices r code bits ⟨p, oldOnly⟩).mpr returned
      · exact Or.inr (Or.inl hit)
      · exact Or.inr (Or.inr crossed)

end ReducibleFlow.Formal

