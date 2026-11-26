module
public import FlatMarkedShellAssembly
public import RankedAcyclic
public import AcyclicFibers

@[expose] public section

/-! Reverse flatness of the FULL independently assembled shell. The
permitted-pool conditions force every cross-component arc down a rank. -/
namespace ReducibleFlow.Formal
universe u
variable {C L P : Type u}
open Classical

noncomputable def flatMarkedShellRank {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) : Sum C (Sum L P) → Nat
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr p) => if Reach (deleteVertex data.core.val entry) focus p then 0 else 3

theorem flat_marked_shell_deleted_rank_decreases {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus)
    (a b : Sum C (Sum L P))
    (edge : deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry)) a b) :
    flatMarkedShellRank data b ≤ flatMarkedShellRank data a := by
  rcases edge with ⟨first, second, edge⟩
  rcases a with a | (a | a) <;> rcases b with b | (b | b)
  · exact Nat.le_refl _
  · exact False.elim edge
  · have same : b = focus := edge.1
    subst b
    simp [flatMarkedShellRank, Reach.refl]
  · change 1 ≤ 2; decide
  · exact Nat.le_refl _
  · exact False.elim edge
  · have outside : a ≠ entry := fun same => first (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same)
    have absent := (data.portalSupported a edge.2).resolve_left outside
    simp [flatMarkedShellRank, absent]
  · have outside : a ≠ entry := fun same => first (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same)
    have absent := (data.limboSupported a b edge).resolve_left outside
    simp [flatMarkedShellRank, absent]
  · have awayA : a ≠ entry := fun same => first (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same)
    have awayB : b ≠ entry := fun same => second (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same)
    by_cases hit : Reach (deleteVertex data.core.val entry) focus a
    · have next : Reach (deleteVertex data.core.val entry) focus b := .tail hit ⟨awayA, awayB, edge⟩
      simp [flatMarkedShellRank, hit, next]
    · change (if Reach (deleteVertex data.core.val entry) focus b then 0 else 3) ≤
        (if Reach (deleteVertex data.core.val entry) focus a then 0 else 3)
      rw [ite_eq_right hit]
      split <;> decide

/-- No independent allowed shell can create a cycle outside its physical
entry. Equal-rank paths project entirely to their constituent DAG. -/
theorem flat_marked_shell_assembly_flat {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) :
    Acyclic (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry))) := by
  let E := deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry))
  let rank := flatMarkedShellRank data
  have lessAcyclic : Acyclic (fun a b : Nat => b < a) := by
    intro a b edge back
    have non := reach_rank_nonincreasing id (fun _ _ edge => Nat.le_of_lt edge) back
    change a ≤ b at non
    omega
  have decreases : ∀ a b, E a b → rank b ≤ rank a := flat_marked_shell_deleted_rank_decreases data
  have mapping : ∀ a b, E a b → rank a = rank b ∨ rank b < rank a := by
    intro a b edge
    have le := decreases a b edge
    by_cases same : rank a = rank b
    · exact Or.inl same
    · exact Or.inr (by omega)
  have coreNotOne : ∀ p, rank (.inr (.inr p)) ≠ 1 := by
    intro p
    dsimp [rank, flatMarkedShellRank]
    split <;> decide
  have coreNotTwo : ∀ p, rank (.inr (.inr p)) ≠ 2 := by
    intro p
    dsimp [rank, flatMarkedShellRank]
    split <;> decide
  have coneClass : ∀ v, rank v = 1 → ∃ c, v = Sum.inl c := by
    intro v hit
    rcases v with c | (l | p)
    · exact ⟨c, rfl⟩
    · change 2 = 1 at hit; omega
    · exact False.elim (coreNotOne p hit)
  have limboClass : ∀ v, rank v = 2 → ∃ l, v = Sum.inr (Sum.inl l) := by
    intro v hit
    rcases v with c | (l | p)
    · change 1 = 2 at hit; omega
    · exact ⟨l, rfl⟩
    · exact False.elim (coreNotTwo p hit)
  apply acyclic_of_acyclic_fibers rank lessAcyclic mapping
  intro w a b edge back
  rcases a with a | (a | a)
  · have value : w = 1 := edge.1.symm
    subst w
    let project : Sum C (Sum L P) → C := fun v => match v with | .inl c => c | .inr _ => portal
    have lift : ∀ u v, inside E (fun v => rank v = 1) u v → data.cone.fst.val.val (project u) (project v) := by
      rintro u v ⟨ru, rv, step⟩
      obtain ⟨c, rfl⟩ := coneClass u ru
      obtain ⟨d, rfl⟩ := coneClass v rv
      exact step.2.2
    exact data.cone.fst.val.property (project (.inl a)) (project b) (lift _ _ edge)
      (reach_map project lift back)
  · have value : w = 2 := edge.1.symm
    subst w
    let project : Sum C (Sum L P) → L := fun v => match v with | .inr (.inl l) => l | _ => a
    have lift : ∀ u v, inside E (fun v => rank v = 2) u v → data.limbo.fst.val (project u) (project v) := by
      rintro u v ⟨ru, rv, step⟩
      obtain ⟨c, rfl⟩ := limboClass u ru
      obtain ⟨d, rfl⟩ := limboClass v rv
      exact step.2.2
    exact data.limbo.fst.property (project (.inr (.inl a))) (project b) (lift _ _ edge)
      (reach_map project lift back)
  · have value : w = 0 ∨ w = 3 := by
      have chosen := edge.1
      change (if Reach (deleteVertex data.core.val entry) focus a then 0 else 3) = w at chosen
      split at chosen <;> omega
    have coreClass : ∀ v, rank v = w → ∃ p, v = Sum.inr (Sum.inr p) := by
      intro v hit
      rcases v with c | (l | p)
      · change 1 = w at hit; omega
      · change 2 = w at hit; omega
      · exact ⟨p, rfl⟩
    let project : Sum C (Sum L P) → P := fun v => match v with | .inr (.inr p) => p | _ => entry
    have lift : ∀ u v, inside E (fun v => rank v = w) u v →
        deleteVertex data.core.val entry (project u) (project v) := by
      rintro u v ⟨ru, rv, step⟩
      obtain ⟨p, rfl⟩ := coreClass u ru
      obtain ⟨q, rfl⟩ := coreClass v rv
      exact ⟨fun same => step.1 (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same),
        fun same => step.2.1 (congrArg (fun p : P => (Sum.inr (Sum.inr p) : Sum C (Sum L P))) same), step.2.2⟩
    exact data.core.property.2.1 (project (.inr (.inr a))) (project b) (lift _ _ edge)
      (reach_map project lift back)

end ReducibleFlow.Formal

