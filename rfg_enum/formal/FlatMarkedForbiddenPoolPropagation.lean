module
public import FlatMarkedForbiddenPoolRows
public import FlatMarkedShellPoolRecurrence
public import AnchoredSubsetCounting

@[expose] public section

/-! Forbidden terminal-core labels propagate through the ACTUAL shell pool.
Limbo labels are never removed. The excluded-label count is invariant, and
the available-label recurrence retains exactly the whole physical limbo. -/
namespace ReducibleFlow.Formal
universe u
variable {C L P : Type u}

def flatMarkedLiftForbidden (forbidden : P → Prop) : Sum C (Sum L P) → Prop
  | .inl _ => False
  | .inr (.inl _) => False
  | .inr (.inr p) => forbidden p

theorem flat_marked_forbidden_pool_member_step (cones : FiniteListing C)
    {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) (p : P) :
    ((Sum.inr (Sum.inr p) : Sum C (Sum L P)) = .inr (.inr entry) ∨
      ¬ Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry)))
        (.inl portal) (.inr (.inr p))) ↔
      (p = entry ∨ ¬ Reach (deleteVertex data.core.val entry) focus p) := by
  constructor
  · intro member
    rcases (flat_marked_shell_permitted_pool_step cones data _).mp member with
      ⟨l, same⟩ | ⟨q, same, allowed⟩
    · cases same
    · have equal : p = q := Sum.inr.inj (Sum.inr.inj same)
      exact equal.symm ▸ allowed
  · intro allowed
    exact (flat_marked_shell_permitted_pool_step cones data _).mpr
      (Or.inr ⟨p, rfl, allowed⟩)

def flatMarkedForbiddenPoolPropagationLabels (cones : FiniteListing C)
    {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) (forbidden : P → Prop) :
    LabelIso {p : FlatMarkedCorePool data.core focus // forbidden p.val}
      {v : {v : Sum C (Sum L P) // v = .inr (.inr entry) ∨
        ¬ Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry)))
          (.inl portal) v} // flatMarkedLiftForbidden forbidden v.val} := by
  let forward : {p : FlatMarkedCorePool data.core focus // forbidden p.val} →
      {v : {v : Sum C (Sum L P) // v = .inr (.inr entry) ∨
        ¬ Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry)))
          (.inl portal) v} // flatMarkedLiftForbidden forbidden v.val} := fun p =>
    ⟨⟨.inr (.inr p.val.val), (flat_marked_forbidden_pool_member_step cones data _).mpr
      p.val.property⟩, p.property⟩
  let backward : {v : {v : Sum C (Sum L P) // v = .inr (.inr entry) ∨
        ¬ Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry)))
          (.inl portal) v} // flatMarkedLiftForbidden forbidden v.val} →
      {p : FlatMarkedCorePool data.core focus // forbidden p.val} := fun v => by
    rcases v with ⟨⟨v, member⟩, bad⟩
    rcases v with c | (l | p)
    · exact False.elim bad
    · exact False.elim bad
    · exact ⟨⟨p, (flat_marked_forbidden_pool_member_step cones data p).mp member⟩, bad⟩
  refine ⟨forward, backward, ?_, ?_⟩
  · intro p
    rfl
  · rintro ⟨⟨v, member⟩, bad⟩
    rcases v with c | (l | p)
    · exact False.elim bad
    · exact False.elim bad
    · rfl

theorem flat_marked_forbidden_pool_excluded_count_step (cones : FiniteListing C)
    (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) (forbidden : P → Prop) :
    selectionSize (subtypeListing (sumListing cones (sumListing limbos cores))
      (fun v => v = .inr (.inr entry) ∨
        ¬ Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry)))
          (.inl portal) v)).elements
      (fun v => flatMarkedLiftForbidden forbidden v.val) =
    selectionSize (subtypeListing cores
      (fun p => p = entry ∨ ¬ Reach (deleteVertex data.core.val entry) focus p)).elements
      (fun p => forbidden p.val) := by
  rw [← selection_size_listing, ← selection_size_listing]
  let labels := flatMarkedForbiddenPoolPropagationLabels cones data forbidden
  exact (bijection_listing_length _ _ labels.forward labels.backward
    labels.left_inverse labels.right_inverse).symm

theorem flat_marked_forbidden_pool_available_count_step (cones : FiniteListing C)
    (limbos : FiniteListing L) (cores : FiniteListing P)
    {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) (forbidden : P → Prop) :
    (subtypeListing (subtypeListing (sumListing cones (sumListing limbos cores))
      (fun v => v = .inr (.inr entry) ∨
        ¬ Reach (deleteVertex (flatMarkedShellRelation data) (.inr (.inr entry)))
          (.inl portal) v))
      (fun v => ¬ flatMarkedLiftForbidden forbidden v.val)).elements.length =
    limbos.elements.length +
      (subtypeListing (subtypeListing cores
        (fun p => p = entry ∨ ¬ Reach (deleteVertex data.core.val entry) focus p))
        (fun p => ¬ forbidden p.val)).elements.length := by
  rw [flat_marked_forbidden_pool_size, flat_marked_forbidden_pool_size,
    flat_marked_forbidden_pool_excluded_count_step cones limbos cores data forbidden,
    flat_marked_shell_permitted_pool_size_step cones limbos cores data]
  have bounded := selection_size_complement (subtypeListing cores
    (fun p => p = entry ∨ ¬ Reach (deleteVertex data.core.val entry) focus p)).elements
    (fun p => forbidden p.val)
  omega

theorem flat_marked_forbidden_terminal_pool_count (cores : FiniteListing P)
    {entry : P} (core : FlatStrongGraph P entry) (forbidden : P → Prop) :
    selectionSize (subtypeListing cores
      (fun p => p = entry ∨ ¬ Reach (deleteVertex core.val entry) entry p)).elements
      (fun p => forbidden p.val) = selectionSize cores.elements forbidden := by
  have allowed : ∀ p : P, p = entry ∨ ¬ Reach (deleteVertex core.val entry) entry p := by
    intro p
    classical
    by_cases same : p = entry
    · exact Or.inl same
    · exact Or.inr (fun path => same
        (deleted_sink_reach_eq (fun q edge => edge.1 rfl) path))
  rw [← selection_size_listing, ← selection_size_listing]
  exact bijection_listing_length _ _ (fun p => ⟨p.val.val, p.property⟩)
    (fun p => ⟨⟨p.val, allowed p.val⟩, p.property⟩)
    (fun _ => rfl) (fun _ => rfl)

/-- A literal assembled shell tower. Each step uses the actual child relation
and its physical forbidden labels; there is no scalar pool/count hypothesis. -/
inductive FlatMarkedForbiddenPoolTower : (V : Type u) → FiniteListing V →
    (V → V → Prop) → V → V → (V → Prop) → Nat → Nat → List Nat → Prop where
  | terminal {P : Type u} (cores : FiniteListing P) {entry : P}
      (core : FlatStrongGraph P entry) (forbidden : P → Prop) :
      FlatMarkedForbiddenPoolTower P cores core.val entry entry forbidden
        cores.elements.length (selectionSize cores.elements forbidden) []
  | step {C L P : Type u} (cones : FiniteListing C) (limbos : FiniteListing L)
      (cores : FiniteListing P) {portal : C} {entry focus : P}
      (data : FlatMarkedShellData C L P portal entry focus) (forbidden : P → Prop)
      {finalSize excluded : Nat} {gammas : List Nat}
      (child : FlatMarkedForbiddenPoolTower P cores data.core.val entry focus forbidden
        finalSize excluded gammas) :
      FlatMarkedForbiddenPoolTower (Sum C (Sum L P))
        (sumListing cones (sumListing limbos cores)) (flatMarkedShellRelation data)
        (.inr (.inr entry)) (.inl portal) (flatMarkedLiftForbidden forbidden)
        finalSize excluded (limbos.elements.length :: gammas)

theorem flat_marked_forbidden_pool_WHOLE_tower_counts {V : Type u}
    {vertices : FiniteListing V} {E : V → V → Prop} {h mark : V}
    {forbidden : V → Prop} {finalSize excluded : Nat} {gammas : List Nat}
    (tower : FlatMarkedForbiddenPoolTower V vertices E h mark forbidden finalSize excluded gammas) :
    (subtypeListing vertices (fun p => p = h ∨ ¬ Reach (deleteVertex E h) mark p)).elements.length =
        finalSize + gammas.sum ∧
    selectionSize (subtypeListing vertices
      (fun p => p = h ∨ ¬ Reach (deleteVertex E h) mark p)).elements
      (fun p => forbidden p.val) = excluded ∧
    (subtypeListing (subtypeListing vertices
      (fun p => p = h ∨ ¬ Reach (deleteVertex E h) mark p))
      (fun p => ¬ forbidden p.val)).elements.length = finalSize + gammas.sum - excluded := by
  induction tower with
  | terminal cores core forbidden =>
    have total := flat_marked_terminal_core_pool_size cores core
    have removed := flat_marked_forbidden_terminal_pool_count cores core forbidden
    refine ⟨?_, removed, ?_⟩
    · simpa only [List.sum_nil, Nat.add_zero] using total
    · rw [flat_marked_forbidden_pool_size, total, removed]
      rfl
  | step cones limbos cores data forbidden child ih =>
    have total := flat_marked_shell_permitted_pool_size_step cones limbos cores data
    have removed := flat_marked_forbidden_pool_excluded_count_step cones limbos cores data forbidden
    rw [ih.1] at total
    rw [ih.2.1] at removed
    have total' : _ = _ := total
    rw [List.sum_cons]
    refine ⟨?_, removed, ?_⟩
    · omega
    · rw [flat_marked_forbidden_pool_size, total', removed]
      omega

theorem flat_marked_forbidden_pool_WHOLE_tower_members {V : Type u}
    {vertices : FiniteListing V} {E : V → V → Prop} {h mark : V}
    {forbidden : V → Prop} {finalSize excluded : Nat} {gammas : List Nat}
    (tower : FlatMarkedForbiddenPoolTower V vertices E h mark forbidden finalSize excluded gammas) :
    ∀ p, forbidden p → p = h ∨ ¬ Reach (deleteVertex E h) mark p := by
  induction tower with
  | @terminal P cores entry core forbidden =>
    intro p _
    classical
    by_cases same : p = entry
    · exact Or.inl same
    · exact Or.inr (fun path => same
        (deleted_sink_reach_eq (fun q edge => edge.1 rfl) path))
  | step cones limbos cores data forbidden child ih =>
    intro v bad
    rcases v with c | (l | p)
    · exact False.elim bad
    · exact False.elim bad
    · exact (flat_marked_forbidden_pool_member_step cones data p).mpr (ih p bad)

theorem flat_marked_forbidden_pool_WHOLE_tower_degree_native {V C L : Type u}
    {vertices : FiniteListing V} {E : V → V → Prop} {h mark : V}
    {forbidden : V → Prop} {finalSize excluded : Nat} {gammas : List Nat}
    (tower : FlatMarkedForbiddenPoolTower V vertices E h mark forbidden finalSize excluded gammas)
    (cones : FiniteListing C) (limbos : FiniteListing L) (portal : C) (j : Nat) :
    finiteCardinality ⟨subtypeListing
      (flatMarkedForbiddenPoolFactorListing cones limbos
        (subtypeListing vertices (fun p => p = h ∨ ¬ Reach (deleteVertex E h) mark p))
        portal (fun p => forbidden p.val))
      (fun factor => flatMarkedConePortalDegree cones portal factor.val.1 = j)⟩ =
    (flatMarkedConePortalNative cones.elements.length j).toNat *
      flatMarkedLimboNative limbos.elements.length (finalSize + gammas.sum - excluded) *
        (2 ^ (finalSize + gammas.sum - excluded) - if limbos.elements.length = 0 then 1 else 0) := by
  have counts := flat_marked_forbidden_pool_WHOLE_tower_counts tower
  rw [flat_marked_forbidden_pool_WHOLE_degree_native_count cones limbos
    (subtypeListing vertices (fun p => p = h ∨ ¬ Reach (deleteVertex E h) mark p))
    portal (fun p => forbidden p.val) j, counts.1, counts.2.1]

end ReducibleFlow.Formal

