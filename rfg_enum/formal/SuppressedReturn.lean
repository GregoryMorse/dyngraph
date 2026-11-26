module
public import SingleExit
public import ContractionHU
public import InjectiveRestriction

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Suppressing the fresh return vertex inserts the single exit-entry arc.
The vertex set is the actual block, so recursion strictly reduces size. -/
def suppressedReturn (E : V → V → Prop) (S : V → Prop) (a b : {v // S v})
    (x y : {v // S v}) : Prop := E x.val y.val ∨ (x = a ∧ y = b)

theorem return_unique_predecessor {E : V → V → Prop} {S : V → Prop}
    {a b : {v // S v}} (exit : ExitSource E S a.val)
    (unique : ∀ w, ExitSource E S w → w = a.val) :
    UniquePredecessor (returnRelation E S b) (some a) none := by
  refine ⟨exit.2, by simp, ?_⟩
  intro x edge
  cases x with
  | none => exact False.elim edge
  | some x =>
      exact Or.inl (congrArg some (Subtype.ext (unique x.val ⟨x.property, edge⟩)))

theorem suppressed_return_strong {E : V → V → Prop} {S : V → Prop}
    (a b : {v // S v})
    (strong : ∀ x y, S x → S y → Reach (inside E S) x y) :
    Strong (suppressedReturn E S a b) := by
  intro x y
  have pure := return_pure_reach (b := b) (a := x) (w := y)
    (strong x.val y.val x.property y.property)
  have helper : ∀ p q : Option {v // S v},
      Reach (inside (returnRelation E S b) (fun v => v ≠ none)) p q →
      ∀ x y : {v // S v}, p = some x → q = some y →
        Reach (suppressedReturn E S a b) x y := by
    intro p q path
    induction path with
    | refl =>
        intro x y first second
        have same := Option.some.inj (first.symm.trans second)
        subst y
        exact .refl
    | @tail p q _ edge ih =>
        intro x y first last
        cases p with
        | none => exact False.elim (edge.1 rfl)
        | some p =>
          cases q with
          | none => exact False.elim (edge.2.1 rfl)
          | some q =>
            have previous := ih x p first rfl
            have same := Option.some.inj last
            subst y
            exact .tail previous (Or.inl edge.2.2)
  exact helper _ _ pure x y rfl rfl

theorem suppressed_return_everywhere {E : V → V → Prop} {S : V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (a b : {v // S v}) (exit : ExitSource E S a.val)
    (unique : ∀ w, ExitSource E S w → w = a.val)
    (strong : ∀ x y, S x → S y → Reach (inside E S) x y)
    (allReturn : ∀ root, T1T2Collapse (returnRelation E S b) root) :
    ∀ root, T1T2Collapse (suppressedReturn E S a b) root := by
  classical
  let pred := return_unique_predecessor (b := b) exit unique
  let embed : {v // S v} → Survivors (none : Option {v // S v}) :=
    fun x => ⟨some x, by simp⟩
  have injective : ∀ x y, embed x = embed y → x = y := by
    intro x y same
    exact Option.some.inj (congrArg Subtype.val same)
  have edges : ∀ x y, suppressedReturn E S a b x y →
      contractRelation (returnRelation E S b) (some a) none pred.2.1 (embed x) (embed y) := by
    intro x y edge
    rcases edge with old | ⟨first, second⟩
    · exact ⟨some x, some y, old,
        mergeMap_survivor _ _ _ (embed x), mergeMap_survivor _ _ _ (embed y)⟩
    · subst x; subst y
      exact ⟨none, some b, rfl, mergeMap_removed _ _ _, mergeMap_survivor _ _ _ (embed b)⟩
  intro root
  have path : Reach (returnRelation E S b) (some root) none := by
    have pure := return_pure_reach (b := b) (a := root) (w := a)
      (strong root.val a.val root.property a.property)
    exact .tail (reach_mono (fun _ _ edge => edge.2.2) pure) exit.2
  have hu := hu_contract_forward pred (embed root) path (collapse_hu (allReturn (some root)))
  have restricted := hu_injective_pullback embed injective edges hu
  exact (finite_collapse_iff_hu (subtypeVertices S vertices)
    (subtypeVertices_complete vertices (fun v _ => complete v))
    (suppressed_return_strong a b strong root)).mpr restricted

end ReducibleFlow.Formal

