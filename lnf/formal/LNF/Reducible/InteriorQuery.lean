module

public import LNF.Reducible.LocalCollection

public section

/-! Prospective queries depend only on links to proper descendants of the
query header. Boundary links may be NONE, the header itself, or an ancestor;
all of them stop the climb. This primitive relation supports simultaneous
new-forest reconstruction without assuming representative/oracle equality. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u}

/-- Equality of each interior parent link, rather than equality of query outputs. -/
@[expose] def InteriorLinksAgree (J : Jungle V) (left right : V → Option V) (head : V) : Prop :=
  ∀ v, J.Anc head v → ∀ p, J.Anc head p → head ≠ p → (left v = some p ↔ right v = some p)

theorem interiorLinksAgree_refl (J : Jungle V) (headers : V → Option V) (head : V) :
    InteriorLinksAgree J headers headers head := fun _ _ _ _ _ => Iff.rfl

theorem interiorLinksAgree_symm (J : Jungle V) (left right : V → Option V) (head : V)
    (same : InteriorLinksAgree J left right head) : InteriorLinksAgree J right left head :=
  fun v below p inner different => (same v below p inner different).symm

theorem interiorLinksAgree_trans (J : Jungle V) (first second third : V → Option V) (head : V)
    (left : InteriorLinksAgree J first second head) (right : InteriorLinksAgree J second third head) :
    InteriorLinksAgree J first third head :=
  fun v below p inner different => (left v below p inner different).trans (right v below p inner different)

/-- Even a boundary parent change preserves the exact stopping position and length. -/
theorem climbRun_interior_frame (J : Jungle V) (left right : V → Option V) (head : V)
    (leftLinks : ∀ v p, left v = some p → J.Anc p v)
    (rightLinks : ∀ v p, right v = some p → J.Anc p v)
    (same : InteriorLinksAgree J left right head) {x result : V} {n : Nat}
    (run : ClimbRun J left head x result n) (below : J.Anc head x) :
    ClimbRun J right head x result n := by
  revert below
  induction run with
  | @stop v stopped =>
    intro below
    apply ClimbRun.stop
    cases link : right v with
    | none => exact Or.inl link
    | some p =>
      by_cases contains : intervalAncestor J p head
      · exact Or.inr ⟨p, link, contains⟩
      · have inner := climb_next_subtree J right rightLinks v head p below link contains
        have oldLink := (same v below p inner.1 inner.2).mpr link
        exact False.elim (climb_stop_disjoint stopped oldLink contains)
  | @step v p result n link continues previous ih =>
    intro below
    have inner := climb_next_subtree J left leftLinks v head p below link continues
    exact ClimbRun.step ((same v below p inner.1 inner.2).mp link) continues (ih inner.1)

theorem findLoopHead_interior_frame (J : Jungle V) (left right : V → Option V)
    (leftStrict : StrictHeaders J left) (rightStrict : StrictHeaders J right)
    (leftLinks : ∀ v p, left v = some p → J.Anc p v)
    (rightLinks : ∀ v p, right v = some p → J.Anc p v) (head x : V)
    (same : InteriorLinksAgree J left right head) (below : J.Anc head x) :
    findLoopHead J left leftStrict x head = findLoopHead J right rightStrict x head := by
  obtain ⟨n, run, _⟩ := findLoopHead_run J left leftStrict x head
  have transported := climbRun_interior_frame J left right head leftLinks rightLinks same run below
  exact (findLoopHead_correct J right rightStrict x head).2 _ n transported

/-- Primitive interior links derive agreement with an actual static processing stage. -/
theorem repairQuery_stage_owner (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (processed : List V) (stage : CollapseState V)
    (structureInv : StageInvariant I.jungle processed stage) (members : MemberInvariant processed stage)
    (head : V) (previous : ∀ p, p ∈ processed → I.jungle.pre (some head) < I.jungle.pre (some p))
    (same : InteriorLinksAgree I.jungle (effectiveHeaders headers overlay.heads) stage.headers head)
    (x : V) (below : I.jungle.Anc head x) : repairQuery I headers overlay proper head x = stage.owner x := by
  have frame := findLoopHead_interior_frame I.jungle (effectiveHeaders headers overlay.heads) stage.headers
    (properEffective_strict I.jungle headers overlay proper) (stage_strict_headers I.jungle processed stage structureInv)
    (fun v p link => (proper v p link).1) (fun v p link => (structureInv.links v p link).1) head x same below
  exact frame.trans (stage_findLoopHead_eq_owner I.jungle processed stage members
    (stage_strict_headers I.jungle processed stage structureInv) head previous x)

end LNF.Reducible
