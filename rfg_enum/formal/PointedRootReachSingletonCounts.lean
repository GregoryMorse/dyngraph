module
public import PointedRootReachEntryCache

@[expose] public section

/-! Literal singleton orbit count with loops: two full directed relations,
empty diagonal or present diagonal. Root-preserving quotient retains both. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

noncomputable def singletonEntryOrbitToBool (_vertices : FiniteListing V) (h : V) :
    Quotient (rootedFamilySetoid h (fun E => sccSourceLoopFamily true E ∧ Flow E h)) → Bool := by
  classical
  exact Quotient.lift (fun graph => decide (graph.val h h)) (by
    intro first second related
    obtain ⟨iso, roots⟩ := related
    have diagonal := iso.edge_iff h h
    rw [roots] at diagonal
    exact congrArg (fun p : Prop => @decide p (Classical.propDecidable p)) (propext diagonal))

def singletonEntryBoolGraph (h : V) (single : ∀ v, v = h) (flag : Bool) :
    {E : V → V → Prop // sccSourceLoopFamily true E ∧ Flow E h} :=
  ⟨fun _ _ => flag = true, True.intro, fun vertex => by rw [single vertex]; exact Reach.refl⟩

noncomputable def singletonEntryOrbitBoolLabels (vertices : FiniteListing V) (h : V) (single : ∀ v, v = h) :
    LabelIso (Quotient (rootedFamilySetoid h (fun E => sccSourceLoopFamily true E ∧ Flow E h))) Bool where
  forward := singletonEntryOrbitToBool vertices h
  backward flag := Quotient.mk _ (singletonEntryBoolGraph h single flag)
  left_inverse := by
    classical
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h graph =>
      apply Quotient.sound
      refine ⟨{ forward := id
                backward := id
                left_inverse := fun _ => rfl
                right_inverse := fun _ => rfl
                edge_iff := ?_ }, rfl⟩
      intro a b
      change decide (graph.val h h) = true ↔ graph.val a b
      rw [single a, single b]
      exact decide_eq_true_iff
  right_inverse := by
    classical
    intro flag
    unfold singletonEntryOrbitToBool
    dsimp only [Quotient.lift, Quotient.mk, singletonEntryBoolGraph]
    change @decide (flag = true) (Classical.propDecidable _) = flag
    cases flag <;> simp

theorem singleton_entry_reach_whole_loops_orbit_count (vertices : FiniteListing V) (h : V) (single : ∀ v, v = h) :
    (rootedGraphFamilyOrbitListing vertices h (fun E => sccSourceLoopFamily true E ∧ Flow E h)).elements.length = 2 := by
  have counted := bijection_listing_length (rootedGraphFamilyOrbitListing vertices h _)
    boolListing (singletonEntryOrbitBoolLabels vertices h single).forward
    (singletonEntryOrbitBoolLabels vertices h single).backward
    (singletonEntryOrbitBoolLabels vertices h single).left_inverse
    (singletonEntryOrbitBoolLabels vertices h single).right_inverse
  exact counted

end ReducibleFlow.Formal

