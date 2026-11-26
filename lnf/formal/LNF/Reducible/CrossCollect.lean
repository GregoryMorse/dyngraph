module

public import LNF.Reducible.CrossSemantic
import LNF.Reducible.CollectFrames

public section

/-! The actual cross-insertion singleton collector reads the graph with (x,y),
not an artificial (x,h) edge. Excluded old direct members and the head are
never popped, giving exact list and failure agreement with the proved back
collector. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def maintainedCrossSourceCollection (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source target head : V) : CollectInputs V :=
  let current := withBackEdge I source target true
  let proper := maintained_empty_proper I registered unique state forest
  let D := dynamicCollection current state.headers emptyOverlay proper head (fun _ => false)
  { D with seeds := fun key => decide (D.lift source = key) }

def maintainedCrossBody (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (unique : I.vertices.Nodup) (state : MaintainedState V) (forest : ForestExact I state)
    (source target head : V) : Option (List V) :=
  let C := maintainedCrossSourceCollection I registered unique state forest source target head
  if state.headers (C.lift source) = some head then some [] else collectValidate C

/-- Both directions preserve the exact collected list, with every raw validation read retained. -/
theorem maintainedCrossSourceCollection_collect (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact I state) (source target head : V)
    (different : source ≠ head) (link : state.headers target = some head)
    (notSkipped : state.headers (findLoopHead I.jungle state.headers
      (maintained_strict_headers I registered unique state forest) source head) ≠ some head) :
    collectValidate (maintainedCrossSourceCollection I registered unique state forest source target head) =
      collectValidate (maintainedBackSourceCollection I registered unique state forest source head) := by
  let C := maintainedCrossSourceCollection I registered unique state forest source target head
  let B := maintainedBackSourceCollection I registered unique state forest source head
  have query : C.lift source ≠ head := findLoopHead_ne_query_header I.jungle state.headers
    (maintained_strict_headers I registered unique state forest) source head different
  have noHead : C.seeds head = false := by
    change decide (C.lift source = head) = false
    exact decide_eq_false query
  have seedClean : ∀ key, C.seeds key = true → C.eff key ≠ some C.head := by
    intro key selected
    have same : C.lift source = key := of_decide_eq_true selected
    subst key
    exact notSkipped
  have transport : ∀ old next : CollectInputs V,
      (old = C ∧ next = B) ∨ (old = B ∧ next = C) →
      ∀ body, collectValidate old = some body → collectValidate next = some body := by
    intro old next directions body success
    have fields : old.vertices = I.vertices ∧ next.vertices = I.vertices ∧
        old.head = head ∧ next.head = head ∧ old.back = next.back ∧ old.lift = next.lift ∧
        old.eff = state.headers ∧ next.eff = state.headers ∧ old.allowed = next.allowed ∧ old.seeds = C.seeds ∧ next.seeds = C.seeds := by
      rcases directions with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨oldVertices, nextVertices, oldHead, nextHead, sameBack, sameLift, oldEff, nextEff,
      sameAllowed, oldSeeds, nextSeeds⟩ := fields
    have registeredOld : ∀ v, v ∈ old.vertices := fun v => oldVertices.symm ▸ registered v
    have noSelf : old.seeds old.head = false := by
      rw [oldSeeds, oldHead]
      exact noHead
    have clean : ∀ key, old.seeds key = true → old.eff key ≠ some old.head := by
      intro key selected
      have oldSeed : C.seeds key = true := by simpa only [oldSeeds] using selected
      have result := seedClean key oldSeed
      change state.headers key ≠ some head at result
      simpa only [oldEff, oldHead] using result
    have noHeader := collected_body_excludes_head old registeredOld noSelf success
    apply collect_success_edge_frame old next registeredOld (oldVertices.trans nextVertices.symm)
      (oldHead.trans nextHead.symm) sameBack sameLift (oldEff.trans nextEff.symm) sameAllowed
      (oldSeeds.trans nextSeeds.symm) success
    intro v included w
    have outsideHead : v ≠ head := by
      intro same
      exact noHeader ((same.trans oldHead.symm) ▸ included)
    have noEff := collected_eff_excludes_head old registeredOld clean success included
    have outsideTarget : v ≠ target := by
      intro same
      have oldLink : old.eff v = some old.head := by
        rw [oldEff, oldHead, same]
        exact link
      exact noEff oldLink
    have noCross : ¬ (w = source ∧ v = target) := fun changed => outsideTarget changed.2
    have noBack : ¬ (w = source ∧ v = head) := fun changed => outsideHead changed.2
    rcases directions with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [C, B, maintainedCrossSourceCollection, maintainedBackSourceCollection, dynamicCollection,
        withBackEdge, if_neg noCross, if_neg noBack]
  cases crossRun : collectValidate C with
  | none =>
    cases backRun : collectValidate B with
    | none => rfl
    | some body =>
      have impossible := transport B C (Or.inr ⟨rfl, rfl⟩) body backRun
      rw [crossRun] at impossible
      contradiction
  | some body => exact (transport C B (Or.inl ⟨rfl, rfl⟩) body crossRun).symm


/-- The actual singleton and its old-member early return agree with the back branch, including failure. -/
theorem maintainedCrossBody_eq_back (I : CollapseInputs V)
    (registered : ∀ v, v ∈ I.vertices) (unique : I.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact I state) (source target head : V)
    (different : source ≠ head) (link : state.headers target = some head) :
    maintainedCrossBody I registered unique state forest source target head =
      maintainedBackBody I registered unique state forest source head := by
  let C := maintainedCrossSourceCollection I registered unique state forest source target head
  let B := maintainedBackSourceCollection I registered unique state forest source head
  change (if state.headers (C.lift source) = some head then some [] else collectValidate C) =
    (if state.headers (C.lift source) = some head then some [] else collectValidate B)
  by_cases skip : state.headers (C.lift source) = some head
  · simp only [if_pos skip]
  · simp only [if_neg skip]
    exact maintainedCrossSourceCollection_collect I registered unique state forest source target head different link skip

end LNF.Reducible
