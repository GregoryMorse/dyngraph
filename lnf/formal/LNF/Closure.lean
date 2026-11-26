module

public import LNF.Reachability

public section

/-! Least predecessor closures. These semantics are used to specify collapse
collections; the finite worklist implementation/refinement is a separate job. -/

set_option autoImplicit false

namespace LNF

open ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- Seeds and repeated incoming-step expansion, without an assumed fixed point. -/
inductive PredClosure (step : V -> V -> Prop) (seeds : V -> Prop) : V -> Prop where
  | seed {v : V} : seeds v -> PredClosure step seeds v
  | pred {w v : V} : step w v -> PredClosure step seeds v -> PredClosure step seeds w

theorem closure_least {step : V -> V -> Prop} {seeds P : V -> Prop}
    (contains : forall v, seeds v -> P v)
    (closed : forall w v, step w v -> P v -> P w)
    {v : V} (member : PredClosure step seeds v) : P v := by
  induction member with
  | seed h => exact contains _ h
  | pred edge _ ih => exact closed _ _ edge ih

theorem closure_of_reach {step : V -> V -> Prop} {seeds : V -> Prop} {a b : V}
    (walk : Reach step a b) (member : PredClosure step seeds b) :
    PredClosure step seeds a := by
  induction walk with
  | refl => exact member
  | tail _ edge ih => exact ih (PredClosure.pred edge member)

theorem closure_iff_reaches_seed {step : V -> V -> Prop} {seeds : V -> Prop} {v : V} :
    PredClosure step seeds v <-> exists s, seeds s /\ Reach step v s := by
  constructor
  . intro member
    induction member with
    | seed h => exact Exists.intro _ (And.intro h Reach.refl)
    | pred edge _ ih =>
      rcases ih with ⟨s, hs, walk⟩
      exact Exists.intro s (And.intro hs (reach_trans (reach_edge edge) walk))
  . intro member
    rcases member with ⟨s, hs, walk⟩
    exact closure_of_reach walk (PredClosure.seed hs)

theorem closure_mono {step next : V -> V -> Prop} {seeds more : V -> Prop} {v : V}
    (edges : forall a b, step a b -> next a b)
    (starts : forall a, seeds a -> more a)
    (member : PredClosure step seeds v) : PredClosure next more v := by
  induction member with
  | seed h => exact PredClosure.seed (starts _ h)
  | pred edge _ ih => exact PredClosure.pred (edges _ _ edge) ih

theorem closure_add_seeds {step : V -> V -> Prop} {left right : V -> Prop} {v : V} :
    PredClosure step (fun a => left a \/ right a) v <->
      PredClosure step left v \/ PredClosure step right v := by
  constructor
  . intro member
    induction member with
    | seed h =>
      cases h with
      | inl h => exact Or.inl (PredClosure.seed h)
      | inr h => exact Or.inr (PredClosure.seed h)
    | pred edge _ ih =>
      cases ih with
      | inl h => exact Or.inl (PredClosure.pred edge h)
      | inr h => exact Or.inr (PredClosure.pred edge h)
  . intro member
    cases member with
    | inl h => exact closure_mono (fun _ _ e => e) (fun _ s => Or.inl s) h
    | inr h => exact closure_mono (fun _ _ e => e) (fun _ s => Or.inr s) h

/-- Exact semantic criterion for a graph change to preserve a closure. -/
theorem closure_stable {step next : V -> V -> Prop} {seeds : V -> Prop}
    (inclusion : forall a b, step a b -> next a b)
    (closed : forall a b, next a b -> PredClosure step seeds b -> PredClosure step seeds a)
    (v : V) : PredClosure next seeds v <-> PredClosure step seeds v := by
  constructor
  . exact closure_least (fun _ s => PredClosure.seed s) closed
  . exact closure_mono inclusion (fun _ s => s)

end LNF
