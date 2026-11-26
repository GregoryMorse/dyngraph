module
public import WordHashCommonBackendUnwindControl

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendTailLoop
universe u v

def sequence {α : Type u} (first second : α → α × Nat) (state : α) : α × Nat :=
  let before:=first state
  let after:=second before.1
  (after.1,before.2+after.2)

theorem sequence_state {α : Type u} (first second : α → α × Nat) (state : α) :
    (sequence first second state).1=(second (first state).1).1 := rfl

theorem sequence_count {α : Type u} (first second : α → α × Nat) (state : α) :
    (sequence first second state).2=(first state).2+(second (first state).1).2 := rfl

def run {α : Type u} (guard : α → (α × Bool) × Nat) (body : α → α × Nat) (measure : α → Nat)
    (decrease : ∀ state,Not ((guard state).1.2=true) → measure (body (guard state).1.1).1<measure state) (state : α) : α :=
  let checked:=guard state
  if checked.1.2 then checked.1.1 else run guard body measure decrease (body checked.1.1).1
termination_by measure state
decreasing_by exact decrease state (by assumption)

def profile {α : Type u} (guard : α → (α × Bool) × Nat) (body : α → α × Nat) (measure : α → Nat)
    (decrease : ∀ state,Not ((guard state).1.2=true) → measure (body (guard state).1.1).1<measure state) (state : α) : α × Nat :=
  let checked:=guard state
  if checked.1.2 then (checked.1.1,checked.2)
  else
    let moved:=body checked.1.1
    let returned:=profile guard body measure decrease moved.1
    (returned.1,checked.2+moved.2+returned.2)
termination_by measure state
decreasing_by exact decrease state (by assumption)

theorem run_eq_profile {α : Type u} (guard : α → (α × Bool) × Nat) (body : α → α × Nat) (measure : α → Nat)
    (decrease : ∀ state,Not ((guard state).1.2=true) → measure (body (guard state).1.1).1<measure state) (state : α) :
    run guard body measure decrease state=(profile guard body measure decrease state).1 := by
  rw [run,profile]
  split
  · rfl
  · exact run_eq_profile guard body measure decrease (body (guard state).1.1).1
termination_by measure state
decreasing_by exact decrease state (by assumption)

theorem run_refines {α : Type u} {β : Type v} (guard : α → (α × Bool) × Nat) (body : α → α × Nat) (measure : α → Nat)
    (decrease : ∀ state,Not ((guard state).1.2=true) → measure (body (guard state).1.1).1<measure state)
    (rel : α → β → Prop) (spec : β → β)
    (halt : ∀ state reference,rel state reference → (guard state).1.2=true → rel (guard state).1.1 (spec reference))
    (step : ∀ state reference,rel state reference → Not ((guard state).1.2=true) →
      ∃ next,rel (body (guard state).1.1).1 next ∧ spec next=spec reference)
    (state : α) (reference : β) (h : rel state reference) :
    rel (run guard body measure decrease state) (spec reference) := by
  rw [run]
  split
  · rename_i stopped
    exact halt state reference h stopped
  · rename_i continuing
    obtain ⟨next,hr,hs⟩:=step state reference h continuing
    have ih:=run_refines guard body measure decrease rel spec halt step (body (guard state).1.1).1 next hr
    rw [hs] at ih
    exact ih
termination_by measure state
decreasing_by exact decrease state (by assumption)

theorem profile_bound {α : Type u} {β : Type v} (guard : α → (α × Bool) × Nat) (body : α → α × Nat) (measure : α → Nat)
    (decrease : ∀ state,Not ((guard state).1.2=true) → measure (body (guard state).1.1).1<measure state)
    (rel : α → β → Prop) (budget : β → Nat)
    (halt : ∀ state reference,rel state reference → (guard state).1.2=true → (guard state).2≤budget reference)
    (step : ∀ state reference,rel state reference → Not ((guard state).1.2=true) →
      ∃ next,rel (body (guard state).1.1).1 next ∧ (guard state).2+(body (guard state).1.1).2+budget next≤budget reference)
    (state : α) (reference : β) (h : rel state reference) :
    (profile guard body measure decrease state).2≤budget reference := by
  rw [profile]
  split
  · rename_i stopped
    exact halt state reference h stopped
  · rename_i continuing
    obtain ⟨next,hr,hc⟩:=step state reference h continuing
    have ih:=profile_bound guard body measure decrease rel budget halt step (body (guard state).1.1).1 next hr
    exact Nat.le_trans (Nat.add_le_add_left ih ((guard state).2+(body (guard state).1.1).2)) hc
termination_by measure state
decreasing_by exact decrease state (by assumption)

end DynamicLexBFS.WordHashCommonBackendTailLoop
