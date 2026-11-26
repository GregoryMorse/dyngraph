module
public import CircularNull

@[expose] public section

/-! Indexed circular node records. A maintained frontier selects logical
allocation handles; this is not yet a finite-word recycling allocator.
Inactive payloads may remain, as removed Python nodes retain their data.
Every inactive link is null. Rows and coherence predicates are proof data. -/
namespace DynamicLexBFS.CircularIndex
variable {ρ α : Type} [DecidableEq ρ] [DecidableEq α]

structure State (ρ α : Type) where
  nodes : CircularFamily.State ρ Nat
  index : ρ → α → Option Nat
  payload : Nat → Option α
  counts : ρ → Nat
  nextId : Nat

def put {β γ : Type} [DecidableEq β] (f : β → γ) (key : β) (value : γ) : β → γ :=
  fun v => if v = key then value else f v

def putIndex (index : ρ → α → Option Nat) (p : ρ) (v : α) (handle : Option Nat) : ρ → α → Option Nat :=
  put index p (put (index p) v handle)

structure Model (state : State ρ α) (rows : ρ → List Nat) : Prop where
  family : CircularFamily.Model state.nodes rows
  inactive : CircularNull.Null state.nodes.heap rows
  bounded : ∀ p h, h ∈ rows p → h < state.nextId
  sizes : ∀ p, state.counts p = (rows p).length
  coherent : ∀ p v h, state.index p v = some h ↔ h ∈ rows p ∧ state.payload h = some v
  live_data : ∀ p h, h ∈ rows p → ∃ v, state.payload h = some v
  future_data : ∀ h, state.nextId ≤ h → state.payload h = none

def empty : State ρ α := ⟨CircularFamily.empty,fun _ _ => none,fun _ => none,fun _ => 0,0⟩

omit [DecidableEq ρ] [DecidableEq α] in
theorem empty_model : Model (empty : State ρ α) (fun _ => []) := by
  refine ⟨CircularFamily.empty_model,CircularNull.empty_null,?_,?_,?_,?_,?_⟩
  · intro p h hh
    simp at hh
  · intro p
    rfl
  · intro p v h
    simp [empty]
  · intro p h hh
    simp at hh
  · intro h _
    rfl

omit [DecidableEq ρ] [DecidableEq α] in
theorem fresh_handle (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows) :
    ∀ p, state.nextId ∉ rows p := by
  intro p hp
  exact Nat.lt_irrefl state.nextId (hm.bounded p state.nextId hp)

omit [DecidableEq ρ] [DecidableEq α] in
theorem fresh_fields (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows) :
    state.nodes.heap.next state.nextId = none ∧ state.nodes.heap.prev state.nextId = none :=
  hm.inactive state.nextId (fresh_handle state rows hm)

omit [DecidableEq ρ] [DecidableEq α] in
theorem fresh_payload (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows) :
    state.payload state.nextId = none := hm.future_data state.nextId (Nat.le_refl _)

omit [DecidableEq ρ] [DecidableEq α] in
theorem lookup_bound (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows)
    (p : ρ) (v : α) (h : Nat) (hh : state.index p v = some h) : h < state.nextId :=
  hm.bounded p h ((hm.coherent p v h).mp hh).1

omit [DecidableEq ρ] [DecidableEq α] in
theorem lookup_none (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows) (p : ρ) (v : α) :
    state.index p v = none ↔ ∀ h ∈ rows p, state.payload h ≠ some v := by
  constructor
  · intro hi h hh hd
    have he := (hm.coherent p v h).mpr ⟨hh,hd⟩
    rw [hi] at he
    cases he
  · intro ha
    cases hi : state.index p v with
    | none => rfl
    | some h =>
      have hh := (hm.coherent p v h).mp hi
      exact False.elim (ha h hh.1 hh.2)

omit [DecidableEq ρ] [DecidableEq α] in
theorem payload_unique (state : State ρ α) (rows : ρ → List Nat) (hm : Model state rows)
    (p : ρ) (h k : Nat) (v : α) (hh : h ∈ rows p) (hk : k ∈ rows p)
    (hd : state.payload h = some v) (kd : state.payload k = some v) : h = k :=
  Option.some.inj (((hm.coherent p v h).mpr ⟨hh,hd⟩).symm.trans ((hm.coherent p v k).mpr ⟨hk,kd⟩))

theorem put_index_same (index : ρ → α → Option Nat) (p : ρ) (v : α) (h : Option Nat) :
    putIndex index p v h p v = h := by simp [putIndex,put]

theorem put_index_other_owner (index : ρ → α → Option Nat) (p q : ρ) (v w : α) (h : Option Nat)
    (hq : q ≠ p) : putIndex index p v h q w = index q w := by simp [putIndex,put,hq]

theorem put_index_other_value (index : ρ → α → Option Nat) (p : ρ) (v w : α) (h : Option Nat)
    (hw : w ≠ v) : putIndex index p v h p w = index p w := by simp [putIndex,put,hw]

end DynamicLexBFS.CircularIndex
