module
public import NamedReplay
public import InitialState

@[expose] public section

namespace DynamicLexBFS.NamedInitial
open History Completion
variable {α : Type} [DecidableEq α]

def state (r : α) (V : List α) : StoredMachine.State α :=
  ⟨(InitialState.create r V).state,fun _ => false⟩

theorem state_eq (r : α) (V : List α) :
    state r V = LeafMachine.project (InitialState.start r V) := by
  rfl

theorem state_model (r : α) (V : List α) (hr : r ∈ V) (hn : V.Nodup) :
    StoredMachine.Model (state r V) [] (Size.initial r V) := by
  rw [state_eq]
  exact LeafMachine.model_project (InitialState.start r V) [] (Size.initial r V)
    (InitialState.start_model r V hr hn)

def search (succ : α → List α) (r : α) (V order : List α) :
    Option (StoredMachine.State α) × Nat :=
  let created := InitialState.create r V
  let initial : StoredMachine.State α := ⟨created.state,fun _ => false⟩
  let out := NamedReplay.replay succ 1 order initial
  (out.1,created.charge+out.2+1)

theorem search_correct_cost (E : α → α → Bool) (succ : α → List α)
    (r : α) (V order : List α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w = true) (hs : ∀ v, (succ v).Nodup) :
    ∃ next, (search succ r V order).1 = some next ∧
      StoredMachine.Model next order (run E 1 order (Size.initial r V)) ∧
      (search succ r V order).2 ≤
        50*NamedReplay.rowWork succ order+54*order.length+15*V.length+27 := by
  obtain ⟨next,he,hm,hcost⟩ := NamedReplay.replay_correct_cost E succ r (state r V) []
    order (Size.initial r V) 1 (state_model r V hr hn) ho.2.2.2 ha hs
  have hinit := (InitialState.create_correct_cost r V hr hn).2
  refine ⟨next,he,?_,?_⟩
  · simpa only [List.nil_append] using hm
  · change (InitialState.create r V).charge+(NamedReplay.replay succ 1 order (state r V)).2+1 ≤ _
    omega

theorem registered_charge (E : α → α → Bool) (succ : α → List α)
    (r : α) (V order : List α) (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V)
    (ho : RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w = true) (hs : ∀ v, (succ v).Nodup) :
    (search succ r V order).2 ≤ 50*NamedReplay.rowWork succ V+69*V.length+27 := by
  have hsubset : ∀ v ∈ order, v ∈ V := by
    intro v hv
    exact reachable_in E r V hc hr v ((ho.2.2.1 v).mpr hv)
  have hlen := Size.length_subset order V ho.2.1 hsubset
  have hrows : NamedReplay.rowWork succ order ≤ NamedReplay.rowWork succ V :=
    Size.weight_subset (fun v => (succ v).length) order V ho.2.1 hsubset
  have hcost := (search_correct_cost E succ r V order hr hn ho ha hs).choose_spec.2.2
  omega

omit [DecidableEq α] in
theorem row_work_arcs (E : α → α → Bool) (succ : α → List α) (V : List α)
    (hn : V.Nodup) (hc : Closed E V)
    (ha : ∀ v w, w ∈ succ v ↔ E v w = true) (hs : ∀ v, (succ v).Nodup) :
    NamedReplay.rowWork succ V = Size.arcs E V := by
  have hd : ∀ v ∈ V, (succ v).length = Size.degree E V v := by
    intro v hv
    have hp : (succ v).Perm (V.filter (E v)) := by
      apply (List.perm_ext_iff_of_nodup (hs v) (hn.filter (E v))).mpr
      intro w
      constructor
      · intro hw
        exact List.mem_filter.mpr ⟨hc v hv w ((ha v w).mp hw),(ha v w).mp hw⟩
      · intro hw
        exact (ha v w).mpr (List.mem_filter.mp hw).2
    exact hp.length_eq
  change (V.map (fun v => (succ v).length)).sum = (V.map (Size.degree E V)).sum
  exact congrArg List.sum (List.map_congr_left hd)

theorem graph_charge (E : α → α → Bool) (succ : α → List α)
    (r : α) (V order : List α) (hr : r ∈ V) (hn : V.Nodup) (hc : Closed E V)
    (ho : RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w = true) (hs : ∀ v, (succ v).Nodup) :
    (search succ r V order).2 ≤ 50*Size.arcs E V+69*V.length+27 := by
  have hb := registered_charge E succ r V order hr hn hc ho ha hs
  rw [row_work_arcs E succ V hn hc ha hs] at hb
  exact hb

end DynamicLexBFS.NamedInitial
