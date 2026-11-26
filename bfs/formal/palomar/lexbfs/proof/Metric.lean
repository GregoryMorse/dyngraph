module
public import Relabel

@[expose] public section

/-! Shortest-path distances for the actual vertex labels of a complete
recorded replay, transported in both directions through the output order. -/
namespace DynamicLexBFS.Metric
open Completion Relabel
variable {α : Type} [DecidableEq α]

inductive Walk (E : α → α → Bool) (r : α) : α → Nat → Prop where
  | root : Walk E r r 0
  | step {u v k} : Walk E r u k → E u v = true → Walk E r v (k+1)

omit [DecidableEq α] in
theorem walk_reachable (E : α → α → Bool) (r : α) {v : α} {k : Nat}
    (hw : Walk E r v k) : Completion.Reachable E r v := by
  induction hw with
  | root => exact .root
  | step _ he ih => exact .step ih he

theorem root_position (E : α → α → Bool) (r : α) (V order : List α)
    (ho : RootedOrder E r V order) : position order r 0 = r := by
  simpa [position, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?] using
    congrArg (fun z => z.getD r) ho.1

theorem walk_lower (E : α → α → Bool) (r : α) (V order : List α)
    (ho : RootedOrder E r V order) {v k : Nat}
    (hw : Reachability.Walk (graph E r order) v k) : Walk E r (position order r v) k := by
  induction hw with
  | root => rw [root_position E r V order ho]; exact .root
  | @step u v k _ he ih =>
    have he' : E (position order r u) (position order r v) = true := by
      simp only [graph, Bool.and_eq_true] at he
      exact he.2
    exact .step ih he'

theorem walk_lift (E : α → α → Bool) (r : α) (V order : List α)
    (ho : RootedOrder E r V order) {v : α} {k : Nat} (hw : Walk E r v k) :
    ∃ i, i < order.length ∧ position order r i = v ∧ Reachability.Walk (graph E r order) i k := by
  induction hw with
  | root =>
    have hne : order ≠ [] := by intro he; have hh := ho.1; simp [he] at hh
    exact ⟨0, List.length_pos_iff.mpr hne, root_position E r V order ho, .root⟩
  | @step u v k hw he ih =>
    obtain ⟨i, hi, hip, hir⟩ := ih
    obtain ⟨j, hj, hjp⟩ := position_exists order r v ((ho.2.2.1 v).mp (walk_reachable E r (.step hw he)))
    refine ⟨j, hj, hjp, .step hir ?_⟩
    rw [graph_edge E r order i j hi hj, hip, hjp]
    exact he

def Distances (E : α → α → Bool) (r : α) (V : List α) (d : α → Nat) :=
  d r = 0 ∧ (∀ v ∈ V, Walk E r v (d v)) ∧
    ∀ u ∈ V, ∀ v ∈ V, E u v = true → d v ≤ d u + 1

omit [DecidableEq α] in
theorem distance_lower (E : α → α → Bool) (r : α) (V : List α) (d : α → Nat)
    (hc : Closed E V) (hr : r ∈ V) (hd : Distances E r V d) {v : α} {k : Nat}
    (hw : Walk E r v k) : d v ≤ k := by
  induction hw with
  | root => rw [hd.1]; exact Nat.le_refl 0
  | @step u v k hw he ih =>
    have hu := reachable_in E r V hc hr u (walk_reachable E r hw)
    have hv := hc u hu v he
    have hh := hd.2.2 u hu v hv he
    omega

/-- All complete valid replay orders are nondecreasing in actual graph
distance, not merely in a free level function supplied as a hypothesis. -/
theorem order_distance_monotone (E : α → α → Bool) (r : α) (V order : List α) (d : α → Nat)
    (hc : Closed E V) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V order) (hd : Distances E r V d) :
    ∀ i j, i ≤ j → j < order.length → d (position order r i) ≤ d (position order r j) := by
  obtain ⟨p, level, _, _, hmono, hshort⟩ := rooted_order_bfs E r V order hr hn ho
  have heq : ∀ i, i < order.length → level i = d (position order r i) := by
    intro i hi
    have hdi := distance_lower E r V d hc hr hd (walk_lower E r V order ho (hshort i hi).1)
    have hiv : position order r i ∈ V := reachable_in E r V hc hr _
      ((ho.2.2.1 _).mpr (position_mem order r i hi))
    obtain ⟨j, hj, hjp, hjw⟩ := walk_lift E r V order ho (hd.2.1 _ hiv)
    have hij : j = i := (List.Nodup.getD_inj hj hi ho.2.1).mp hjp
    subst j
    have hle := (hshort i hi).2 _ hjw
    omega
  intro i j hij hj
  have hh := hmono i j hij hj
  rw [heq i (by omega), heq j hj] at hh
  exact hh

end DynamicLexBFS.Metric
