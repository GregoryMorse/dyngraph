module

public import LNF.JungleFacts

public section

/-! Jungle white-path lemma (`irred:lem:whitepath`, `irred:inline:whitepath_scc`).

A path of the graph whose vertices are all discovered no earlier than `u` stays inside `T(u)`;
hence every strongly connected set lies inside the subtree of its minimum-discovery vertex.
Only interval validity of the configuration is used: no reachability from an entry and no
reference to how the jungle was produced. -/

set_option autoImplicit false

namespace LNF

open ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- One step of the white-path induction: an edge from `T(u)` to a vertex discovered no
earlier than `u` ends in `T(u)`. -/
theorem white_step (C : Configuration V) {u w w' : V}
    (inw : C.jungle.Anc u w) (edge : C.edge w w')
    (white : C.jungle.pre (some u) ≤ C.jungle.pre (some w')) : C.jungle.Anc u w' := by
  have valid := C.dfs_valid (some w) (some w') (Or.inl ⟨w, w', rfl, rfl, edge⟩)
  rw [ancestor_iff_interval] at inw ⊢
  have vw := C.jungle.interval_valid (some w)
  have vw' := C.jungle.interval_valid (some w')
  have vu := C.jungle.interval_valid (some u)
  rcases valid with down | up | cross
  · have := (C.jungle.ancestry_intervals _ _).mp down
    omega
  · have := (C.jungle.ancestry_intervals _ _).mp up
    rcases C.jungle.interval_laminar (some u) (some w') with a | a | a | a
    · exact a
    · have : C.jungle.pre (some w') = C.jungle.pre (some u) := by omega
      have same := C.jungle.pre_injective _ _ this
      have : w' = u := Option.some.inj same
      subst this
      omega
    · omega
    · omega
  · omega

/-- Jungle white-path lemma: a walk from `u` whose vertices are all discovered no earlier than
`u` lies entirely in `T(u)`. -/
theorem jungle_white_path_reach (C : Configuration V) {u w : V}
    (path : Reach (inside C.edge (fun x => C.jungle.pre (some u) ≤ C.jungle.pre (some x))) u w) :
    C.jungle.Anc u w := by
  induction path with
  | refl => exact ancestor_refl C.jungle u
  | @tail b c _ e ih => exact white_step C ih e.2.2 e.2.1

/-- A set `S` is strongly connected in `E` when any two members reach each other by walks
inside `S`. -/
def StronglyConnectedSet (E : V → V → Prop) (S : V → Prop) : Prop :=
  ∀ a b, S a → S b → Reach (inside E S) a b

/-- Consequence of the white-path lemma: every strongly connected set lies in the subtree of
its minimum-discovery vertex, on every component of the jungle. -/
theorem scc_in_min_subtree (C : Configuration V) {S : V → Prop}
    (scc : StronglyConnectedSet C.edge S) {m : V} (hm : S m)
    (minimal : ∀ s, S s → C.jungle.pre (some m) ≤ C.jungle.pre (some s)) :
    ∀ s, S s → C.jungle.Anc m s := by
  intro s hs
  apply jungle_white_path_reach
  exact reach_mono (fun a b e => ⟨minimal a e.1, minimal b e.2.1, e.2.2⟩) (scc m s hm hs)

end LNF
