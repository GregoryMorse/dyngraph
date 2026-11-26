module

public import LNF.Irreducible.ForwardEdge
import LNF.Irreducible.NJungle

public section

/-! SCCs from the core (`irred:thm:scc`): every nontrivial top-level SCC `S` of the graph equals
`{m} ∪ TB(m)` for its minimum-preorder vertex `m`, which is an outermost header; `m` is the only
outermost header with this transitive body. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- Walks between members of a maxi mutually reachable set stay inside the set. -/
theorem scc_walks_inside {E : Nat → Nat → Prop} {S : Nat → Prop}
    (mutu : ∀ a b, S a → S b → Reach E a b)
    (maxi : ∀ a v, S a → Reach E a v → Reach E v a → S v) :
    StronglyConnectedSet' E S := by
  intro a b sa sb
  have claim : ∀ z, Reach E a z → Reach E z b → Reach (inside E S) a z := by
    intro z r
    induction r with
    | refl => intro _; exact Reach.refl
    | @tail z' z r e ih =>
      intro zb
      have z'b : Reach E z' b := Reach.tail (Reach.refl) e |> fun ez => reach_trans ez zb
      have ih' := ih z'b
      have sz' : S z' := maxi a z' sa r (reach_trans z'b (mutu b a sb sa))
      have sz : S z := maxi a z sa (Reach.tail r e) (reach_trans zb (mutu b a sb sa))
      exact Reach.tail ih' ⟨sz', sz, e⟩
  exact claim b (mutu a b sa sb) Reach.refl

theorem reach_target_mem {E : Nat → Nat → Prop} {verts : List Nat}
    (edgeIn : ∀ a b, E a b → a ∈ verts ∧ b ∈ verts) {a b : Nat} (r : Reach E a b) (ne : b ≠ a) :
    b ∈ verts := by
  cases r with
  | refl => exact absurd rfl ne
  | tail _ e => exact (edgeIn _ _ e).2

theorem anc_pre_le (J : NJungle Nat) {a b : Nat} (h : J.Anc a b) : J.pre (some a) ≤ J.pre (some b) :=
  ((J.ancestry_real _ _).mp (real_tree_lift' h)).1

theorem scc_charS (C : NConf Nat) (S : Nat → Prop) {m : Nat} (hm : S m)
    (minimal : ∀ s, S s → C.jungle.pre (some m) ≤ C.jungle.pre (some s))
    (mutu : ∀ a b, S a → S b → Reach C.edge a b)
    (maxi : ∀ a v, S a → Reach C.edge a v → Reach C.edge v a → S v) (v : Nat) :
    S v ↔ v = m ∨ LNF.LocalBody C.edge (C.jungle.Anc m) m v := by
  have inSub : ∀ s, S s → C.jungle.Anc m s :=
    scc_in_min_subtree' C (scc_walks_inside mutu maxi) hm minimal
  constructor
  · intro sv
    right
    refine ⟨inSub v sv, ?_⟩
    exact reach_mono (fun a b ⟨sa, sb, e⟩ => ⟨inSub a sa, inSub b sb, e⟩)
      (scc_walks_inside mutu maxi v m sv hm)
  · rintro (rfl | ⟨anc, back⟩)
    · exact hm
    · have fwd : Reach C.edge m v := reach_mono (fun a b ⟨_, _, e⟩ => e)
        (tree_walk_inside C (ancestor_refl' C.jungle m) anc)
      exact maxi m v hm fwd (reach_mono (fun a b ⟨_, _, e⟩ => e) back)

theorem outermost_scc_identity (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (S : Nat → Prop) {m : Nat} (hm : S m) (mO : m ∈ O)
    (minimal : ∀ s, S s → C.jungle.pre (some m) ≤ C.jungle.pre (some s))
    (mutu : ∀ a b, S a → S b → Reach C.edge a b)
    (maxi : ∀ a v, S a → Reach C.edge a v → Reach C.edge v a → S v)
    (nontrivial : ∃ s, S s ∧ s ≠ m) :
    let K := collapse (Flow.ofConfiguration C verts) O
    (∃ u, u ≠ m ∧ LNF.LocalBody C.edge (C.jungle.Anc m) m u) ∧
    K.hdr m = none ∧
    (∀ v, v ∈ O → (S v ↔ v = m ∨ Chain K v m)) ∧
    (∀ v, S v → v ∈ O) ∧
    (∀ m', m' ∈ O → K.hdr m' = none → (∀ v, v ∈ O → (S v ↔ v = m' ∨ Chain K v m')) → m' = m) := by
  intro K
  have inSub : ∀ s, S s → C.jungle.Anc m s :=
    scc_in_min_subtree' C (scc_walks_inside mutu maxi) hm minimal
  have sO : ∀ s, S s → s ∈ O := fun s ss => by
    by_cases e : s = m
    · rw [e]; exact mO
    · exact (memO s).mpr (reach_target_mem edgeIn (mutu m s hm ss) e)
  have charS := scc_charS C S hm minimal mutu maxi
  have chainS : ∀ v, v ∈ O → (S v ↔ v = m ∨ Chain K v m) := by
    intro v vO
    rw [charS v, transitive_body_configuration C verts edgeIn parentIn memO sort mO vO]
  have hnone : K.hdr m = none := by
    apply (hdr_innermost C verts edgeIn parentIn memO sort mO).1.mpr
    rintro h hO ⟨hne, anc, back⟩
    have mh : Reach C.edge m h := reach_mono (fun a b ⟨_, _, e⟩ => e) back
    have hm' : Reach C.edge h m := reach_mono (fun a b ⟨_, _, e⟩ => e)
      (tree_walk_inside C (ancestor_refl' C.jungle h) anc)
    have sh : S h := maxi m h hm mh hm'
    have le1 := minimal h sh
    have le2 := anc_pre_le C.jungle anc
    have eq : C.jungle.pre (some h) = C.jungle.pre (some m) := by omega
    exact hne (Option.some.inj (C.jungle.pre_injective _ _ eq)).symm
  refine ⟨?_, hnone, chainS, sO, ?_⟩
  · obtain ⟨s, ss, ne⟩ := nontrivial
    rcases (charS s).mp ss with e | lb
    · exact absurd e ne
    · exact ⟨s, ne, lb⟩
  · intro m' m'O hn' ch'
    refine Classical.byContradiction fun ne => ?_
    rcases (ch' m mO).mp hm with e | c
    · exact ne e.symm
    · cases c with
      | refl _ => exact ne rfl
      | step e _ => rw [hnone] at e; cases e

end LNF.Irreducible
