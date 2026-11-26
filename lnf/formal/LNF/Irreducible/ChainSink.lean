module

public import LNF.Irreducible.SccCore

public section

/-! Chain-sink forcedness (`irred:thm:sink`, formerly Conjecture R1).

If an update (insertion with `y ∉ T'(h)`, or deletion) makes some stage `h` gain a body member,
then an element of `h`'s pre-state committed chain becomes a member.  The proof takes the cycle
through `h` and a new member inside `T'(h)`; it avoids the updated edge, so it is a strongly
connected set of the pre-state graph, and its minimum-discovery vertex in the pre-state jungle
(white-path lemma) is a stage properly containing `h`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

theorem chain_sink_forced (C C' : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (x y h : Nat) (hO : h ∈ O)
    (upd : ((∀ a b, C'.edge a b ↔ insertEdge C.edge x y a b) ∧ ¬ C'.jungle.Anc h y) ∨
      (∀ a b, C'.edge a b ↔ removeEdge C.edge x y a b))
    {w : Nat} (hw : LNF.LocalBody C'.edge (C'.jungle.Anc h) h w)
    (hnew : ¬ LNF.LocalBody C.edge (C.jungle.Anc h) h w) :
    ∃ c, c ≠ h ∧ Chain (collapse (Flow.ofConfiguration C verts) O) h c ∧
      LNF.LocalBody C'.edge (C'.jungle.Anc h) h c ∧ ¬ LNF.LocalBody C.edge (C.jungle.Anc h) h c := by
  let P' := C'.jungle.Anc h
  -- every edge of the subtree `T'(h)` is an old edge
  have oldEdge : ∀ a b, inside C'.edge P' a b → C.edge a b := by
    intro a b ⟨pa, pb, e⟩
    rcases upd with ⟨ins, ny⟩ | del
    · rcases (ins a b).mp e with e | ⟨_, rfl⟩
      · exact e
      · exact absurd pb ny
    · exact ((del a b).mp e).1
  -- the strongly connected set through `h`
  let S : Nat → Prop := fun s => Reach (inside C'.edge P') h s ∧ Reach (inside C'.edge P') s h
  have hS : S h := ⟨Reach.refl, Reach.refl⟩
  have wS : S w := ⟨tree_walk_inside C' (ancestor_refl' C'.jungle h) hw.1, hw.2⟩
  have SP : ∀ s, S s → P' s := by
    intro s ⟨r1, _⟩
    cases r1 with
    | refl => exact ancestor_refl' C'.jungle h
    | tail _ e => exact e.2.1
  have inS : ∀ a b, S a → S b → Reach (inside C'.edge P') a b → Reach (inside C.edge S) a b := by
    intro a b sa sb r
    have claim : ∀ z, Reach (inside C'.edge P') a z → Reach (inside C'.edge P') z b →
        Reach (inside C.edge S) a z := by
      intro z rz
      induction rz with
      | refl => intro _; exact Reach.refl
      | @tail z' z rz' e ih =>
        intro zb
        have z'b : Reach (inside C'.edge P') z' b :=
          reach_trans (Reach.tail Reach.refl e) zb
        have sz' : S z' := ⟨reach_trans sa.1 rz', reach_trans z'b sb.2⟩
        have sz : S z := ⟨reach_trans sa.1 (Reach.tail rz' e), reach_trans zb sb.2⟩
        exact Reach.tail (ih z'b) ⟨sz', sz, oldEdge z z' |> fun _ => oldEdge z' z e⟩
    exact claim b r Reach.refl
  have scc : StronglyConnectedSet' C.edge S := fun a b sa sb =>
    inS a b sa sb (reach_trans sa.2 sb.1)
  -- minimum-discovery vertex of `S` in the pre-state jungle
  have exMin : ∀ b s, S s → C.jungle.pre (some s) < b →
      ∃ m, S m ∧ ∀ t, S t → C.jungle.pre (some m) ≤ C.jungle.pre (some t) := by
    intro b
    induction b with
    | zero => intro s _ lt; omega
    | succ b ih =>
      intro s ss lt
      by_cases ex : ∃ t, S t ∧ C.jungle.pre (some t) < C.jungle.pre (some s)
      · obtain ⟨t, st, ltt⟩ := ex
        exact ih t st (by omega)
      · refine ⟨s, ss, fun t st => ?_⟩
        exact Nat.le_of_not_lt (fun q => ex ⟨t, st, q⟩)
  obtain ⟨m, hm, minimal⟩ := exMin _ w wS (Nat.lt_succ_self _)
  have sub : ∀ s, S s → C.jungle.Anc m s := scc_in_min_subtree' C scc hm minimal
  have toR : ∀ a b, S a → S b → Reach (inside C'.edge P') a b →
      Reach (inside C.edge (C.jungle.Anc m)) a b := fun a b sa sb r =>
    reach_mono (fun p q ⟨sp, sq, e⟩ => ⟨sub p sp, sub q sq, e⟩) (inS a b sa sb r)
  -- `m ≠ h`: otherwise `w ∈ R_h(G)`
  have mh : m ≠ h := by
    intro e
    apply hnew
    rw [e] at sub toR
    exact ⟨sub w wS, toR w h wS hS wS.2⟩
  -- `h ∈ R_m(G)`: so `m` lies on `h`'s pre-state chain
  have hm' : LNF.LocalBody C.edge (C.jungle.Anc m) m h := ⟨sub h hS, toR h m hS hm hm.1⟩
  have mO : m ∈ O := (memO m).mpr (reach_target_mem edgeIn
    (reach_mono (fun p q ⟨_, _, e⟩ => e) (toR h m hS hm hm.1)) mh)
  refine ⟨m, mh,
    (transitive_body_configuration C verts edgeIn parentIn memO sort mO hO).mpr hm',
    ⟨SP m hm, hm.2⟩, fun lb => mh ?_⟩
  exact ancestor_antisymm' (sub h hS) lb.1

end LNF.Irreducible
