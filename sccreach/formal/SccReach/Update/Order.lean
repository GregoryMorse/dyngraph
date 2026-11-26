module

public import SccReach.Update.Delete

/-! Processing orders of the propagation loops (R18, ALG-14): the selection rule always has a candidate, and a run that
follows it processes every affected successor component before its predecessor. -/

namespace SccReach

public section

open Classical

/-- Ancestors of a seed: the reflexive-transitive closure of `Pred` towards `s0`. -/
inductive Anc {α : Type} (Pred : α → α → Prop) (s0 : α) : α → Prop
  | seed : Anc Pred s0 s0
  | pred {r s : α} : Pred r s → Anc Pred s0 s → Anc Pred s0 r

/-- Generic existence of a minimal element: a transitive irreflexive relation on a finite set has a maximal-depth-free
element, that is, `v ∈ P` with no `q ∈ P` such that `SR v q`. -/
theorem exists_minimal {n : Nat} (SR : Fin n → Fin n → Prop) (htrans : ∀ a b c, SR a b → SR b c → SR a c)
    (hirr : ∀ a, ¬ SR a a) (P : VSet n) (hne : ∃ v, v ∈ P) : ∃ v, v ∈ P ∧ ∀ q, q ∈ P → ¬ SR v q := by
  let μ : Fin n → Nat := fun a => (VSet.ofPred (SR a)).card
  have hμ : ∀ a b, SR a b → μ b < μ a := by
    intro a b h
    apply VSet.card_lt_of_ssubset (v := b)
    · intro c hc; exact htrans a b c h hc
    · exact h
    · exact hirr b
  refine Classical.byContradiction fun hall => ?_
  have step : ∀ v, v ∈ P → ∃ q, q ∈ P ∧ SR v q := by
    intro v hv
    refine Classical.byContradiction fun hq => ?_
    exact hall ⟨v, hv, fun q hqP hs => hq ⟨q, hqP, hs⟩⟩
  have key : ∀ k, ∀ v, v ∈ P → μ v = k → False := fun k =>
    Nat.strongRecOn (motive := fun k => ∀ v, v ∈ P → μ v = k → False) k fun k ih v hv hk => by
      obtain ⟨q, hq, hs⟩ := step v hv
      exact ih (μ q) (hk ▸ hμ v q hs) q hq rfl
  obtain ⟨v, hv⟩ := hne
  exact key _ v hv rfl

/-- Successors first: if the pending set `P` and the visited set `V` of a backward traversal satisfy
the closure invariant (every predecessor of a visited node is pending or visited, the seed is pending or visited),
then a node `v` selected by the selection rule has all its affected successors already visited. -/
theorem succ_first {n : Nat} (Pred SR : Fin n → Fin n → Prop) (s0 : Fin n) (P V : VSet n)
    (hPredSR : ∀ r s, Pred r s → SR r s) (htrans : ∀ a b c, SR a b → SR b c → SR a c)
    (hseed : s0 ∈ P ∪ V) (hclosed : ∀ v, v ∈ V → ∀ r, Pred r v → r ∈ P ∪ V)
    (v : Fin n) (hrule : ∀ q, q ∈ P → ¬ SR v q) :
    ∀ c, Anc Pred s0 c → SR v c → c ∈ V := by
  intro c hc
  induction hc with
  | seed =>
    intro hs
    rcases hseed with h | h
    · exact absurd hs (hrule _ h)
    · exact h
  | @pred c d hcd _ ih =>
    intro hs
    have hd : d ∈ V := ih (htrans _ _ _ hs (hPredSR _ _ hcd))
    rcases hclosed d hd c hcd with h | h
    · exact absurd hs (hrule _ h)
    · exact h

/-- Strict reachability between roots in the maintained state: `s` is in `reach[r]` and different from `r`. -/
@[expose] def State.Sr {n : Nat} (st : State n) (r s : Fin n) : Prop := s ∈ st.reach r ∧ s ≠ r

namespace Inv

variable {n : Nat} {G : Digraph n} {st : State n}

theorem mem_reach_root (h : Inv G st) {a : Fin n} (ha : a ∈ st.dom) (b : Fin n) :
    b ∈ st.reach a ↔ G.Reaches a b := by
  have := h.reach_correct a b
  rwa [(h.dom_iff a).1 ha] at this

theorem root_eq_of_sameSCC (h : Inv G st) {a b : Fin n} (ha : a ∈ st.dom) (hb : b ∈ st.dom)
    (hs : G.SameSCC a b) : a = b := by
  have e := (h.find_same a b).2 hs
  rwa [(h.dom_iff a).1 ha, (h.dom_iff b).1 hb] at e

theorem Sr_reaches (h : Inv G st) {a b : Fin n} (ha : a ∈ st.dom) (hs : st.Sr a b) : G.Reaches a b :=
  (h.mem_reach_root ha b).1 hs.1

theorem Sr_trans (h : Inv G st) {a b c : Fin n} (ha : a ∈ st.dom) (hb : b ∈ st.dom)
    (h1 : st.Sr a b) (h2 : st.Sr b c) : st.Sr a c := by
  have p1 := h.Sr_reaches ha h1
  have p2 := h.Sr_reaches hb h2
  refine ⟨(h.mem_reach_root ha c).2 (p1.trans p2), fun hca => ?_⟩
  subst hca
  exact h1.2 (h.root_eq_of_sameSCC hb ha (Or.inr ⟨p2, p1⟩))

theorem Sr_asymm (h : Inv G st) {a b : Fin n} (ha : a ∈ st.dom) (hb : b ∈ st.dom)
    (h1 : st.Sr a b) (h2 : st.Sr b a) : False :=
  h1.2 (h.root_eq_of_sameSCC hb ha (Or.inr ⟨h.Sr_reaches hb h2, h.Sr_reaches ha h1⟩))

/-- The selection rule always has a candidate on a nonempty set of roots (acyclicity, ALG-14). -/
theorem candidate_exists (h : Inv G st) (P : VSet n) (hP : ∀ v, v ∈ P → v ∈ st.dom)
    (hne : ∃ v, v ∈ P) : ∃ v, v ∈ P ∧ ∀ q, q ∈ P → ¬ st.Sr v q := by
  obtain ⟨v, hv, hmin⟩ := exists_minimal (fun a b => st.Sr a b ∧ a ∈ st.dom ∧ b ∈ st.dom)
    (fun a b c h1 h2 => ⟨h.Sr_trans h1.2.1 h1.2.2 h1.1 h2.1, h1.2.1, h2.2.2⟩)
    (fun a h1 => h1.1.2 rfl) P hne
  exact ⟨v, hv, fun q hq hs => hmin q hq ⟨hs, hP v hv, hP q hq⟩⟩

end Inv

end

end SccReach
