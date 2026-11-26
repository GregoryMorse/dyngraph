module

public import SccReach.Complexity.InsertUpper

/-! Counting lemmas for the deletion cost bound (R36): disjoint components are scanned once overall, the number of distinct
external components is at most the number of scanned entries, and the cost of the oracle's closure is `O(n + n m)`. -/

namespace SccReach

public section

open Classical

namespace Complexity

variable {n : Nat}

theorem le_sum_of_mem {α : Type} (l : List α) (f : α → Nat) {a : α} (h : a ∈ l) : f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

theorem sum_map_mul {α : Type} (l : List α) (f : α → Nat) (B : Nat) :
    (l.map fun a => B * f a).sum = B * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_ite_mul' {α : Type} (l : List α) (c : α → Prop) (K : Nat) :
    (l.map fun u => if c u then K else 0).sum = K * (l.map fun u => if c u then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases h : c a
    · simp [h, Nat.mul_add]
    · simp [h]

theorem sumOver_le_card_mul (A : VSet n) (f : Fin n → Nat) (B : Nat) (h : ∀ v, f v ≤ B) :
    sumOver A f ≤ B * A.card := by
  unfold sumOver
  calc _ ≤ ((List.finRange n).map fun c => if c ∈ A then B else 0).sum := by
        apply Digraph.sum_le
        intro v _
        by_cases hv : v ∈ A
        · rw [if_pos hv, if_pos hv]; exact h v
        · rw [if_neg hv, if_neg hv]; exact Nat.le_refl _
    _ = B * A.card := by rw [sum_ite_mul', Digraph.card_eq_sum]

theorem sumOver_le_total (A : VSet n) (f : Fin n → Nat) : sumOver A f ≤ ((List.finRange n).map f).sum := by
  unfold sumOver
  apply Digraph.sum_le
  intro v _
  by_cases hv : v ∈ A
  · rw [if_pos hv]; exact Nat.le_refl _
  · rw [if_neg hv]; exact Nat.zero_le _

theorem sumOver_mono (A : VSet n) (f g : Fin n → Nat) (h : ∀ v, f v ≤ g v) : sumOver A f ≤ sumOver A g := by
  unfold sumOver
  apply Digraph.sum_le
  intro v _
  by_cases hv : v ∈ A
  · rw [if_pos hv, if_pos hv]; exact h v
  · rw [if_neg hv, if_neg hv]; exact Nat.le_refl _

/-- Components of distinct roots of `V` are disjoint: summing a weight over the members of those components counts every
vertex at most once. -/
theorem sumOver_disjoint (V : VSet n) (comp : Fin n → VSet n) (g : Fin n → Nat)
    (hd : ∀ v v' w, v ∈ V → v' ∈ V → w ∈ comp v → w ∈ comp v' → v = v') :
    sumOver V (fun v => sumOver (comp v) g) ≤ ((List.finRange n).map g).sum := by
  unfold sumOver
  let F : Fin n → Fin n → Nat := fun v w => if v ∈ V then (if w ∈ comp v then g w else 0) else 0
  have e1 : (List.finRange n).map (fun v => if v ∈ V then
        ((List.finRange n).map fun w => if w ∈ comp v then g w else 0).sum else 0) =
      (List.finRange n).map (fun v => ((List.finRange n).map fun w => F v w).sum) := by
    apply List.map_congr_left
    intro v _
    by_cases hv : v ∈ V
    · rw [if_pos hv]
      congr 1
      apply List.map_congr_left
      intro w _
      show _ = if v ∈ V then _ else _
      rw [if_pos hv]
    · rw [if_neg hv]
      have : ∀ w ∈ List.finRange n, F v w = 0 := fun w _ => by show (if v ∈ V then _ else _) = 0; rw [if_neg hv]
      rw [List.map_congr_left this, Digraph.sum_const, Nat.mul_zero]
  rw [e1, Digraph.sum_comm F]
  apply Digraph.sum_le
  intro w _
  by_cases hex : ∃ a, a ∈ V ∧ w ∈ comp a
  · obtain ⟨a, haV, haw⟩ := hex
    have : ∀ v ∈ List.finRange n, F v w = if v = a then g w else 0 := by
      intro v _
      by_cases hva : v = a
      · subst hva
        show (if v ∈ V then (if w ∈ comp v then g w else 0) else 0) = _
        rw [if_pos haV, if_pos haw, if_pos rfl]
      · rw [if_neg hva]
        show (if v ∈ V then (if w ∈ comp v then g w else 0) else 0) = 0
        by_cases hv : v ∈ V
        · rw [if_pos hv]
          by_cases hw : w ∈ comp v
          · exact absurd (hd v a w hv haV hw haw) hva
          · rw [if_neg hw]
        · rw [if_neg hv]
    rw [List.map_congr_left this, sum_single a (g w) _ (List.nodup_finRange n), if_pos (List.mem_finRange a)]
    exact Nat.le_refl _
  · have : ∀ v ∈ List.finRange n, F v w = 0 := by
      intro v _
      show (if v ∈ V then (if w ∈ comp v then g w else 0) else 0) = 0
      by_cases hv : v ∈ V
      · rw [if_pos hv]
        by_cases hw : w ∈ comp v
        · exact absurd ⟨v, hv, hw⟩ hex
        · rw [if_neg hw]
      · rw [if_neg hv]
    rw [List.map_congr_left this, Digraph.sum_const, Nat.mul_zero]
    exact Nat.zero_le _

/-- The number of distinct components entered from the members of `C` through their successors is at most the number of
successor entries scanned. -/
theorem card_extComps_le (G : Digraph n) (st : State n) (S : VSet n) (v : Fin n) :
    (extComps G st S v).card ≤ scanSucc G (st.scc v) := by
  let K : Fin n → Fin n → Fin n → Nat := fun c w z =>
    if w ∈ st.scc v then (if z ∈ G.succ w then (if c = st.find z then 1 else 0) else 0) else 0
  have step1 : ∀ c, (if c ∈ extComps G st S v then 1 else 0) ≤
      ((List.finRange n).map fun w => ((List.finRange n).map fun z => K c w z).sum).sum := by
    intro c
    by_cases hc : c ∈ extComps G st S v
    · rw [if_pos hc]
      obtain ⟨w, z, hw, he, hz, _⟩ := hc
      have h1 : 1 ≤ K c w z := by
        show 1 ≤ if w ∈ st.scc v then (if z ∈ G.succ w then (if c = st.find z then 1 else 0) else 0) else 0
        rw [if_pos hw, if_pos (show z ∈ G.succ w from he), if_pos hz.symm]
        exact Nat.le_refl _
      have h2 := le_sum_of_mem (List.finRange n) (fun z => K c w z) (List.mem_finRange z)
      have h3 := le_sum_of_mem (List.finRange n) (fun w => ((List.finRange n).map fun z => K c w z).sum)
        (List.mem_finRange w)
      omega
    · rw [if_neg hc]
      exact Nat.zero_le _
  rw [Digraph.card_eq_sum]
  calc _ ≤ ((List.finRange n).map fun c => ((List.finRange n).map fun w =>
          ((List.finRange n).map fun z => K c w z).sum).sum).sum := Digraph.sum_le _ _ _ (fun c _ => step1 c)
    _ = ((List.finRange n).map fun w => ((List.finRange n).map fun c =>
          ((List.finRange n).map fun z => K c w z).sum).sum).sum :=
        Digraph.sum_comm (fun c w => ((List.finRange n).map fun z => K c w z).sum) _ _
    _ = ((List.finRange n).map fun w => if w ∈ st.scc v then (G.succ w).card else 0).sum := by
        congr 1
        apply List.map_congr_left
        intro w _
        have inner : ∀ z : Fin n, ((List.finRange n).map fun c => K c w z).sum =
            if w ∈ st.scc v then (if z ∈ G.succ w then 1 else 0) else 0 := by
          intro z
          by_cases hw : w ∈ st.scc v
          · rw [if_pos hw]
            by_cases hz : z ∈ G.succ w
            · rw [if_pos hz]
              have : ∀ c ∈ List.finRange n, K c w z = if c = st.find z then 1 else 0 := by
                intro c _
                show (if w ∈ st.scc v then (if z ∈ G.succ w then (if c = st.find z then 1 else 0) else 0) else 0) = _
                rw [if_pos hw, if_pos hz]
              rw [List.map_congr_left this, sum_single (st.find z) 1 _ (List.nodup_finRange n),
                if_pos (List.mem_finRange _)]
            · rw [if_neg hz]
              have : ∀ c ∈ List.finRange n, K c w z = 0 := by
                intro c _
                show (if w ∈ st.scc v then (if z ∈ G.succ w then (if c = st.find z then 1 else 0) else 0) else 0) = 0
                rw [if_pos hw, if_neg hz]
              rw [List.map_congr_left this, Digraph.sum_const, Nat.mul_zero]
          · rw [if_neg hw]
            have : ∀ c ∈ List.finRange n, K c w z = 0 := by
              intro c _
              show (if w ∈ st.scc v then (if z ∈ G.succ w then (if c = st.find z then 1 else 0) else 0) else 0) = 0
              rw [if_neg hw]
            rw [List.map_congr_left this, Digraph.sum_const, Nat.mul_zero]
        have swap : ((List.finRange n).map fun c => ((List.finRange n).map fun z => K c w z).sum).sum =
            ((List.finRange n).map fun z => ((List.finRange n).map fun c => K c w z).sum).sum :=
          Digraph.sum_comm (fun c z => K c w z) _ _
        rw [swap, List.map_congr_left (fun z _ => inner z)]
        by_cases hw : w ∈ st.scc v
        · have : ∀ z ∈ List.finRange n, (if w ∈ st.scc v then (if z ∈ G.succ w then 1 else 0) else 0) =
              if z ∈ G.succ w then 1 else 0 := fun z _ => by rw [if_pos hw]
          rw [List.map_congr_left this, if_pos hw, ← Digraph.card_eq_sum]
        · have : ∀ z ∈ List.finRange n, (if w ∈ st.scc v then (if z ∈ G.succ w then 1 else 0) else 0) = 0 :=
            fun z _ => by rw [if_neg hw]
          rw [List.map_congr_left this, Digraph.sum_const, Nat.mul_zero, if_neg hw]

theorem closureCost_le (G : Digraph n) (S : VSet n) : closureCost (G.subGraph S) S ≤ n + (n + 1) * G.edgeCount := by
  unfold closureCost
  rw [sumOver_add]
  have p1 : sumOver S (fun _ => 1) ≤ n * 1 := sumOver_le_const S _ 1 (fun _ => Nat.le_refl _)
  have hsub : ∀ w, ((G.subGraph S).succ w).card ≤ (G.succ w).card := by
    intro w
    apply VSet.card_mono
    intro z hz
    have h1 : Digraph.Edge (G.subGraph S) w z := hz
    exact ((Digraph.edge_subGraph G S w z).1 h1).1
  have p2 : sumOver S (fun w => sumOver ((G.subGraph S).succ w) fun z =>
      if (G.subGraph S).SameSCC w z then 0 else (VSet.ofPred fun t => (G.subGraph S).Reaches z t).card + 1) ≤
      (n + 1) * G.edgeCount := by
    calc _ ≤ sumOver S (fun w => (n + 1) * (G.succ w).card) := by
          apply sumOver_mono
          intro w
          refine Nat.le_trans (sumOver_le_card_mul _ _ (n + 1) ?_) (Nat.mul_le_mul_left _ (hsub w))
          intro z
          by_cases h : (G.subGraph S).SameSCC w z
          · rw [if_pos h]; exact Nat.zero_le _
          · rw [if_neg h]; exact Nat.succ_le_succ (VSet.card_le _)
      _ ≤ ((List.finRange n).map fun w => (n + 1) * (G.succ w).card).sum := sumOver_le_total _ _
      _ = (n + 1) * G.edgeCount := by
          rw [sum_map_mul]
          rfl
  omega

end Complexity

end

end SccReach
