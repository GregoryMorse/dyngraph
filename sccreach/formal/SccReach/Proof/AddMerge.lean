module

public import SccReach.Defs
public import SccReach.Update.Insert

/-! Algorithm 1, lines 1-12 (R20): the self-loop and same-SCC branches, and the merge phase.
The merge phase is first analysed as a fold (closed form), then its meaning is derived from the invariant. -/

namespace SccReach

public section

open Classical

theorem list_snoc_induction {α : Type} {motive : List α → Prop} (nil : motive [])
    (snoc : ∀ l a, motive l → motive (l ++ [a])) (l : List α) : motive l := by
  have : ∀ m : List α, motive m.reverse := by
    intro m
    induction m with
    | nil => exact nil
    | cons a m ih => rw [List.reverse_cons]; exact snoc _ _ ih
  simpa using this l.reverse

namespace State

variable {n : Nat}

/-- The candidates of the list `L` that the merge loop actually merges into `xc`. -/
@[expose] def MS (st : State n) (xc : Fin n) (L : List (Fin n)) (v : Fin n) : Prop :=
  v ∈ L ∧ v ≠ xc ∧ xc ∈ st.reach v

theorem MS_snoc (st : State n) (xc : Fin n) (L : List (Fin n)) (v u : Fin n) :
    st.MS xc (L ++ [v]) u ↔ st.MS xc L u ∨ (u = v ∧ v ≠ xc ∧ xc ∈ st.reach v) := by
  unfold MS
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨h | rfl, h2, h3⟩
    · exact Or.inl ⟨h, h2, h3⟩
    · exact Or.inr ⟨rfl, h2, h3⟩
  · rintro (⟨h, h2, h3⟩ | ⟨rfl, h2, h3⟩)
    · exact ⟨Or.inl h, h2, h3⟩
    · exact ⟨Or.inr rfl, h2, h3⟩

end State

theorem mergeStep_reach {n : Nat} (xc v : Fin n) (a : MergeAcc n) :
    (mergeStep xc v a).st.reach = a.st.reach := by
  unfold mergeStep
  by_cases h : v ≠ xc ∧ xc ∈ a.st.reach v
  · rw [if_pos h]; rfl
  · rw [if_neg h]

theorem mergeStep_scc {n : Nat} (xc v : Fin n) (a : MergeAcc n) :
    (mergeStep xc v a).st.scc = a.st.scc := by
  unfold mergeStep
  by_cases h : v ≠ xc ∧ xc ∈ a.st.reach v
  · rw [if_pos h]; rfl
  · rw [if_neg h]

/-- Closed form of the merge loop over a duplicate-free list of roots. -/
theorem fold_spec {n : Nat} (st : State n) (xc : Fin n) (hxc : st.find xc = xc) (C0 R0 : VSet n)
    (L : List (Fin n)) (hnd : L.Nodup) (hr : ∀ v, v ∈ L → st.find v = v) :
    (L.foldl (fun a v => mergeStep xc v a) ⟨st, C0, R0⟩).st.reach = st.reach ∧
    (L.foldl (fun a v => mergeStep xc v a) ⟨st, C0, R0⟩).st.scc = st.scc ∧
    (∀ w, (L.foldl (fun a v => mergeStep xc v a) ⟨st, C0, R0⟩).st.find w =
      if (∃ v, st.MS xc L v ∧ st.find w = v) then xc else st.find w) ∧
    (∀ u, u ∈ (L.foldl (fun a v => mergeStep xc v a) ⟨st, C0, R0⟩).st.dom ↔ u ∈ st.dom ∧ ¬ st.MS xc L u) ∧
    (∀ w, w ∈ (L.foldl (fun a v => mergeStep xc v a) ⟨st, C0, R0⟩).C ↔
      w ∈ C0 ∨ ∃ v, st.MS xc L v ∧ w ∈ st.scc v) ∧
    (∀ w, w ∈ (L.foldl (fun a v => mergeStep xc v a) ⟨st, C0, R0⟩).R ↔
      w ∈ R0 ∨ ∃ v, st.MS xc L v ∧ (w ∈ st.reach v ∨ w = v)) := by
  induction L using list_snoc_induction with
  | nil =>
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro w
      simp [State.MS]
    · intro u
      simp [State.MS]
    · intro w; simp [State.MS]
    · intro w; simp [State.MS]
  | snoc L v ih =>
    have hnd' : L.Nodup ∧ v ∉ L := by
      have := List.nodup_append.1 hnd
      exact ⟨this.1, fun h => this.2.2 v h v (by simp) rfl⟩
    have hrL : ∀ u, u ∈ L → st.find u = u := fun u hu => hr u (List.mem_append_left _ hu)
    have hrv : st.find v = v := hr v (by simp)
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := ih hnd'.1 hrL
    have hfold : (L ++ [v]).foldl (fun a v => mergeStep xc v a) ⟨st, C0, R0⟩ =
        mergeStep xc v (L.foldl (fun a v => mergeStep xc v a) ⟨st, C0, R0⟩) := by
      rw [List.foldl_append]; rfl
    rw [hfold]
    generalize L.foldl (fun a v => mergeStep xc v a) ⟨st, C0, R0⟩ = a at i1 i2 i3 i4 i5 i6 ⊢
    by_cases hc : v ≠ xc ∧ xc ∈ a.st.reach v
    · have hc' : v ≠ xc ∧ xc ∈ st.reach v := by rw [i1] at hc; exact hc
      have hstep : mergeStep xc v a = MergeAcc.mk ((a.st.union xc v).deleteRoot v) (a.C ∪ a.st.scc v)
          (a.R ∪ a.st.reach v ∪ {v}) := by
        unfold mergeStep; rw [if_pos hc]
      rw [hstep]
      have hMS : ∀ u, st.MS xc (L ++ [v]) u ↔ st.MS xc L u ∨ u = v := fun u => by
        rw [st.MS_snoc]
        exact or_congr_right ⟨fun h => h.1, fun h => ⟨h, hc'.1, hc'.2⟩⟩
      have av : a.st.find v = v := by
        rw [i3 v, if_neg]
        · exact hrv
        · rintro ⟨u, hu, e⟩
          rw [hrv] at e
          exact hnd'.2 (e ▸ hu.1)
      have axc : a.st.find xc = xc := by
        rw [i3 xc, if_neg]
        · exact hxc
        · rintro ⟨u, hu, e⟩
          rw [hxc] at e
          exact hu.2.1 e.symm
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact i1
      · exact i2
      · intro w
        show (if a.st.find w = a.st.find v then a.st.find xc else a.st.find w) = _
        rw [av, axc, i3 w]
        by_cases hA : ∃ u, st.MS xc L u ∧ st.find w = u
        · rw [if_pos hA]
          have : xc ≠ v := fun e => hc'.1 e.symm
          rw [if_neg this, if_pos]
          obtain ⟨u, hu, e⟩ := hA
          exact ⟨u, (hMS u).2 (Or.inl hu), e⟩
        · rw [if_neg hA]
          by_cases hw : st.find w = v
          · rw [if_pos hw, if_pos]
            exact ⟨v, (hMS v).2 (Or.inr rfl), hw⟩
          · rw [if_neg hw, if_neg]
            rintro ⟨u, hu, e⟩
            rcases (hMS u).1 hu with hu | rfl
            · exact hA ⟨u, hu, e⟩
            · exact hw e
      · intro u
        show u ∈ (a.st.dom \ {v}) ↔ _
        rw [VSet.mem_sdiff, VSet.mem_singleton, i4 u]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, fun h => ((hMS u).1 h).elim h2 h3⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨h1, fun h => h2 ((hMS u).2 (Or.inl h))⟩, fun h => h2 ((hMS u).2 (Or.inr h))⟩
      · intro w
        show w ∈ (a.C ∪ a.st.scc v) ↔ _
        rw [VSet.mem_union, i5 w, i2]
        constructor
        · rintro ((h | ⟨u, hu, h⟩) | h)
          · exact Or.inl h
          · exact Or.inr ⟨u, (hMS u).2 (Or.inl hu), h⟩
          · exact Or.inr ⟨v, (hMS v).2 (Or.inr rfl), h⟩
        · rintro (h | ⟨u, hu, h⟩)
          · exact Or.inl (Or.inl h)
          · rcases (hMS u).1 hu with hu | rfl
            · exact Or.inl (Or.inr ⟨u, hu, h⟩)
            · exact Or.inr h
      · intro w
        show w ∈ (a.R ∪ a.st.reach v ∪ {v}) ↔ _
        rw [VSet.mem_union, VSet.mem_union, VSet.mem_singleton, i6 w, i1]
        constructor
        · rintro (((h | ⟨u, hu, h⟩) | h) | h)
          · exact Or.inl h
          · exact Or.inr ⟨u, (hMS u).2 (Or.inl hu), h⟩
          · exact Or.inr ⟨v, (hMS v).2 (Or.inr rfl), Or.inl h⟩
          · exact Or.inr ⟨v, (hMS v).2 (Or.inr rfl), Or.inr h⟩
        · rintro (h | ⟨u, hu, h⟩)
          · exact Or.inl (Or.inl (Or.inl h))
          · rcases (hMS u).1 hu with hu | rfl
            · exact Or.inl (Or.inl (Or.inr ⟨u, hu, h⟩))
            · rcases h with h | h
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
    · have hstep : mergeStep xc v a = a := by
        unfold mergeStep; rw [if_neg hc]
      rw [hstep]
      have hMS : ∀ u, st.MS xc (L ++ [v]) u ↔ st.MS xc L u := fun u => by
        rw [st.MS_snoc]
        constructor
        · rintro (h | ⟨_, h1, h2⟩)
          · exact h
          · exact absurd ⟨h1, by rw [i1]; exact h2⟩ hc
        · exact Or.inl
      simp only [hMS]
      exact ⟨i1, i2, i3, i4, i5, i6⟩

namespace Digraph

variable {n : Nat} {G : Digraph n}

theorem SameSCC.refl_l {a b : Fin n} (h : G.SameSCC a b) : G.ReachesRefl a b :=
  ((sameSCC_iff_mutualRefl G a b).1 h).1

theorem SameSCC.refl_r {a b : Fin n} (h : G.SameSCC a b) : G.ReachesRefl b a :=
  ((sameSCC_iff_mutualRefl G a b).1 h).2

/-- The merged component is closed under strong connectivity of the old graph. -/
theorem mergeSet_closed {a b w u : Fin n} (hw : w ∈ G.mergeSet a b) (h : G.SameSCC w u) : u ∈ G.mergeSet a b :=
  ⟨hw.1.trans h.refl_l, h.refl_r.trans hw.2⟩

/-- A path from `y` lifts to a path from `x` once the edge `(x, y)` is added. -/
theorem reaches_of_insert_edge (G : Digraph n) (x y t : Fin n) (h : G.ReachesRefl y t) :
    (G.insertEdge x y).Reaches x t :=
  (Digraph.reaches_insertEdge_iff G x y x t).2 (Or.inr ⟨.refl G _, h⟩)

end Digraph

/-- The intermediate invariant at the entry of the propagation loop (after line 12, or at line 13 when no merge):
the structure is that of `G0 + (x, y)`, the roots other than `find x` still carry their old reach sets, `reach[find x]`
is sandwiched between the old reach set and the new one, and the seed `R` contains the reach of `y` and lies inside
the new reach of `x`. -/
structure Mid {n : Nat} (G0 : Digraph n) (x y : Fin n) (R : VSet n) (st : State n) : Prop where
  root_idem : ∀ v, st.find (st.find v) = st.find v
  dom_iff : ∀ r, r ∈ st.dom ↔ st.find r = r
  find_same : ∀ v w, st.find v = st.find w ↔ (G0.insertEdge x y).SameSCC v w
  scc_eq : ∀ r, r ∈ st.dom → ∀ w, w ∈ st.scc r ↔ st.find w = r
  reach_old : ∀ r, r ∈ st.dom → r ≠ st.find x → ∀ w, w ∈ st.reach r ↔ ∃ v, st.find v = r ∧ G0.Reaches v w
  reach_hi : ∀ w, w ∈ st.reach (st.find x) → (G0.insertEdge x y).Reaches x w
  reach_lo : ∀ v w, st.find v = st.find x → G0.Reaches v w → w ∈ st.reach (st.find x)
  seed_lo : ∀ t, G0.ReachesRefl y t → t ∈ R
  seed_hi : ∀ t, t ∈ R → (G0.insertEdge x y).Reaches x t

namespace State

variable {n : Nat}

@[expose] noncomputable def mergeList (st : State n) (yc : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (v ∈ mergeCands st yc)

@[expose] noncomputable def mergeAcc (st : State n) (xc yc : Fin n) : MergeAcc n :=
  (st.mergeList yc).foldl (fun a v => mergeStep xc v a) ⟨st, st.scc xc, st.reach xc ∪ {xc}⟩

theorem mem_mergeList (st : State n) (yc v : Fin n) :
    v ∈ st.mergeList yc ↔ ∃ z, (z ∈ st.reach yc ∨ z = yc) ∧ st.find z = v := by
  unfold mergeList
  simp [List.mem_filter, mergeCands]

theorem mergeList_nodup (st : State n) (yc : Fin n) : (st.mergeList yc).Nodup :=
  (List.nodup_finRange n).filter _

end State

namespace Inv

variable {n : Nat} {G : Digraph n} {st : State n}

theorem find_rl (h : Inv G st) (v : Fin n) : G.ReachesRefl v (st.find v) := (h.find_sameSCC v).refl_l

theorem find_rr (h : Inv G st) (v : Fin n) : G.ReachesRefl (st.find v) v := (h.find_sameSCC v).refl_r

theorem mergeList_root (h : Inv G st) (yc v : Fin n) (hv : v ∈ st.mergeList yc) : st.find v = v := by
  obtain ⟨z, _, rfl⟩ := (st.mem_mergeList yc v).1 hv
  exact h.root_idem z

/-- Which vertices the merge loop sends to `find x`: exactly the vertices on a path from `y` to `x`. -/
theorem merge_mem_iff (h : Inv G st) (x y : Fin n) (hm : st.find x ∈ st.reach (st.find y)) (w : Fin n) :
    ((∃ v, st.MS (st.find x) (st.mergeList (st.find y)) v ∧ st.find w = v) ∨ st.find w = st.find x) ↔
      w ∈ G.mergeSet x y := by
  have hyxc : G.Reaches y (st.find x) := (h.reach_correct y _).1 hm
  have hyx : G.ReachesRefl y x := (Digraph.ReachesRefl.of_reaches hyxc).trans (h.find_rr x)
  constructor
  · rintro (⟨v, ⟨hvL, _, hxv⟩, hwv⟩ | hwx)
    · obtain ⟨z, hz, hzv⟩ := (st.mem_mergeList _ v).1 hvL
      have hyz : G.ReachesRefl y z := by
        rcases hz with hz | rfl
        · exact Digraph.ReachesRefl.of_reaches ((h.reach_correct y z).1 hz)
        · exact h.find_rl y
      have hzv' : G.ReachesRefl z v := hzv ▸ h.find_rl z
      have hvr : st.find v = v := h.mergeList_root _ v hvL
      have hvx : G.Reaches v (st.find x) := by
        have := (h.reach_correct v (st.find x)).1 (by rw [hvr]; exact hxv)
        exact this
      refine ⟨hyz.trans (hzv'.trans (hwv ▸ h.find_rr w)), ?_⟩
      exact (hwv ▸ h.find_rl w : G.ReachesRefl w v).trans
        ((Digraph.ReachesRefl.of_reaches hvx).trans (h.find_rr x))
    · have hs : G.SameSCC w x := (h.find_same w x).1 hwx
      exact ⟨hyx.trans hs.refl_r, hs.refl_l⟩
  · rintro ⟨hyw, hwx⟩
    by_cases hv : st.find w = st.find x
    · exact Or.inr hv
    · refine Or.inl ⟨st.find w, ⟨?_, hv, ?_⟩, rfl⟩
      · rw [State.mem_mergeList]
        rcases hyw with hyw | hyw
        · exact ⟨st.find y, Or.inr rfl, by rw [h.root_idem y, ← hyw]⟩
        · exact ⟨w, Or.inl ((h.reach_correct y w).2 hyw), rfl⟩
      · rcases hwx with rfl | hwx
        · exact absurd rfl hv
        · exact (h.reach_correct w (st.find x)).2 (hwx.trans_refl (h.find_rl x))

end Inv

namespace State

variable {n : Nat}

/-- The state after lines 7-12, given the loop accumulator. -/
@[expose] def afterMerge (acc : MergeAcc n) (xc : Fin n) : State n :=
  (acc.st.setScc xc acc.C).setReach xc acc.R

/-- `v` is merged into `find x` by the loop for the call `(x, y)`. -/
@[expose] def Mrg (st : State n) (x y v : Fin n) : Prop := st.MS (st.find x) (st.mergeList (st.find y)) v

theorem mergePhase_eq (st : State n) (xc yc : Fin n) :
    mergePhase st xc yc = afterMerge (st.mergeAcc xc yc) xc := rfl

theorem afterMerge_find (acc : MergeAcc n) (xc w : Fin n) : (afterMerge acc xc).find w = acc.st.find w := rfl
theorem afterMerge_dom (acc : MergeAcc n) (xc u : Fin n) :
    u ∈ (afterMerge acc xc).dom ↔ u ∈ acc.st.dom ∨ u = xc := Iff.rfl
theorem afterMerge_scc (acc : MergeAcc n) (xc q : Fin n) :
    (afterMerge acc xc).scc q = if q = xc then acc.C else acc.st.scc q := rfl
theorem afterMerge_reach (acc : MergeAcc n) (xc q : Fin n) :
    (afterMerge acc xc).reach q = if q = xc then acc.R else acc.st.reach q := rfl

end State

namespace Inv

variable {n : Nat} {G : Digraph n} {st : State n}

/-- Lines 7-12 establish the intermediate invariant (ALG-8, ALG-9, ALG-10 for the merge phase). -/
theorem mergePhase_mid (h : Inv G st) {x y : Fin n} (hne : st.find x ≠ st.find y)
    (hm : st.find x ∈ st.reach (st.find y)) :
    Mid G x y ((mergePhase st (st.find x) (st.find y)).reach (st.find x) ∪ {st.find x})
      (mergePhase st (st.find x) (st.find y)) := by
  have hxc : st.find (st.find x) = st.find x := h.root_idem x
  have hxcd : st.find x ∈ st.dom := h.find_mem_dom x
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fold_spec st (st.find x) hxc (st.scc (st.find x))
    (st.reach (st.find x) ∪ {st.find x}) (st.mergeList (st.find y)) (st.mergeList_nodup _)
    (fun v hv => h.mergeList_root _ v hv)
  have f1 : (st.mergeAcc (st.find x) (st.find y)).st.reach = st.reach := f1
  have f2 : (st.mergeAcc (st.find x) (st.find y)).st.scc = st.scc := f2
  have f3 : ∀ w, (st.mergeAcc (st.find x) (st.find y)).st.find w =
      if (∃ v, st.Mrg x y v ∧ st.find w = v) then st.find x else st.find w := f3
  have f4 : ∀ u, u ∈ (st.mergeAcc (st.find x) (st.find y)).st.dom ↔ u ∈ st.dom ∧ ¬ st.Mrg x y u := f4
  have f5 : ∀ w, w ∈ (st.mergeAcc (st.find x) (st.find y)).C ↔
      w ∈ st.scc (st.find x) ∨ ∃ v, st.Mrg x y v ∧ w ∈ st.scc v := f5
  have f6 : ∀ w, w ∈ (st.mergeAcc (st.find x) (st.find y)).R ↔
      w ∈ st.reach (st.find x) ∪ {st.find x} ∨ ∃ v, st.Mrg x y v ∧ (w ∈ st.reach v ∨ w = v) := f6
  have hB : ∀ w, ((∃ v, st.Mrg x y v ∧ st.find w = v) ∨ st.find w = st.find x) ↔ w ∈ G.mergeSet x y :=
    h.merge_mem_iff x y hm
  have hyxc : G.Reaches y (st.find x) := (h.reach_correct y _).1 hm
  have hyx : G.Reaches y x := hyxc.trans_refl (h.find_rr x)
  rw [State.mergePhase_eq]
  generalize hacc : st.mergeAcc (st.find x) (st.find y) = acc at *
  have hMrgS : ∀ u, st.Mrg x y u → u ∈ G.mergeSet x y := fun u hu =>
    (hB u).1 (Or.inl ⟨u, hu, h.mergeList_root _ u hu.1⟩)
  have hMrgRoot : ∀ u, st.Mrg x y u → st.find u = u := fun u hu => h.mergeList_root _ u hu.1
  have hF : ∀ w, acc.st.find w = st.find x ↔ w ∈ G.mergeSet x y := by
    intro w
    rw [f3 w, ← hB w]
    by_cases hA : ∃ v, st.Mrg x y v ∧ st.find w = v
    · rw [if_pos hA]; exact ⟨fun _ => Or.inl hA, fun _ => rfl⟩
    · rw [if_neg hA]; exact ⟨Or.inr, fun hh => hh.resolve_left hA⟩
  have hF2 : ∀ w, w ∉ G.mergeSet x y → acc.st.find w = st.find w := by
    intro w hw
    rw [f3 w, if_neg]
    intro hA
    exact hw ((hB w).1 (Or.inl hA))
  have hxS : x ∈ G.mergeSet x y := (hB x).1 (Or.inr rfl)
  have hxcS : st.find x ∈ G.mergeSet x y := Digraph.mergeSet_closed hxS (h.find_sameSCC x)
  have hFx : acc.st.find x = st.find x := (hF x).2 hxS
  have hnotS : ∀ w, w ∉ G.mergeSet x y → st.find w ∉ G.mergeSet x y := fun w hw hh =>
    hw (Digraph.mergeSet_closed hh (Digraph.sameSCC_symm (h.find_sameSCC w)))
  have hfe : ∀ r, r ∈ st.dom → r ≠ st.find x → ¬ st.Mrg x y r → ∀ w, acc.st.find w = r ↔ st.find w = r := by
    intro r hrd hrx hrM w
    rw [f3 w]
    by_cases hA : ∃ v, st.Mrg x y v ∧ st.find w = v
    · rw [if_pos hA]
      constructor
      · intro e; exact absurd e.symm hrx
      · intro e
        obtain ⟨u, hu, e2⟩ := hA
        have : u = r := e2.symm.trans e
        exact absurd (this ▸ hu) hrM
    · rw [if_neg hA]
  have hreachx : ∀ w, w ∈ (State.afterMerge acc (st.find x)).reach (st.find x) ↔ w ∈ acc.R := by
    intro w
    rw [State.afterMerge_reach, if_pos rfl]
  have hRsub : ∀ t, (t ∈ st.reach (st.find x) ∪ {st.find x} ∨ ∃ v, st.Mrg x y v ∧ (t ∈ st.reach v ∨ t = v)) →
      (G.insertEdge x y).Reaches x t := by
    intro t ht
    rcases ht with ht | ⟨v, hv, ht⟩
    · rcases ht with ht | ht
      · exact (Digraph.reaches_insertEdge_iff G x y x t).2 (Or.inl ((h.reach_correct x t).1 ht))
      · have ht' : t = st.find x := ht
        exact Digraph.reaches_of_insert_edge G x y t (ht' ▸ hxcS.1)
    · have hvS := hMrgS v hv
      rcases ht with ht | ht
      · have : G.Reaches v t := (h.reach_correct v t).1 (by rw [hMrgRoot v hv]; exact ht)
        exact Digraph.reaches_of_insert_edge G x y t (hvS.1.trans (Digraph.ReachesRefl.of_reaches this))
      · exact Digraph.reaches_of_insert_edge G x y t (ht ▸ hvS.1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- root_idem
    intro v
    show acc.st.find (acc.st.find v) = acc.st.find v
    by_cases hv : v ∈ G.mergeSet x y
    · rw [(hF v).2 hv]; exact (hF _).2 hxcS
    · rw [hF2 v hv, hF2 _ (hnotS v hv)]; exact h.root_idem v
  · -- dom_iff
    intro r
    show (r ∈ acc.st.dom ∨ r = st.find x) ↔ acc.st.find r = r
    rw [f4]
    by_cases hr : r ∈ G.mergeSet x y
    · rw [(hF r).2 hr]
      constructor
      · rintro (⟨hrd, hrM⟩ | rfl)
        · rcases (hB r).2 hr with ⟨v, hv, e⟩ | e
          · have : v = r := (((h.dom_iff r).1 hrd).symm.trans e).symm
            exact absurd (this ▸ hv) hrM
          · exact e.symm.trans ((h.dom_iff r).1 hrd)
        · rfl
      · intro e; exact Or.inr e.symm
    · rw [hF2 r hr]
      constructor
      · rintro (⟨hrd, _⟩ | rfl)
        · exact (h.dom_iff r).1 hrd
        · exact absurd hxcS hr
      · intro e
        exact Or.inl ⟨(h.dom_iff r).2 e, fun hM => hr (hMrgS r hM)⟩
  · -- find_same
    intro u w
    show acc.st.find u = acc.st.find w ↔ (G.insertEdge x y).SameSCC u w
    rw [Digraph.sameSCC_insert_merge G hyx u w]
    by_cases hu : u ∈ G.mergeSet x y <;> by_cases hw : w ∈ G.mergeSet x y
    · rw [(hF u).2 hu, (hF w).2 hw]
      exact ⟨fun _ => Or.inr ⟨hu, hw⟩, fun _ => rfl⟩
    · rw [(hF u).2 hu, hF2 w hw]
      constructor
      · intro e
        exact absurd ((hF w).1 (by rw [hF2 w hw]; exact e.symm)) hw
      · rintro (hs | ⟨_, hw'⟩)
        · exact absurd (Digraph.mergeSet_closed hu hs) hw
        · exact absurd hw' hw
    · rw [hF2 u hu, (hF w).2 hw]
      constructor
      · intro e
        exact absurd ((hF u).1 (by rw [hF2 u hu]; exact e)) hu
      · rintro (hs | ⟨hu', _⟩)
        · exact absurd (Digraph.mergeSet_closed hw (Digraph.sameSCC_symm hs)) hu
        · exact absurd hu' hu
    · rw [hF2 u hu, hF2 w hw]
      rw [h.find_same u w]
      exact ⟨Or.inl, fun hh => hh.resolve_right fun ⟨a, _⟩ => hu a⟩
  · -- scc_eq
    intro r hr w
    have hr' : r ∈ acc.st.dom ∨ r = st.find x := hr
    show w ∈ (State.afterMerge acc (st.find x)).scc r ↔ acc.st.find w = r
    rw [State.afterMerge_scc]
    by_cases hrx : r = st.find x
    · rw [if_pos hrx, f5 w, hrx, h.scc_eq _ hxcd w, f3 w]
      constructor
      · rintro (e | ⟨v, hv, e⟩)
        · by_cases hA : ∃ v, st.Mrg x y v ∧ st.find w = v
          · rw [if_pos hA]
          · rw [if_neg hA]; exact e
        · rw [if_pos ⟨v, hv, (h.scc_eq v ((h.dom_iff v).2 (hMrgRoot v hv)) w).1 e⟩]
      · intro e
        by_cases hA : ∃ v, st.Mrg x y v ∧ st.find w = v
        · obtain ⟨v, hv, e2⟩ := hA
          exact Or.inr ⟨v, hv, (h.scc_eq v ((h.dom_iff v).2 (hMrgRoot v hv)) w).2 e2⟩
        · rw [if_neg hA] at e; exact Or.inl e
    · rw [if_neg hrx]
      have hrd : r ∈ st.dom ∧ ¬ st.Mrg x y r := (f4 r).1 (hr'.resolve_right hrx)
      rw [f2, hfe r hrd.1 hrx hrd.2 w]
      exact h.scc_eq r hrd.1 w
  · -- reach_old
    intro r hr hrx w
    have hrx' : r ≠ st.find x := fun e => hrx (by show r = acc.st.find x; rw [hFx]; exact e)
    have hr' : r ∈ acc.st.dom ∨ r = st.find x := hr
    have hrd : r ∈ st.dom ∧ ¬ st.Mrg x y r := (f4 r).1 (hr'.resolve_right hrx')
    show w ∈ (State.afterMerge acc (st.find x)).reach r ↔ ∃ v, acc.st.find v = r ∧ G.Reaches v w
    rw [State.afterMerge_reach, if_neg hrx', f1, h.reach_eq r hrd.1 w]
    exact ⟨fun ⟨v, a, b⟩ => ⟨v, (hfe r hrd.1 hrx' hrd.2 v).2 a, b⟩,
      fun ⟨v, a, b⟩ => ⟨v, (hfe r hrd.1 hrx' hrd.2 v).1 a, b⟩⟩
  · -- reach_hi
    intro w hw
    have hw' : w ∈ (State.afterMerge acc (st.find x)).reach (acc.st.find x) := hw
    rw [hFx] at hw'
    exact hRsub w ((f6 w).1 ((hreachx w).1 hw'))
  · -- reach_lo
    intro v w hv hrw
    have hv' : acc.st.find v = st.find x := by
      have : acc.st.find v = acc.st.find x := hv
      rw [this, hFx]
    show w ∈ (State.afterMerge acc (st.find x)).reach (acc.st.find x)
    rw [hFx]
    refine (hreachx w).2 ((f6 w).2 ?_)
    have hvS := (hF v).1 hv'
    have hw : w ∈ st.reach (st.find v) := (h.reach_correct v w).2 hrw
    rcases (hB v).2 hvS with ⟨u, hu, e⟩ | e
    · exact Or.inr ⟨u, hu, Or.inl (by rwa [e] at hw)⟩
    · exact Or.inl (Or.inl (by rwa [e] at hw))
  · -- seed_lo
    intro t ht
    show t ∈ (State.afterMerge acc (st.find x)).reach (st.find x) ∪ {st.find x}
    have hMy : st.Mrg x y (st.find y) :=
      ⟨(st.mem_mergeList _ _).2 ⟨st.find y, Or.inr rfl, h.root_idem y⟩, hne.symm, hm⟩
    refine Or.inl ((hreachx t).2 ((f6 t).2 (Or.inr ⟨st.find y, hMy, ?_⟩)))
    rcases ht with rfl | ht
    · rcases h.find_sameSCC y with e2 | ⟨p, q⟩
      · exact Or.inr e2
      · exact Or.inl ((h.reach_correct y y).2 (p.trans q))
    · exact Or.inl ((h.reach_correct y t).2 ht)
  · -- seed_hi
    intro t ht
    rcases ht with ht | ht
    · exact hRsub t ((f6 t).1 ((hreachx t).1 ht))
    · exact hRsub t (Or.inl (Or.inr ht))

/-- The invariant depends on the graph only through its reachability relation. -/
theorem of_reaches_iff {G' : Digraph n} (h : Inv G st) (e : ∀ u v, G'.Reaches u v ↔ G.Reaches u v) : Inv G' st := by
  have sc : ∀ u v, G'.SameSCC u v ↔ G.SameSCC u v := fun u v => or_congr Iff.rfl (and_congr (e u v) (e v u))
  exact ⟨h.root_idem, h.dom_iff, fun v w => (h.find_same v w).trans (sc v w).symm, h.scc_eq,
    fun r hr w => (h.reach_eq r hr w).trans (exists_congr fun v => and_congr_right fun _ => (e v w).symm)⟩

/-- Lines 1-3, the vertex `x` is not a root: its component is nontrivial and the loop changes nothing (ALG-7). -/
theorem loop_nonroot (h : Inv G st) {x : Fin n} (hx : x ∉ st.dom) : Inv (G.insertEdge x x) st := by
  have hne : st.find x ≠ x := fun e => hx ((h.dom_iff x).2 e)
  have hloop : G.Reaches x x := by
    rcases h.find_sameSCC x with e | ⟨p, q⟩
    · exact absurd e.symm hne
    · exact p.trans q
  exact h.of_reaches_iff fun u v => Digraph.reaches_insert_loop_of_nontrivial G hloop u v

/-- Lines 1-3, the vertex `x` is a root: `reach[x]` gains `x` (ALG-7). -/
theorem loop_root (h : Inv G st) {x : Fin n} (hx : x ∈ st.dom) :
    Inv (G.insertEdge x x) (st.setReach x (st.reach x ∪ {x})) := by
  have hfx : st.find x = x := (h.dom_iff x).1 hx
  refine ⟨h.root_idem, h.dom_iff, fun v w => ?_, h.scc_eq, ?_⟩
  · have sc : (G.insertEdge x x).SameSCC v w ↔ G.SameSCC v w := by
      have e : ∀ u v, (G.insertEdge x x).Reaches u v ↔ G.Reaches u v ∨ (u = x ∧ v = x) :=
        Digraph.reaches_insert_loop G x
      constructor
      · rintro (rfl | ⟨p, q⟩)
        · exact Or.inl rfl
        · rcases (e v w).1 p with p | ⟨rfl, rfl⟩
          · rcases (e w v).1 q with q | ⟨rfl, rfl⟩
            · exact Or.inr ⟨p, q⟩
            · exact Or.inl rfl
          · exact Or.inl rfl
      · rintro (rfl | ⟨p, q⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨(e v w).2 (Or.inl p), (e w v).2 (Or.inl q)⟩
    exact (h.find_same v w).trans sc.symm
  · intro r hr w
    have e : ∀ u v, (G.insertEdge x x).Reaches u v ↔ G.Reaches u v ∨ (u = x ∧ v = x) :=
      Digraph.reaches_insert_loop G x
    show w ∈ (if r = x then st.reach x ∪ {x} else st.reach r) ↔ _
    by_cases hrx : r = x
    · subst hrx
      rw [if_pos rfl]
      constructor
      · rintro (hw | hw)
        · obtain ⟨v, hv, p⟩ := (h.reach_eq r hx w).1 hw
          exact ⟨v, hv, (e v w).2 (Or.inl p)⟩
        · exact ⟨r, hfx, (e r w).2 (Or.inr ⟨rfl, hw⟩)⟩
      · rintro ⟨v, hv, p⟩
        rcases (e v w).1 p with p | ⟨rfl, hw⟩
        · exact Or.inl ((h.reach_eq r hx w).2 ⟨v, hv, p⟩)
        · exact Or.inr hw
    · rw [if_neg hrx, h.reach_eq r hr w]
      constructor
      · rintro ⟨v, hv, p⟩; exact ⟨v, hv, (e v w).2 (Or.inl p)⟩
      · rintro ⟨v, hv, p⟩
        rcases (e v w).1 p with p | ⟨e1, _⟩
        · exact ⟨v, hv, p⟩
        · have : r = x := by rw [← hv, e1]; exact hfx
          exact absurd this hrx

/-- Lines 4-5: both ends in one component, nothing changes (ALG-6, case (i)). -/
theorem same_scc (h : Inv G st) {x y : Fin n} (hxy : x ≠ y) (hs : st.find x = st.find y) :
    Inv (G.insertEdge x y) st :=
  h.of_reaches_iff fun u v => Digraph.reaches_insert_sameSCC G hxy ((h.find_same x y).1 hs) u v

/-- The reach set of `find y` together with `find y` contains every vertex reachable from `y` in zero or more steps. -/
theorem refl_mem_seed (h : Inv G st) {y t : Fin n} (ht : G.ReachesRefl y t) :
    t ∈ st.reach (st.find y) ∪ {st.find y} := by
  rcases ht with rfl | ht
  · rcases h.find_sameSCC y with e2 | ⟨p, q⟩
    · exact Or.inr e2
    · exact Or.inl ((h.reach_correct y y).2 (p.trans q))
  · exact Or.inl ((h.reach_correct y t).2 ht)

/-- Line 6: no merge. The state is unchanged and satisfies the intermediate invariant with the seed `reach[y_c] + y_c`. -/
theorem noMerge_mid (h : Inv G st) {x y : Fin n} (hxy : x ≠ y)
    (hn : st.find x ∉ st.reach (st.find y)) :
    Mid G x y (st.reach (st.find y) ∪ {st.find y}) st := by
  have hba : ¬ G.Reaches y x := fun p =>
    hn ((h.reach_correct y _).2 (p.trans_refl (h.find_rl x)))
  refine ⟨h.root_idem, h.dom_iff, fun v w => ?_, h.scc_eq, ?_, ?_, ?_, ?_, ?_⟩
  · exact (h.find_same v w).trans (Digraph.sameSCC_insert_of_not_reaches G hxy hba v w).symm
  · intro r hr _ w
    exact h.reach_eq r hr w
  · intro w hw
    exact (Digraph.reaches_insertEdge_iff G x y x w).2 (Or.inl ((h.reach_correct x w).1 hw))
  · intro v w hv hrw
    have : w ∈ st.reach (st.find v) := (h.reach_correct v w).2 hrw
    rwa [hv] at this
  · intro t ht
    exact h.refl_mem_seed ht
  · intro t ht
    rcases ht with ht | ht
    · exact Digraph.reaches_of_insert_edge G x y t
        (Digraph.ReachesRefl.of_reaches ((h.reach_correct y t).1 ht))
    · have ht' : t = st.find y := ht
      exact Digraph.reaches_of_insert_edge G x y t (ht' ▸ h.find_rl y)

end Inv

end

end SccReach
