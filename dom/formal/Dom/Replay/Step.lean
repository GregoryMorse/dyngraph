module

public import Dom.Replay.Detach
public import Dom.Replay.IdfR
public import Dom.Decremental.Cover

/-! One call of the detach replay as a decremental update (round D06, obligation 2, part 2).

After the subtree `R = subtree(y)` is cut out, `do_dec(None, b)` runs for a target `b ∉ R`.  Semantically the
tree before the call is `Dom(H₀)` with `H₀ = G − (R × P₀)`, the call deletes the edges from `R` into the
affected set `A = {c ∈ IdfR b | level c = level b}`, and the tree after the call is `Dom(H₁)`,
`H₁ = G − (R × (P₀ ∪ A))`.

* `repAff`, `repP` -- the affected set and the enlarged removed set;
* `replay_cov` -- **coverage**: a child of `z = idom_{H₀} b` outside `A` keeps its dominators when the edges
  `R × A` are removed (the restricted frontier is enough: a walk that dips into `R` is rerouted through
  `(x, y)`, see `Detach.reroute`);
* `Dec.Ctx.ofRem` -- the decremental context of the call, so every generic theorem about `SGL-ORIG`,
  `SGL-MON` and `SGL-TREE` applies to it verbatim. -/

namespace Dom

public section

variable {n : Nat} {G : Graph n} {r x y z b c d a t : Fin n} {P0 : Fin n → Prop}

/-- The affected children of the call: the restricted closure of `b` at the level of `b`. -/
@[expose] def repAff (H : Graph n) (r : Fin n) (R : Fin n → Prop) (b c : Fin n) : Prop :=
  IdfR H r R b c ∧ sdomCnt H r c = sdomCnt H r b

/-- The removed set after the call. -/
@[expose] def repP (G : Graph n) (r y : Fin n) (P0 : Fin n → Prop) (b : Fin n) : Fin n → Prop :=
  fun t => P0 t ∨ repAff (rmG G (Dom G r y) P0) r (Dom G r y) b t

theorem repP_nR (hP0 : ∀ t, P0 t → ¬ Dom G r y t) (hb : ¬ Dom G r y b) :
    ∀ t, repP G r y P0 b t → ¬ Dom G r y t := by
  intro t ht
  rcases ht with h | h
  · exact hP0 t h
  · exact IdfR.not_R hb h.1

theorem repP_mono : ∀ t, P0 t → repP G r y P0 b t := fun _ h => Or.inl h

/-- A removed edge starts in `R` and ends in the affected set. -/
theorem removed_head {a t : Fin n} (h0 : rmG G (Dom G r y) P0 a t)
    (h1 : ¬ rmG G (Dom G r y) (repP G r y P0 b) a t) :
    Dom G r y a ∧ repAff (rmG G (Dom G r y) P0) r (Dom G r y) b t := by
  unfold rmG at h0 h1
  have hn : Dom G r y a ∧ repP G r y P0 b t := by
    by_cases hh : Dom G r y a ∧ repP G r y P0 b t
    · exact hh
    · exact absurd ⟨h0.1, hh⟩ h1
  refine ⟨hn.1, ?_⟩
  rcases hn.2 with h | h
  · exact absurd ⟨hn.1, h⟩ h0.2
  · exact h

namespace Detach

variable (D : Detach G r x y)
include D

/-- **Coverage of the replay call.**  A child `c` of `z = idom_{H₀} b` outside the affected set keeps its
dominators when the edges from `R` into the affected set are removed. -/
theorem replay_cov (hP0 : ∀ t, P0 t → ¬ Dom G r y t) (hb : ¬ Dom G r y b)
    (hz : IDom (rmG G (Dom G r y) P0) r z b) (hc : IDom (rmG G (Dom G r y) P0) r z c)
    (hnA : ¬ repAff (rmG G (Dom G r y) P0) r (Dom G r y) b c) (d : Fin n) :
    Dom (rmG G (Dom G r y) (repP G r y P0 b)) r d c ↔ Dom (rmG G (Dom G r y) P0) r d c := by
  have hP1 := repP_nR hP0 hb
  have hsub : ∀ a t, rmG G (Dom G r y) (repP G r y P0 b) a t → rmG G (Dom G r y) P0 a t :=
    rmG_mono repP_mono
  have hhead : ∀ a t, rmG G (Dom G r y) P0 a t → ¬ rmG G (Dom G r y) (repP G r y P0 b) a t →
      IDom (rmG G (Dom G r y) P0) r z t := by
    intro a t h0 h1
    have hh := removed_head h0 h1
    exact aff_idom hz hh.2.1.to_idf hh.2.2
  have hreachH : ∀ v, Reach (rmG G (Dom G r y) P0) r v ↔ Reach G r v := fun v => D.reach_rm hP0
  have hreach : ∀ a t, rmG G (Dom G r y) P0 a t → ¬ rmG G (Dom G r y) (repP G r y P0 b) a t →
      Reach (rmG G (Dom G r y) (repP G r y P0 b)) r t := by
    intro a t h0 h1
    have hh := removed_head h0 h1
    exact (D.reach_rm hP1).mpr (Reach.of_edge hh.1.reach h0.1)
  refine Iff.intro ?_ (fun h => dom_mono_gen hsub h ((D.reach_rm hP1).mpr ((hreachH _).mp h.reach)))
  intro h
  apply Classical.byContradiction
  intro hd
  have hRc : Reach (rmG G (Dom G r y) P0) r c := hc.2.1.reach
  have hav : AvReach (rmG G (Dom G r y) P0) r d c := Classical.byContradiction fun hn => hd ⟨hRc, hn⟩
  obtain ⟨k, P⟩ := hav
  have hzloc : Dom (rmG G (Dom G r y) (repP G r y P0 b)) r d z ↔ Dom (rmG G (Dom G r y) P0) r d z :=
    dom_loc_gen hsub hhead hreach (fun h' => h'.2 rfl) hz.2.1.reach_left
  have hnz : ¬ Dom (rmG G (Dom G r y) (repP G r y P0 b)) r d z :=
    fun h' => hd (dom_trans (hzloc.mp h') hc.2.1)
  have hRz' : Reach (rmG G (Dom G r y) (repP G r y P0 b)) r z :=
    (D.reach_rm hP1).mpr ((hreachH _).mp hz.2.1.reach_left)
  have hz_av : AvReach (rmG G (Dom G r y) (repP G r y P0 b)) r d z :=
    Classical.byContradiction fun hn => hnz ⟨hRz', hn⟩
  obtain ⟨kz, Pz⟩ := hz_av
  -- the subtree case: reroute through `(x, y)`
  by_cases hcR : Dom G r y c
  · obtain ⟨k', Q⟩ := D.reroute hP1 hcR (P.graph_mono rmG_sub)
    exact h.2 ⟨k', Q⟩
  rcases P.rem_walk (G' := rmG G (Dom G r y) (repP G r y P0 b)) with q | ⟨b', k1, k2, _, ⟨s, es, ns⟩, p1, W⟩
  · exact h.2 ⟨k, q⟩
  have hh := removed_head es ns
  refine (W.avoid_or_split z).elim (fun W1 => ?_) (fun ⟨j1, j2, _, _, Z⟩ => h.2 ⟨kz + j2, Pz.append Z⟩)
  have hb'reach : Reach (rmG G (Dom G r y) P0) r b' := ⟨k1, p1.mono fun _ _ => trivial⟩
  rcases W1.split_pred (Dom G r y) with W2 | ⟨k1', k2', a', _, Wa, hRa, tail⟩
  · -- the walk stays outside `R`: restricted frontier
    have W3 : PthL (rmG G (Dom G r y) P0) (fun t => t ≠ z ∧ ¬ Dom G r y t) b' c k2 :=
      (W2.mono fun _ h => ⟨h.1.2, h.2⟩).graph_mono hsub
    have hI : IdfR (rmG G (Dom G r y) P0) r (Dom G r y) b' c := idfR_of_walk hb'reach hc W3
    apply hnA
    refine ⟨(hh.2.1).trans hI, ?_⟩
    have := sdomCnt_idom hz
    have := sdomCnt_idom hc
    omega
  · -- the walk dips into `R`: reroute the whole walk to the dip
    have Wa' : PthL (rmG G (Dom G r y) P0) (fun t => t ≠ d) b' a' k1' :=
      (Wa.mono fun _ h => h.1).graph_mono hsub
    have Pfull : PthL (rmG G (Dom G r y) P0) (fun t => t ≠ d) r a' (k1 + k1') :=
      (p1).append Wa'
    obtain ⟨k', Q⟩ := D.reroute hP1 hRa (Pfull.graph_mono rmG_sub)
    rcases tail with ⟨hv, _⟩ | ⟨t', k2'', _, et, Wt⟩
    · exact hcR (hv ▸ hRa)
    · have Wt' : PthL (rmG G (Dom G r y) (repP G r y P0 b)) (fun t => t ≠ d) t' c k2'' :=
        Wt.mono fun _ h => h.1.1
      exact h.2 ⟨_, (PthL.step Q et Wt.src.1.1).append Wt'⟩

omit D in
theorem rep_hhead (hz : IDom (rmG G (Dom G r y) P0) r z b) :
    ∀ a t, rmG G (Dom G r y) P0 a t → ¬ rmG G (Dom G r y) (repP G r y P0 b) a t →
      IDom (rmG G (Dom G r y) P0) r z t := by
  intro a t h0 h1
  have hh := removed_head h0 h1
  exact aff_idom hz hh.2.1.to_idf hh.2.2

theorem rep_hreach (hP0 : ∀ t, P0 t → ¬ Dom G r y t) (hb : ¬ Dom G r y b) :
    ∀ a t, rmG G (Dom G r y) P0 a t → ¬ rmG G (Dom G r y) (repP G r y P0 b) a t →
      Reach (rmG G (Dom G r y) (repP G r y P0 b)) r t := by
  intro a t h0 h1
  have hh := removed_head h0 h1
  exact (D.reach_rm (repP_nR hP0 hb)).mpr (Reach.of_edge hh.1.reach h0.1)

end Detach

open Classical in
/-- **The decremental context of one replay call** (`do_dec(None, b)` after the detach of `R = subtree(y)`):
the graph before is `G − (R × P₀)`, after it is `G − (R × (P₀ ∪ A))`, the pivot is `b ∉ R` with
`z = idom b`, and the affected predicate is the restricted closure at the level of `b`. -/
@[expose] noncomputable def Dec.Ctx.ofRem (D : Detach G r x y) (hP0 : ∀ t, P0 t → ¬ Dom G r y t)
    (hb : ¬ Dom G r y b) (hz : IDom (rmG G (Dom G r y) P0) r z b) : Dec.Ctx n where
  G := rmG G (Dom G r y) P0
  G' := rmG G (Dom G r y) (repP G r y P0 b)
  r := r
  z := z
  Aff := repAff (rmG G (Dom G r y) P0) r (Dom G r y) b
  top := topOf (rmG G (Dom G r y) P0) r (repAff (rmG G (Dom G r y) P0) r (Dom G r y) b)
  hsub := rmG_mono (fun _ h => repP_mono _ h)
  hz := hz.2.1.reach_left
  hreach := fun _ h => (D.reach_rm (repP_nR hP0 hb)).mpr ((D.reach_rm hP0).mp h)
  hstatic := fun q d hq hns =>
    dom_static_gen (rmG_mono (fun _ h => repP_mono _ h)) (Detach.rep_hhead hz) (D.rep_hreach hP0 hb)
      (fun c hc hnA d => D.replay_cov hP0 hb hz hc hnA d) hq hns
  hblock := fun c p d hk hcp hr =>
    dom_sub_gen (rmG_mono (fun _ h => repP_mono _ h))
      (fun a t e hct hne => by
        by_cases h' : rmG G (Dom G r y) (repP G r y P0 b) a t
        · exact h'
        · exact absurd ⟨hct, hne⟩ (kid_hy (Detach.rep_hhead hz a t e h') hk)) hcp hr
  hAff := fun c hA => aff_idom hz hA.1.to_idf hA.2
  top_spec := fun q c => topOf_spec (fun c hA => aff_idom hz hA.1.to_idf hA.2) q c

end

end Dom
