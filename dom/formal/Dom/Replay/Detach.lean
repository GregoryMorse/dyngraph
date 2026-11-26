module

public import Dom.Replay.Walks
public import Dom.Delete.General
public import Dom.Inc.Update
public import Dom.Dataflow.Equations
public import Dom.Decremental.Target

/-! The unreachable-subtree (detach) case: the structure of `R = subtree(y)` (round D06, obligation 2, part 1).

`dec_dom_sreedhar_gao_lee` (line 159) detaches when `x = idom y` and every predecessor of `y` after the
deletion is unreachable or lies in the subtree of `y`: `Detach G r x y`.  Then

* `reach_g'_iff` -- the vertices of `R := {v | Dom G r y v}` are exactly the ones that become unreachable;
* `entry_R` -- the only edge into `R` from outside is `(x, y)`;
* the graph `rmG G R P` removes the edges from `R` into a set `P` of vertices outside `R`; this is the graph
  `H_i` of the replay (HANDOFF §3.1).  `reach_rm` says it has the same reachable set as `G`, and
  `reroute` that a walk to a vertex of `R` that avoids `d` can be rerouted into `rmG G R P`. -/

set_option linter.unusedSectionVars false

namespace Dom

public section

variable {n : Nat} {G : Graph n} {r x y d : Fin n}

/-- The detach case: `x = idom y` and `y` is unreachable after the deletion of `(x, y)`. -/
structure Detach (G : Graph n) (r x y : Fin n) : Prop where
  hxy : G x y
  hy : IDom G r x y
  hdet : ¬ Reach (G.del x y) r y

/-- `G` without the edges from `R` into `P`. -/
@[expose] def rmG (G : Graph n) (R P : Fin n → Prop) : Graph n := fun a b => G a b ∧ ¬ (R a ∧ P b)

namespace Detach

variable (D : Detach G r x y)
include D

theorem y_ne_r : y ≠ r := Dec.kid_ne_root D.hy

theorem nR_r : ¬ Dom G r y r := fun h => D.y_ne_r (dom_root_eq h)

theorem nR_x : ¬ Dom G r y x := fun h => D.hy.1 (dom_antisymm D.hy.2.1 h)

theorem reach_x : Reach G r x := D.hy.2.1.reach_left

theorem reach_y : Reach G r y := D.hy.2.1.reach

/-- A walk that avoids `y` ends outside the subtree of `y`. -/
theorem av_nR {S : Fin n → Prop} {v : Fin n} {k : Nat}
    (q : PthL G (fun t => S t ∧ t ≠ y) r v k) : ¬ Dom G r y v :=
  fun h => h.2 ⟨k, q.mono fun _ h => h.2⟩

/-- A walk avoiding `y` is a walk of the graph without the edge `(x, y)`. -/
theorem walk_g' {S : Fin n → Prop} {u v : Fin n} {k : Nat} (q : PthL G (fun t => S t ∧ t ≠ y) u v k) :
    PthL (G.del x y) (fun t => S t ∧ t ≠ y) u v k :=
  q.del_avoid (S := fun t => S t ∧ t ≠ y) (fun _ h => h.2)

/-- **The only edge into the subtree of `y` from outside is `(x, y)`.** -/
theorem entry_R {a b : Fin n} (e : G a b) (ha : Reach G r a) (hb : Dom G r y b) (hna : ¬ Dom G r y a) :
    a = x ∧ b = y := by
  by_cases hby : b = y
  · subst hby
    refine ⟨?_, rfl⟩
    apply Classical.byContradiction
    intro hax
    have hav : AvReach G r b a := Classical.byContradiction fun hn => hna ⟨ha, hn⟩
    obtain ⟨k, q⟩ := hav
    have q' : PthL (G.del x b) (fun t => True ∧ t ≠ b) r a k := walk_g' D (q.mono fun _ h => ⟨trivial, h⟩)
    exact D.hdet ⟨k + 1, PthL.step (q'.mono fun _ _ => trivial) ⟨e, fun h => hax h.1⟩ trivial⟩
  · exact absurd (entry hb hby e ha) hna

/-- **The vertices of the subtree of `y` are exactly those that become unreachable.** -/
theorem reach_g'_iff {v : Fin n} (hv : Reach G r v) : Reach (G.del x y) r v ↔ ¬ Dom G r y v := by
  constructor
  · rintro ⟨k, p⟩ hd
    rcases p.avoid_or_split y with q | ⟨k1, k2, _, p1, _⟩
    · exact hd.2 ⟨k, (q.mono fun _ h => h.2).graph_mono fun _ _ e => e.1⟩
    · exact D.hdet ⟨k1, p1⟩
  · intro hd
    have hav : AvReach G r y v := Classical.byContradiction fun hn => hd ⟨hv, hn⟩
    obtain ⟨k, q⟩ := hav
    exact ⟨k, (walk_g' D (S := fun _ => True) (q.mono fun _ h => ⟨trivial, h⟩)).mono fun _ _ => trivial⟩

end Detach

/-! ### The graph `H = G − (R × P)` -/

section Rm

variable {R P Q : Fin n → Prop}

theorem rmG_sub : ∀ a b, rmG G R P a b → G a b := fun _ _ e => e.1

theorem rmG_mono (h : ∀ b, P b → Q b) : ∀ a b, rmG G R Q a b → rmG G R P a b :=
  fun _ _ e => ⟨e.1, fun hh => e.2 ⟨hh.1, h _ hh.2⟩⟩

theorem rmG_src {a b : Fin n} (e : G a b) (h : ¬ R a) : rmG G R P a b := ⟨e, fun hh => h hh.1⟩

theorem rmG_head {a b : Fin n} (hP : ∀ b, P b → ¬ R b) (e : G a b) (h : R b) : rmG G R P a b :=
  ⟨e, fun hh => hP _ hh.2 h⟩

end Rm

namespace Detach

variable (D : Detach G r x y)
include D

variable {P : Fin n → Prop}

/-- A walk of the graph without `(x, y)` from the root stays outside the subtree of `y`; hence it is a walk of
`rmG G R P` for every `P`. -/
theorem g'_walk_rm {v : Fin n} {k : Nat} (p : PthL (G.del x y) (fun _ => True) r v k) :
    PthL (rmG G (Dom G r y) P) (fun _ => True) r v k := by
  induction p with
  | refl s => exact PthL.refl s
  | step p' e s ih =>
    rename_i v0 w0 k0
    have hr0 : Reach (G.del x y) r v0 := ⟨k0, p'⟩
    have hv0 : Reach G r v0 := ⟨k0, p'.graph_mono fun _ _ e => e.1⟩
    have hn : ¬ Dom G r y v0 := (D.reach_g'_iff hv0).mp hr0
    exact PthL.step ih (rmG_src e.1 hn) s

/-- A walk inside the subtree of `y` is a walk of `rmG G R P`, since `P` lies outside the subtree. -/
theorem walk_in_R_rm (hP : ∀ b, P b → ¬ Dom G r y b) {u v : Fin n} {k : Nat}
    (q : PthL G (Dom G r y) u v k) : PthL (rmG G (Dom G r y) P) (Dom G r y) u v k := by
  induction q with
  | refl s => exact PthL.refl s
  | step _ e s ih => exact PthL.step ih (rmG_head hP e s) s

/-- **`rmG` keeps the reachable set**, for every `P` outside the subtree of `y`. -/
theorem reach_rm (hP : ∀ b, P b → ¬ Dom G r y b) {v : Fin n} :
    Reach (rmG G (Dom G r y) P) r v ↔ Reach G r v := by
  constructor
  · rintro ⟨k, p⟩
    exact ⟨k, p.graph_mono rmG_sub⟩
  · intro hv
    by_cases hR : Dom G r y v
    · -- through `(x, y)` and inside the subtree
      have hx : Reach (G.del x y) r x := (D.reach_g'_iff D.reach_x).mpr D.nR_x
      obtain ⟨kx, px⟩ := hx
      have px' := D.g'_walk_rm (P := P) px
      obtain ⟨kw, pw⟩ := walk_in_sub hR
      have pw' := D.walk_in_R_rm hP pw
      exact ⟨_, (PthL.step px' (rmG_src D.hxy D.nR_x) trivial).append (pw'.mono fun _ _ => trivial)⟩
    · obtain ⟨k, p⟩ := (D.reach_g'_iff hv).mpr hR
      exact ⟨k, D.g'_walk_rm (P := P) p⟩

/-- Every vertex of a walk from the root that avoids `y` lies outside the subtree of `y`. -/
theorem walk_noR {S : Fin n → Prop} {v : Fin n} {k : Nat} (q : PthL G (fun t => S t ∧ t ≠ y) r v k) :
    PthL G (fun t => (S t ∧ t ≠ y) ∧ ¬ Dom G r y t) r v k := by
  induction q with
  | refl s => exact PthL.refl ⟨s, D.nR_r⟩
  | step p e s ih => exact PthL.step ih e ⟨s, D.av_nR (PthL.step p e s)⟩

/-- A walk inside the subtree of `y` (with an extra predicate) is a walk of `rmG G R P`. -/
theorem walk_in_R_rm_S (hP : ∀ b, P b → ¬ Dom G r y b) {S : Fin n → Prop} {u v : Fin n} {k : Nat}
    (q : PthL G (fun t => S t ∧ Dom G r y t) u v k) :
    PthL (rmG G (Dom G r y) P) (fun t => S t ∧ Dom G r y t) u v k := by
  induction q with
  | refl s => exact PthL.refl s
  | step _ e s ih => exact PthL.step ih (rmG_head hP e s.2) s

/-- **Rerouting.**  A walk from the root to a vertex of the subtree of `y` that avoids `d` can be replaced by a
walk of `rmG G R P` that avoids `d`: the walk enters the subtree through `(x, y)` (an edge of `rmG` whose source
lies outside) and, after its last visit to `y`, never leaves the subtree. -/
theorem reroute (hP : ∀ b, P b → ¬ Dom G r y b) {s' : Fin n} (hs : Dom G r y s') {k : Nat}
    (q : PthL G (fun t => t ≠ d) r s' k) :
    ∃ k', PthL (rmG G (Dom G r y) P) (fun t => t ≠ d) r s' k' := by
  rcases q.split_first y with av | ⟨k1, k2, hk, suf, pre⟩
  · exact absurd hs (D.av_nR av)
  · rcases pre with ⟨hu, _⟩ | ⟨a, k1', hk1, pfx, ea⟩
    · exact absurd hu.symm D.y_ne_r
    · have hna : ¬ Dom G r y a := D.av_nR pfx
      have pre' := D.walk_noR pfx
      have pre'' : PthL (rmG G (Dom G r y) P) (fun t => (t ≠ d ∧ t ≠ y) ∧ ¬ Dom G r y t) r a k1' :=
        PthL.mono_on (T := fun t => ¬ Dom G r y t) (fun _ _ hT e => rmG_src e hT) pre'
      have W1 : PthL (rmG G (Dom G r y) P) (fun t => t ≠ d) r y (k1' + 1) :=
        PthL.step (pre''.mono fun _ h => h.1.1) (rmG_src ea hna) suf.src
      rcases suf.split_last y with av2 | ⟨j1, j2, hj, pre2, tail⟩
      · exact absurd rfl av2.src.2
      · rcases tail with ⟨hv, _⟩ | ⟨b', k2', _, eb, q'⟩
        · subst hv
          exact ⟨_, W1⟩
        · have hry : Reach G r y := D.reach_y
          have hb : Reach G r b' := by
            obtain ⟨kk, pk⟩ := hry
            exact ⟨kk + 1, PthL.step pk eb trivial⟩
          have qc := tail_in_sub (S := fun t => t ≠ d ∧ t ≠ y) (c := y) (fun t h => h.2) hb hs q'.tgt.2 q'
          have qc' := D.walk_in_R_rm_S hP qc
          exact ⟨_, (PthL.step W1 (rmG_head hP eb qc.src.2) qc.src.1.1).append
            (qc'.mono fun _ h => h.1.1)⟩

end Detach

end

end Dom
