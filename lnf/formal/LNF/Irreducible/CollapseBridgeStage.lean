module

public import LNF.Irreducible.CollapseBridge

public section

/-! L09, one stage of the bridge (`irred:def:collapse` reducible specialization).

Given `Sim st rs` (no re-entry so far) and two stage facts of the construction -- no vertex but `h`
is represented by `h`, and the representative of a vertex of `T(h)` lies in `T(h)` --
* `stage_none_iff`: the reducible step fails exactly when the irreducible closure at `h` records a
  re-entry;
* `stage_sim`: when it succeeds, the irreducible step simulates it, and the stage body agrees. -/

set_option autoImplicit false

namespace LNF.Irreducible

open LNF
open LNF.Reducible (CollapseInputs CollapseState staticSeeds staticCollection expand collapseStep
  captureBody markSeedless collectValidate rawCandidate)

universe u
variable {V : Type u} [DecidableEq V]

/-- The reducible stage's expansion closure: the members of the collected body. -/
def QQ (I : CollapseInputs V) (rs : CollapseState V) (h : V) : V → Prop :=
  PredClosure (fun k u => expand (staticCollection I rs h) k u = true)
    (fun k => (staticCollection I rs h).seeds k = true)

theorem anc_iff (J : Jungle V) (a b : V) : J.Anc a b ↔ intervalAncestor J a b :=
  ancestor_iff_interval J a b

section
variable (I : CollapseInputs V) (enc : V → Nat) (G : Flow)
  (R : FlowRep I enc G) {st : CState} {rs : CollapseState V} (S : Sim enc st rs) (h : V)

include R S in
theorem seeds_mem_iff (g : Nat) :
    g ∈ seeds (G) st (enc h) ↔ ∃ k, staticSeeds I rs h k = true ∧ g = enc k := by
  unfold seeds
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxv, hb⟩ := List.mem_filter.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (by rw [R.verts] at hxv; exact hxv)
    have hb' := (rep_back R v h).mp hb
    refine ⟨rs.owner v, ?_, S.rho v⟩
    rw [LNF.Reducible.staticSeeds_iff]
    exact ⟨v, hv, hb'.1, hb'.2.1, (anc_iff _ _ _).mpr hb'.2.2, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨v, hv, he, hne, hanc, ho⟩ := (LNF.Reducible.staticSeeds_iff I rs h k).mp hk
    refine ⟨enc v, List.mem_filter.mpr ⟨(by rw [R.verts]; exact List.mem_map.mpr ⟨v, hv, rfl⟩),
      (rep_back R v h).mpr ⟨he, hne, (anc_iff _ _ _).mp hanc⟩⟩, ?_⟩
    rw [S.rho, ho]

include R S in
theorem fact_b_QQ : ∀ x, Fact (G) st (enc h) x → ∀ g, x = .b g →
    ∃ k, g = enc k ∧ QQ I rs h k := by
  intro x f
  induction f with
  | seed hg =>
    intro g' e
    cases e
    obtain ⟨k, hk, rfl⟩ := (seeds_mem_iff I enc G R S h _).mp hg
    exact ⟨k, rfl, PredClosure.seed hk⟩
  | @absorb u w base hw plain anc ne ih =>
    intro g' e
    cases e
    obtain ⟨k0, rfl, q0⟩ := ih u rfl
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp (by rw [R.verts] at hw; exact hw)
    have pl := (rep_plain R w' k0).mp plain
    refine ⟨rs.owner w', S.rho w', PredClosure.pred ?_ q0⟩
    rw [LNF.Reducible.static_expansion_iff]
    refine ⟨?_, w', hw', pl.1, pl.2.1, ?_, rfl⟩
    · rw [S.rho] at ne
      exact fun e => ne (by rw [e])
    · exact fun a => pl.2.2 ((anc_iff _ _ _).mp a.2)
  | record _ _ _ _ _ => intro g' e; cases e
  | inherit _ h2 _ _ => intro g' e; exfalso; rw [S.ent] at h2; cases h2
  | reabsorb _ h2 _ _ _ => intro g' e; exfalso; rw [S.ent] at h2; cases h2

include R S in
theorem QQ_fact (norec : ∀ w u, ¬ Fact (G) st (enc h) (.r w u)) :
    ∀ k, QQ I rs h k → Fact (G) st (enc h) (.b (enc k)) := by
  intro k q
  induction q with
  | seed hk => exact Fact.seed ((seeds_mem_iff I enc G R S h _).mpr ⟨_, hk, rfl⟩)
  | @pred k u ex q ih =>
    obtain ⟨hne, w, hw, he, hwu, hnb, ho⟩ := (LNF.Reducible.static_expansion_iff I rs h k u).mp ex
    have pl : (G).plain (enc w) (enc u) = true :=
      (rep_plain R w u).mpr ⟨he, hwu, fun a => hnb ⟨hwu, (anc_iff _ _ _).mpr a⟩⟩
    have hwv : enc w ∈ (G).verts := by rw [R.verts]; exact List.mem_map.mpr ⟨w, hw, rfl⟩
    have ancT : (G).anc (enc h) (st.rho (enc w)) = true := by
      cases hc : (G).anc (enc h) (st.rho (enc w))
      · exact (norec _ _ (Fact.record ih hwv pl hc)).elim
      · rfl
    have nh : st.rho (enc w) ≠ enc h := by
      rw [S.rho, ho]
      exact fun e => hne ((enc_inj R).mp e)
    have := Fact.absorb ih hwv pl ancT nh
    rw [S.rho, ho] at this
    exact this

include R S in
theorem QQ_or_rec : ∀ k, QQ I rs h k →
    Fact (G) st (enc h) (.b (enc k)) ∨
      ∃ w u, Fact (G) st (enc h) (.r w u) := by
  intro k q
  induction q with
  | seed hk => exact Or.inl (Fact.seed ((seeds_mem_iff I enc G R S h _).mpr ⟨_, hk, rfl⟩))
  | @pred k u ex q ih =>
    rcases ih with ih | ih
    · obtain ⟨hne, w, hw, he, hwu, hnb, ho⟩ :=
        (LNF.Reducible.static_expansion_iff I rs h k u).mp ex
      have pl : (G).plain (enc w) (enc u) = true :=
        (rep_plain R w u).mpr ⟨he, hwu, fun a => hnb ⟨hwu, (anc_iff _ _ _).mpr a⟩⟩
      have hwv : enc w ∈ (G).verts := by rw [R.verts]; exact List.mem_map.mpr ⟨w, hw, rfl⟩
      by_cases ancT : (G).anc (enc h) (st.rho (enc w)) = true
      · have nh : st.rho (enc w) ≠ enc h := by
          rw [S.rho, ho]
          exact fun e => hne ((enc_inj R).mp e)
        have := Fact.absorb ih hwv pl ancT nh
        rw [S.rho, ho] at this
        exact Or.inl this
      · exact Or.inr ⟨_, _, Fact.record ih hwv pl (by simpa using ancT)⟩
    · exact Or.inr ih

include R S in
theorem any_seeds_iff (registered : ∀ v, v ∈ I.vertices) :
    I.vertices.any (staticSeeds I rs h) = true ↔ seeds (G) st (enc h) ≠ [] := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, _, hk⟩ e
    have := (seeds_mem_iff I enc G R S h (enc k)).mpr ⟨k, hk, rfl⟩
    rw [e] at this
    cases this
  · intro ne
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨k, hk, _⟩ := (seeds_mem_iff I enc G R S h g).mp hg
    exact ⟨k, registered k, hk⟩

theorem rawCandidate_plain (w v : V) :
    rawCandidate (staticCollection I rs h) w v = true ↔
      I.edge w v = true ∧ w ≠ v ∧ ¬ intervalAncestor I.jungle v w := by
  rw [LNF.Reducible.rawCandidate_iff]
  have sb := LNF.Reducible.staticBack_iff I w v
  show I.edge w v = true ∧ w ≠ v ∧ LNF.Reducible.staticBack I w v = false ↔ _
  constructor
  · rintro ⟨e, ne, b⟩
    refine ⟨e, ne, fun a => ?_⟩
    have : LNF.Reducible.staticBack I w v = true := sb.mpr ⟨ne, (anc_iff _ _ _).mpr a⟩
    rw [b] at this
    cases this
  · rintro ⟨e, ne, na⟩
    exact ⟨e, ne, Bool.eq_false_iff.mpr fun b => na ((anc_iff _ _ _).mp (sb.mp b).2)⟩

include R S in
theorem stage_none_iff (registered : ∀ v, v ∈ I.vertices)
    (hF2 : ∀ v, intervalAncestor I.jungle h v → intervalAncestor I.jungle h (rs.owner v)) :
    collapseStep I rs h = none ↔
      ∃ w u, Fact (G) st (enc h) (.r w u) := by
  constructor
  · intro hn
    by_cases hany : I.vertices.any (staticSeeds I rs h) = true
    · have hcv : collectValidate (staticCollection I rs h) = none := by
        cases hc : collectValidate (staticCollection I rs h) with
        | none => rfl
        | some b => simp [collapseStep, hany, hc] at hn
      rcases (LNF.Reducible.collect_rejection (staticCollection I rs h) registered).mp hcv with
        ⟨s, hs, hna⟩ | ⟨v, hv, w, hw, hna⟩
      · exfalso
        obtain ⟨v, _, _, _, hanc, ho⟩ := (LNF.Reducible.staticSeeds_iff I rs h s).mp hs
        have := hF2 v ((anc_iff _ _ _).mp hanc)
        rw [ho] at this
        have hna' : decide (intervalAncestor I.jungle h s) = false := hna
        exact absurd this (of_decide_eq_false hna')
      · have q : QQ I rs h v :=
          (LNF.worklist_exact_registered (expand (staticCollection I rs h)) I.vertices registered
            (staticCollection I rs h).seeds v).mp hv
        rcases QQ_or_rec I enc G R S h v q with hb | hr
        · have pl := (rawCandidate_plain I h w v).mp hw
          have hna' : decide (intervalAncestor I.jungle h (rs.owner w)) = false := hna
          have hwv : enc w ∈ (G).verts := by rw [R.verts]; exact List.mem_map.mpr ⟨w, registered w, rfl⟩
          have hplain : (G).plain (enc w) (enc v) = true :=
            (rep_plain R w v).mpr pl
          have hanc : (G).anc (enc h) (st.rho (enc w)) = false := by
            rw [S.rho]
            cases hc : (G).anc (enc h) (enc (rs.owner w))
            · rfl
            · exact absurd ((rep_anc R _ _).mp hc) (of_decide_eq_false hna')
          exact ⟨_, _, Fact.record hb hwv hplain hanc⟩
        · exact hr
    · exfalso
      simp [collapseStep, hany] at hn
  · rintro ⟨w, u, hr⟩
    cases hc : collapseStep I rs h with
    | none => rfl
    | some rs' =>
      exfalso
      have hany : I.vertices.any (staticSeeds I rs h) = true :=
        (any_seeds_iff I enc G R S h registered).mpr (fact_seeds_ne hr)
      cases hcv : collectValidate (staticCollection I rs h) with
      | none => simp [collapseStep, hany, hcv] at hc
      | some body =>
        have hsucc := (LNF.Reducible.collect_success (staticCollection I rs h) registered body).mp hcv
        cases hr with
        | record base hw plain anc =>
          obtain ⟨k0, hk0, q0⟩ := fact_b_QQ I enc G R S h _ base _ rfl
          obtain ⟨w', hw', rfl⟩ := List.mem_map.mp (by rw [R.verts] at hw; exact hw)
          subst hk0
          have pl := (rep_plain R w' k0).mp plain
          have hkb : k0 ∈ body := by
            rw [hsucc.2.1]
            exact (LNF.worklist_exact_registered (expand (staticCollection I rs h)) I.vertices
              registered (staticCollection I rs h).seeds k0).mpr q0
          have hal := hsucc.2.2 k0 hkb w' ((rawCandidate_plain I h w' k0).mpr pl)
          have hal' : intervalAncestor I.jungle h (rs.owner w') :=
            of_decide_eq_true (show decide (intervalAncestor I.jungle h (rs.owner w')) = true from hal)
          have := (rep_anc R h (rs.owner w')).mpr hal'
          rw [← S.rho] at this
          rw [this] at anc
          cases anc
        | inherit _ h2 _ => rw [S.ent] at h2; cases h2

theorem contains_nat_iff {l : List Nat} {a : Nat} : l.contains a = true ↔ a ∈ l := by simp

include R S in
theorem stage_sim (registered : ∀ v, v ∈ I.vertices)
    (hF1 : ∀ v, rs.owner v = h → v = h)
    (hF2 : ∀ v, intervalAncestor I.jungle h v → intervalAncestor I.jungle h (rs.owner v))
    (hB : rs.bodies h = []) {rs' : CollapseState V} (hs : collapseStep I rs h = some rs') :
    Sim enc (step (G) st (enc h)) rs' ∧
      ∀ v, v ∈ rs'.bodies h ↔ enc v ∈ bodyOf (closure (G) st (enc h)) := by
  have wf := sim_wf R registered S
  have mem_cl : ∀ x, x ∈ closure (G) st (enc h) ↔
      Fact (G) st (enc h) x := closureIter_fuel_exact (h := enc h) wf
  have norec : ∀ w u, ¬ Fact (G) st (enc h) (.r w u) := by
    intro w u hr
    have := (stage_none_iff I enc G R S h registered hF2).mpr ⟨w, u, hr⟩
    rw [this] at hs
    cases hs
  have recs : recordsOf (closure (G) st (enc h)) = [] := by
    cases hr0 : recordsOf (closure (G) st (enc h)) with
    | nil => rfl
    | cons a t =>
      exfalso
      obtain ⟨w, u⟩ := a
      exact norec w u ((mem_cl _).mp (mem_recordsOf.mp (by rw [hr0]; simp)))
  have hrecs : (recordsOf (closure (G) st (enc h))).isEmpty = true := by
    rw [recs]; rfl
  by_cases hany : I.vertices.any (staticSeeds I rs h) = true
  · -- the stage has seeds: the collected body is the irreducible body
    have hsne := (any_seeds_iff I enc G R S h registered).mp hany
    cases hcv : collectValidate (staticCollection I rs h) with
    | none => simp [collapseStep, hany, hcv] at hs
    | some body =>
      have hs' : captureBody rs h body = rs' := by simpa [collapseStep, hany, hcv] using hs
      subst hs'
      have hb : ∀ k, k ∈ body ↔ QQ I rs h k := by
        intro k
        rw [((LNF.Reducible.collect_success (staticCollection I rs h) registered body).mp hcv).2.1]
        exact LNF.worklist_exact_registered (expand (staticCollection I rs h)) I.vertices registered
          (staticCollection I rs h).seeds k
      have hbody : ∀ k, k ∈ body ↔ enc k ∈ bodyOf (closure (G) st (enc h)) := by
        intro k
        rw [mem_bodyOf, mem_cl]
        constructor
        · exact fun hk => QQ_fact I enc G R S h norec k ((hb k).mp hk)
        · intro hf
          obtain ⟨k', hk', q⟩ := fact_b_QQ I enc G R S h _ hf _ rfl
          have := (enc_inj R).mp hk'
          subst this
          exact (hb k).mpr q
      have hhb : h ∉ body := LNF.Reducible.static_body_excludes_header I rs h registered hF1 hcv
      have hbne : (bodyOf (closure (G) st (enc h))).isEmpty = false := by
        obtain ⟨g, hg⟩ := (body_exists_iff (G) st (enc h)).mpr hsne
        cases hc : (bodyOf (closure (G) st (enc h))) with
        | nil => rw [hc] at hg; cases hg
        | cons _ _ => rfl
      refine ⟨⟨fun v => ?_, fun v => ?_, fun v => ?_, fun u => ?_⟩, fun v => ?_⟩
      · show (if (bodyOf (closure (G) st (enc h))).contains (st.rho (enc v)) = true
            then enc h else st.rho (enc v)) =
          enc (if rs.owner v = h ∨ rs.owner v ∈ body then h else rs.owner v)
        rw [S.rho v]
        by_cases c1 : rs.owner v ∈ body
        · rw [if_pos ((contains_nat_iff).mpr ((hbody _).mp c1)), if_pos (Or.inr c1)]
        · by_cases c2 : rs.owner v = h
          · rw [if_pos (Or.inl c2), c2]
            have : ¬ (bodyOf (closure (G) st (enc h))).contains (enc h) = true :=
              fun e => hhb ((hbody h).mpr (contains_nat_iff.mp e))
            rw [if_neg this]
          · rw [if_neg (show ¬ (rs.owner v = h ∨ rs.owner v ∈ body) from fun e => e.elim c2 c1)]
            have : ¬ (bodyOf (closure (G) st (enc h))).contains
                (enc (rs.owner v)) = true := fun e => c1 ((hbody _).mpr (contains_nat_iff.mp e))
            rw [if_neg this]
      · show (if (bodyOf (closure (G) st (enc h))).contains (enc v) &&
            enc v != enc h then some (enc h) else st.hdr (enc v)) =
          (if v ∈ body then some h else rs.headers v).map enc
        by_cases c : v ∈ body
        · have hvh : v ≠ h := fun e => hhb (e ▸ c)
          have : ((bodyOf (closure (G) st (enc h))).contains (enc v) &&
              enc v != enc h) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, enc_inj R]
            exact ⟨contains_nat_iff.mpr ((hbody v).mp c), hvh⟩
          rw [if_pos this, if_pos c]
          rfl
        · have : ¬ ((bodyOf (closure (G) st (enc h))).contains (enc v) &&
              enc v != enc h) = true := by
            simp only [Bool.and_eq_true]
            exact fun e => c ((hbody v).mpr (contains_nat_iff.mp e.1))
          rw [if_neg this, if_neg c]
          exact S.hdr v
      · show (if enc v == enc h then
            (if !(recordsOf (closure (G) st (enc h))).isEmpty then
              LoopType.irreducible
            else if !(bodyOf (closure (G) st (enc h))).isEmpty then
              LoopType.reducible
            else if (G).edge (enc h) (enc h) then LoopType.self
            else LoopType.nonheader)
          else st.typ (enc v)) =
          tmap (if v = h then LNF.Reducible.LoopType.reducible else rs.types v)
        by_cases c : v = h
        · subst c
          rw [if_pos (by simp), if_pos rfl, hrecs, hbne]
          rfl
        · rw [if_neg (by simpa [enc_inj R] using c), if_neg c]
          exact S.typ v
      · show (if u == enc h then recordsOf (closure (G) st (enc h))
          else st.ent u) = []
        by_cases c : u = enc h
        · rw [if_pos (by simp [c]), recs]
        · rw [if_neg (by simpa using c)]
          exact S.ent u
      · show v ∈ (if h = h then body else rs.bodies h) ↔ _
        rw [if_pos rfl]
        exact hbody v
  · -- seedless stage
    have hs' : markSeedless I rs h = rs' := by simpa [collapseStep, hany] using hs
    subst hs'
    have hsn : seeds (G) st (enc h) = [] := by
      by_cases e : seeds (G) st (enc h) = []
      · exact e
      · exact absurd ((any_seeds_iff I enc G R S h registered).mpr e) hany
    have hcl : closure (G) st (enc h) = [] := by
      cases hc : closure (G) st (enc h) with
      | nil => rfl
      | cons x t =>
        exfalso
        exact fact_seeds_ne ((mem_cl x).mp (by rw [hc]; simp)) hsn
    have hbod : bodyOf (closure (G) st (enc h)) = [] := by
      rw [hcl]; rfl
    refine ⟨⟨fun v => ?_, fun v => ?_, fun v => ?_, fun u => ?_⟩, fun v => ?_⟩
    · show (if (bodyOf (closure (G) st (enc h))).contains (st.rho (enc v)) = true
          then enc h else st.rho (enc v)) = enc (rs.owner v)
      rw [hbod]
      simpa using S.rho v
    · show (if (bodyOf (closure (G) st (enc h))).contains (enc v) &&
          enc v != enc h then some (enc h) else st.hdr (enc v)) = (rs.headers v).map enc
      rw [hbod]
      simpa using S.hdr v
    · show (if enc v == enc h then
          (if !(recordsOf (closure (G) st (enc h))).isEmpty then
            LoopType.irreducible
          else if !(bodyOf (closure (G) st (enc h))).isEmpty then
            LoopType.reducible
          else if (G).edge (enc h) (enc h) then LoopType.self
          else LoopType.nonheader)
        else st.typ (enc v)) =
        tmap (if v = h then (if I.edge h h then LNF.Reducible.LoopType.self
          else LNF.Reducible.LoopType.nonheader) else rs.types v)
      by_cases c : v = h
      · subst c
        rw [if_pos (by simp), if_pos rfl, hrecs, hbod, rep_edge R]
        cases I.edge v v <;> rfl
      · rw [if_neg (by simpa [enc_inj R] using c), if_neg c]
        exact S.typ v
    · show (if u == enc h then recordsOf (closure (G) st (enc h))
        else st.ent u) = []
      by_cases c : u = enc h
      · rw [if_pos (by simp [c]), recs]
      · rw [if_neg (by simpa using c)]
        exact S.ent u
    · show v ∈ rs.bodies h ↔ _
      rw [hB, hbod]
      simp

end

end LNF.Irreducible
