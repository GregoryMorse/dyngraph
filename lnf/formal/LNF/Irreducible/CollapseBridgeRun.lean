module

public import LNF.Irreducible.CollapseBridgeStage

public section

/-! L09, the whole construction (`irred:def:collapse` reducible specialization).

`collapse_bridge`: for a reducible collapse input over a finite vertex type, the reducible
construction `LNF.Reducible.collapse` returns `none` exactly when the irreducible marking collapse of
the bridged flow types some vertex `IRREDUCIBLE`; otherwise the two constructions agree pointwise:
representatives, immediate headers, loop types (no vertex `IRREDUCIBLE`, no re-entry record), and the
stage bodies. -/

set_option autoImplicit false

namespace LNF.Irreducible

open LNF
open LNF.Reducible (CollapseInputs CollapseState collapseStep collapseStages reversePreorder
  captureBody markSeedless collectValidate)

universe u
variable {V : Type u} [DecidableEq V]

/-- What the reducible construction state satisfies after the vertices `P` were processed: every
representative is itself or a processed vertex and an ancestor, and unprocessed stages have no body. -/
def RunInv (I : CollapseInputs V) (P : List V) (rs : CollapseState V) : Prop :=
  (∀ v, (rs.owner v = v ∨ rs.owner v ∈ P) ∧ intervalAncestor I.jungle (rs.owner v) v) ∧
  (∀ x, x ∉ P → rs.bodies x = [])

theorem runInv_init (I : CollapseInputs V) :
    RunInv I [] (LNF.Reducible.initialState : CollapseState V) := by
  refine ⟨fun v => ⟨Or.inl rfl, Nat.le_refl _, Nat.le_refl _⟩, fun _ _ => rfl⟩

theorem interval_trans {J : Jungle V} {a b c : V} (ab : intervalAncestor J a b)
    (bc : intervalAncestor J b c) : intervalAncestor J a c :=
  ⟨Nat.le_trans ab.1 bc.1, Nat.le_trans bc.2 ab.2⟩

/-- The stage facts of the construction at `h`, from the invariant. -/
theorem stage_facts (I : CollapseInputs V) {P : List V} {rs : CollapseState V} (inv : RunInv I P rs)
    {h : V} (hP : h ∉ P) (lt : ∀ p ∈ P, I.jungle.pre (some h) < I.jungle.pre (some p)) :
    (∀ v, rs.owner v = h → v = h) ∧
    (∀ v, intervalAncestor I.jungle h v → intervalAncestor I.jungle h (rs.owner v)) ∧
    rs.bodies h = [] := by
  refine ⟨fun v e => ?_, fun v hv => ?_, inv.2 h hP⟩
  · rcases (inv.1 v).1 with e' | e'
    · rw [← e', e]
    · rw [e] at e'; exact absurd e' hP
  · rcases (inv.1 v).1 with e' | e'
    · rw [e']; exact hv
    · have hpv := (inv.1 v).2
      have lp := lt _ e'
      have valid := I.jungle.interval_valid (some v)
      rcases I.jungle.interval_laminar (some h) (some (rs.owner v)) with c | c | c | c
      · exact c
      · exact absurd c.1 (Nat.not_le.mpr lp)
      · exfalso; have := hv.2; have := hpv.1; omega
      · exfalso; have := hv.1; have := hpv.2; omega

theorem runInv_step (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices) {P : List V}
    {rs rs' : CollapseState V} {h : V} (inv : RunInv I P rs) (hP : h ∉ P)
    (hs : collapseStep I rs h = some rs') : RunInv I (P ++ [h]) rs' := by
  by_cases hany : I.vertices.any (LNF.Reducible.staticSeeds I rs h) = true
  · cases hcv : collectValidate (LNF.Reducible.staticCollection I rs h) with
    | none => simp [collapseStep, hany, hcv] at hs
    | some body =>
      have hs' : captureBody rs h body = rs' := by simpa [collapseStep, hany, hcv] using hs
      subst hs'
      have hallow : ∀ k, k ∈ body → intervalAncestor I.jungle h k := fun k hk =>
        of_decide_eq_true (show decide (intervalAncestor I.jungle h k) = true from
          LNF.Reducible.collected_body_allowed (LNF.Reducible.staticCollection I rs h) registered
            hcv hk)
      refine ⟨fun v => ?_, fun x hx => ?_⟩
      · show ((if rs.owner v = h ∨ rs.owner v ∈ body then h else rs.owner v) = v ∨
            (if rs.owner v = h ∨ rs.owner v ∈ body then h else rs.owner v) ∈ P ++ [h]) ∧
          intervalAncestor I.jungle
            (if rs.owner v = h ∨ rs.owner v ∈ body then h else rs.owner v) v
        by_cases c : rs.owner v = h ∨ rs.owner v ∈ body
        · rw [if_pos c]
          refine ⟨Or.inr (List.mem_append_right _ (List.mem_singleton_self h)), ?_⟩
          rcases c with c | c
          · have := (inv.1 v).2
            rwa [c] at this
          · exact interval_trans (hallow _ c) (inv.1 v).2
        · rw [if_neg c]
          refine ⟨?_, (inv.1 v).2⟩
          rcases (inv.1 v).1 with e | e
          · exact Or.inl e
          · exact Or.inr (List.mem_append_left _ e)
      · have hx' : x ≠ h ∧ x ∉ P := by
          refine ⟨fun e => hx (by rw [e]; exact List.mem_append_right _ (List.mem_singleton_self h)), fun e =>
            hx (List.mem_append_left _ e)⟩
        show (if x = h then body else rs.bodies x) = []
        rw [if_neg hx'.1]
        exact inv.2 x hx'.2
  · have hs' : markSeedless I rs h = rs' := by simpa [collapseStep, hany] using hs
    subst hs'
    refine ⟨fun v => ⟨?_, (inv.1 v).2⟩, fun x hx => inv.2 x (fun e => hx (List.mem_append_left _ e))⟩
    rcases (inv.1 v).1 with e | e
    · exact Or.inl e
    · exact Or.inr (List.mem_append_left _ e)

theorem step_bodies_frame (I : CollapseInputs V) {rs rs' : CollapseState V} {h x : V}
    (hs : collapseStep I rs h = some rs') (hx : x ≠ h) : rs'.bodies x = rs.bodies x := by
  by_cases hany : I.vertices.any (LNF.Reducible.staticSeeds I rs h) = true
  · cases hcv : collectValidate (LNF.Reducible.staticCollection I rs h) with
    | none => simp [collapseStep, hany, hcv] at hs
    | some body =>
      have hs' : captureBody rs h body = rs' := by simpa [collapseStep, hany, hcv] using hs
      subst hs'
      show (if x = h then body else rs.bodies x) = _
      rw [if_neg hx]
  · have hs' : markSeedless I rs h = rs' := by simpa [collapseStep, hany] using hs
    subst hs'
    rfl

theorem stages_bodies_frame (I : CollapseInputs V) :
    ∀ (L : List V) (rs rs' : CollapseState V), collapseStages I L rs = some rs' →
      ∀ x, x ∉ L → rs'.bodies x = rs.bodies x := by
  intro L
  induction L with
  | nil => intro rs rs' hs x _; simp [collapseStages] at hs; rw [← hs]
  | cons h t ih =>
    intro rs rs' hs x hx
    cases hc : collapseStep I rs h with
    | none => simp [collapseStages, hc] at hs
    | some rs1 =>
      have e : collapseStages I t rs1 = some rs' := by simpa [collapseStages, hc] using hs
      rw [ih rs1 rs' e x (fun m => hx (List.mem_cons_of_mem _ m)),
        step_bodies_frame I hc (fun e => hx (e ▸ List.mem_cons_self))]

theorem reversePreorder_strict (I : CollapseInputs V) (nodup : I.vertices.Nodup) :
    (reversePreorder I).Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)) := by
  have perm : (reversePreorder I).Perm I.vertices := List.mergeSort_perm _ _
  have nd : (reversePreorder I).Pairwise (· ≠ ·) := perm.nodup_iff.mpr nodup
  refine (List.Pairwise.and (LNF.Reducible.reversePreorder_order I) nd).imp ?_
  rintro a b ⟨le, ne⟩
  refine Nat.lt_of_le_of_ne le (fun e => ne ?_)
  have := I.jungle.pre_injective _ _ e
  exact (Option.some.inj this).symm

theorem foldl_typ_frame (G : Flow) (a : Nat) :
    ∀ (l : List Nat) (st : CState), (∀ x ∈ l, x ≠ a) → (l.foldl (step G) st).typ a = st.typ a := by
  intro l
  induction l with
  | nil => intro st _; rfl
  | cons x t ih =>
    intro st h
    rw [List.foldl_cons, ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    exact (step_frame G st x a (fun e => h x List.mem_cons_self e.symm)).1

theorem run_sim (I : CollapseInputs V) (enc : V → Nat) (G : Flow)
    (R : FlowRep I enc G) (registered : ∀ v, v ∈ I.vertices) :
    ∀ (L P : List V) (st : CState) (rs : CollapseState V), Sim enc st rs → RunInv I P rs →
      (P ++ L).Pairwise (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)) →
      (collapseStages I L rs = none →
        ∃ h ∈ L, ((L.map enc).foldl (step (G)) st).typ (enc h) = .irreducible) ∧
      (∀ rs', collapseStages I L rs = some rs' →
        Sim enc ((L.map enc).foldl (step (G)) st) rs' ∧
        ∀ (A : List V) (h : V) (B : List V), L = A ++ h :: B → ∀ v,
          v ∈ rs'.bodies h ↔
            enc v ∈ bodyOf (closure (G)
              ((A.map enc).foldl (step (G)) st) (enc h))) := by
  intro L
  induction L with
  | nil =>
    intro P st rs S inv pw
    refine ⟨fun hn => by simp [collapseStages] at hn, fun rs' hs => ?_⟩
    have : rs = rs' := by simpa [collapseStages] using hs
    subst this
    exact ⟨S, fun A h B e => by simp at e⟩
  | cons h t ih =>
    intro P st rs S inv pw
    have pw' := List.pairwise_append.mp pw
    have hlt : ∀ p ∈ P, I.jungle.pre (some h) < I.jungle.pre (some p) :=
      fun p hp => pw'.2.2 p hp h List.mem_cons_self
    have hP : h ∉ P := fun hm => by have := hlt h hm; omega
    have hht : ∀ x ∈ t, x ≠ h := fun x hx e => by
      have := (List.pairwise_cons.mp pw'.2.1).1 x hx
      rw [e] at this; omega
    have pwt : ((P ++ [h]) ++ t).Pairwise
        (fun a b => I.jungle.pre (some b) < I.jungle.pre (some a)) := by
      simpa using pw
    obtain ⟨hF1, hF2, hB⟩ := stage_facts I inv hP hlt
    cases hc : collapseStep I rs h with
    | none =>
      refine ⟨fun _ => ?_, fun rs' hs => by simp [collapseStages, hc] at hs⟩
      refine ⟨h, List.mem_cons_self, ?_⟩
      obtain ⟨w, u, hr⟩ := (stage_none_iff I enc G R S h registered hF2).mp hc
      have wf := sim_wf R registered S
      have mem_cl : ∀ x, x ∈ closure (G) st (enc h) ↔
          Fact (G) st (enc h) x := closureIter_fuel_exact (h := enc h) wf
      have hne : recordsOf (closure (G) st (enc h)) ≠ [] := fun e => by
        have := (mem_recordsOf (items := closure (G) st (enc h)) (w := w)
          (u := u)).mpr ((mem_cl _).mpr hr)
        rw [e] at this; cases this
      have hirr := (step_typ_irreducible_iff (G) st (enc h)).mpr hne
      show ((t.map enc).foldl (step (G)) (step (G) st (enc h))).typ
        (enc h) = _
      rw [foldl_typ_frame _ _ _ _ (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact fun e => hht y hy ((enc_inj R).mp e))]
      exact hirr
    | some rs1 =>
      obtain ⟨S1, hb1⟩ := stage_sim I enc G R S h registered hF1 hF2 hB hc
      have inv1 := runInv_step I registered inv hP hc
      obtain ⟨ihn, ihs⟩ := ih (P ++ [h]) _ rs1 S1 inv1 pwt
      have e : collapseStages I t rs1 = collapseStages I (h :: t) rs := by
        simp [collapseStages, hc]
      refine ⟨fun hn => ?_, fun rs' hs => ?_⟩
      · obtain ⟨h', hh', ht⟩ := ihn (e.trans hn)
        exact ⟨h', List.mem_cons_of_mem _ hh', ht⟩
      · obtain ⟨S', hb'⟩ := ihs rs' (e.trans hs)
        refine ⟨S', fun A h' B eq v => ?_⟩
        cases A with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at eq
          obtain ⟨rfl, rfl⟩ := eq
          have fr := stages_bodies_frame I t rs1 rs' (e.trans hs) h (fun m => hht h m rfl)
          rw [fr]
          exact hb1 v
        | cons a A' =>
          simp only [List.cons_append, List.cons.injEq] at eq
          obtain ⟨rfl, eq'⟩ := eq
          exact hb' A' h' B eq' v

/-- **The reducible specialization of the marking collapse (`def:collapse`).**  Over a finite vertex
type, the reducible paper's collapse of `I` fails exactly when the irreducible marking collapse of the
bridged flow (in reverse preorder) types some vertex `IRREDUCIBLE`; when it succeeds, the two agree
pointwise on representatives, immediate headers and loop types, no re-entry record exists, and each
stage body is the irreducible stage's body. -/
theorem collapse_bridge (I : CollapseInputs V) (enc : V → Nat) (G : Flow)
    (R : FlowRep I enc G) (registered : ∀ v, v ∈ I.vertices) (nodup : I.vertices.Nodup) :
    (LNF.Reducible.collapse I = none ↔ ∃ v ∈ I.vertices,
        (collapse (G) ((reversePreorder I).map enc)).typ (enc v) = .irreducible) ∧
    (∀ rs, LNF.Reducible.collapse I = some rs →
      (∀ v, (collapse (G) ((reversePreorder I).map enc)).rho (enc v) =
        enc (rs.owner v)) ∧
      (∀ v, (collapse (G) ((reversePreorder I).map enc)).hdr (enc v) =
        (rs.headers v).map enc) ∧
      (∀ v, (collapse (G) ((reversePreorder I).map enc)).typ (enc v) =
        tmap (rs.types v)) ∧
      (∀ u, (collapse (G) ((reversePreorder I).map enc)).ent u = []) ∧
      (∀ (A : List V) (h : V) (B : List V), reversePreorder I = A ++ h :: B → ∀ v,
        v ∈ rs.bodies h ↔
          enc v ∈ bodyOf (closure (G)
            ((A.map enc).foldl (step (G)) CState.init) (enc h)))) := by
  have main := run_sim I enc G R registered (reversePreorder I) [] CState.init
    LNF.Reducible.initialState (sim_init enc) (runInv_init I)
    (by simpa using reversePreorder_strict I nodup)
  refine ⟨⟨fun hn => ?_, fun ⟨v, _, hv⟩ => ?_⟩, fun rs hc => ?_⟩
  · obtain ⟨h, hh, ht⟩ := main.1 hn
    exact ⟨h, registered h, ht⟩
  · cases hc : LNF.Reducible.collapse I with
    | none => rfl
    | some rs =>
      exfalso
      obtain ⟨S, _⟩ := main.2 rs hc
      have := S.typ v
      have hv' : ((reversePreorder I).map enc |>.foldl (step (G)) CState.init).typ
          (enc v) = .irreducible := hv
      rw [hv'] at this
      cases hrs : rs.types v <;> simp [tmap, hrs] at this
  · obtain ⟨S, hb⟩ := main.2 rs hc
    exact ⟨S.rho, S.hdr, S.typ, S.ent, hb⟩

end LNF.Irreducible
