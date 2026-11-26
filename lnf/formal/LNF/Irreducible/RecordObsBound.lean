module

public import LNF.Irreducible.Phase1Cost

public section

/-! L04 closure (paper claims: `irred:prop:worst`, `irred:prop:space`,
`irred:inline:record_size_definition`): the transient record observations of every update obey the
structural bound behind `R_max ≤ n·m`, so the paper's closed form holds for every run with no
`R_max` premise.

**Edge support.**  `ESup verts E ms`: every record `(e, f)` stored at a listed vertex is an edge
`f → e` of `E`.  An exact state has edge support for its own edges (`Exact.esup`).  Every write of
the update keeps edge support for `E = C.edge ∨ C'.edge`: `propagate` writes the walked edge and
copies records of a listed vertex (`ESup.propagate`); `closeAt` writes post-state edges; the group
pairs of a pop are post-state edges or stored records (`groupPairs_esup`); Phase 2, `unpropagate`,
`dropRec` and `demoteIfEmpty` only delete.

**Observation bound.**  A listed vertex with edge support stores at most `obsBound verts E` records
(`cntAt_le_obsBound`), and `obsBound verts (C.edge ∨ C'.edge) ≤ m + m'` (`obsBound_or_le`).  Every
vertex an update observes is listed: walk sources (`y`, group-pair entries, popped vertices) and
header-chain stages (header values lie in the stage order, `hdr_val_mem`).  Hence every observation
list of `IncCostI`/`DecCostI` is bounded by `m + m'` (`propObs_le`, `unpropObs_le`, `delObs3_le`).

**Structural `R_max`.**  `Rs n m m' = n·(m + m') + 1` bounds the observations, the per-vertex record
counts and both record sizes (`recSize ≤ n·m`, `prop:space`); it is positive, which settles the
zero-record and `m = 0` cases (convention: `R_max ≥ 1`).  `IncCostI.retarget`/`DecCostI.retarget`
re-annotate any instrumented run at any `R'` with `m + m' ≤ R'` (the run and its charge `k` are
unchanged: the constructors' costs do not mention `R_max`).  `inc_update_structural` /
`dec_update_structural`: instrumented runs exist, every run ends exact, and every run (annotated at
any bound) plus the Phase-1 charge of any scan list costs at most
`60·paperBound n m' (Rs n m m')` = `60·(n² + m' + (m' + R_s)·n·R_s)`, `R_s = n(m+m')+1`, i.e.
`O(n³ (m+m')²)`; no hypothesis on records, timestamps or `R_max` remains. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-! ### Edge support -/

/-- Every record `(e, f)` stored at a listed vertex is an edge `f → e` of `E`. -/
def ESup (verts : List Nat) (E : Nat → Nat → Prop) (ms : MState) : Prop :=
  ∀ k ∈ verts, ∀ e f, ms.ent k e f → E f e

open Classical in
/-- The candidate records over `verts`: pairs `(e, f)` with `f → e` in `E`. -/
noncomputable def obsBound (verts : List Nat) (E : Nat → Nat → Prop) : Nat :=
  (pairs verts).countP (fun p => decide (E p.2 p.1))

section
variable {verts : List Nat} {E : Nat → Nat → Prop}

theorem cntAt_le_obsBound {ms : MState} (h : ESup verts E ms) {v : Nat} (hv : v ∈ verts) :
    cntAt verts ms v ≤ obsBound verts E := by
  classical
  unfold cntAt obsBound
  apply List.countP_mono_left
  intro p _ m
  simp only [decide_eq_true_eq] at m ⊢
  exact h v hv p.1 p.2 m

theorem ESup.mono {E' : Nat → Nat → Prop} {ms : MState} (h : ESup verts E ms)
    (hE : ∀ a b, E a b → E' a b) : ESup verts E' ms :=
  fun k hk e f m => hE f e (h k hk e f m)

theorem ESup.markIrr {ms : MState} (h : ESup verts E ms) (k : Nat) :
    ESup verts E (markIrr ms k) := h

theorem ESup.addRecs {anc : Nat → Nat → Bool} {src ms : MState} {h v w : Nat}
    (hs : ESup verts E src) (hm : ESup verts E ms) (vv : v ∈ verts) (hw : E w v) :
    ESup verts E (addRecs anc src ms h v w) := by
  intro k hk e f m
  rcases m with m | ⟨_, ⟨rfl, rfl⟩ | ⟨m, _⟩⟩
  · exact hm k hk e f m
  · exact hw
  · exact hs v vv e f m

theorem ESup.propagate {anc : Nat → Nat → Bool} {hdr : Nat → Option Nat} {v w : Nat}
    (vv : v ∈ verts) (hw : E w v) :
    ∀ (n : Nat) (hh : Option Nat) (ms : MState), ESup verts E ms →
      ESup verts E (propagate anc hdr v w n hh ms).2 := by
  intro n
  induction n with
  | zero => intro hh ms h; simpa [LNF.Irreducible.propagate] using h
  | succ n ih =>
    intro hh ms h
    cases hh with
    | none => simpa [LNF.Irreducible.propagate] using h
    | some k =>
      by_cases a : anc k w = true
      · simpa [LNF.Irreducible.propagate, a] using h
      · by_cases b : ms.ent k v w
        · simpa [LNF.Irreducible.propagate, a, b] using h.markIrr k
        · have := ih (hdr k) _ (ESup.addRecs (anc := anc) (h := k) h (h.markIrr k) vv hw)
          simpa [LNF.Irreducible.propagate, a, b] using this

theorem ESup.dropRec {ms : MState} (h : ESup verts E ms) (k v w : Nat) :
    ESup verts E (dropRec ms k v w) :=
  fun k' hk e f m => h k' hk e f m.1

theorem ESup.demoteIfEmpty {ms : MState} (h : ESup verts E ms) (k : Nat) :
    ESup verts E (demoteIfEmpty ms k) := by
  unfold LNF.Irreducible.demoteIfEmpty
  split
  · exact h
  · exact h

theorem ESup.unpropagate {hdr : Nat → Option Nat} {v w : Nat} :
    ∀ (n : Nat) (hh : Option Nat) (ms : MState), ESup verts E ms →
      ESup verts E (unpropagate hdr v w n hh ms) := by
  intro n
  induction n with
  | zero => intro hh ms h; simpa [LNF.Irreducible.unpropagate] using h
  | succ n ih =>
    intro hh ms h
    cases hh with
    | none => simpa [LNF.Irreducible.unpropagate] using h
    | some k =>
      by_cases c : ∃ e f, ms.ent k e f
      · have := ih (hdr k) _ ((h.dropRec k v w).demoteIfEmpty k)
        simpa [LNF.Irreducible.unpropagate, c] using this
      · simpa [LNF.Irreducible.unpropagate, c] using h

theorem ESup.p2Drop {ms : MState} (h : ESup verts E ms) (All : Nat → Prop) :
    ESup verts E (p2Drop All ms) :=
  fun k hk e f m => h k hk e f m.2

theorem ESup.p2Typ {ms : MState} (h : ESup verts E ms) (G : Flow) (All : Nat → Prop) :
    ESup verts E (p2Typ G All ms) := h

theorem ESup.closeAt {C' : NConf Nat} {ms : MState} (h : ESup verts E ms)
    (hC : ∀ a b, C'.edge a b → E a b) (v : Nat) : ESup verts E (closeAt C' v ms) := by
  intro k hk e f m
  rcases m with ⟨_, m⟩ | ⟨_, _, _, ed, _⟩
  · exact h k hk e f m
  · exact hC f e ed

/-! ### Observation bounds -/

theorem propObs_le {anc : Nat → Nat → Bool} {hdr : Nat → Option Nat} {v w : Nat}
    (vv : v ∈ verts) (hw : E w v) :
    ∀ (n : Nat) (hh : Option Nat) (ms : MState), ESup verts E ms →
      ∀ r ∈ propObs verts anc hdr v w n hh ms, r ≤ obsBound verts E := by
  intro n
  induction n with
  | zero => intro hh ms _ r hr; simp [propObs] at hr
  | succ n ih =>
    intro hh ms h r hr
    cases hh with
    | none => simp [propObs] at hr
    | some k =>
      by_cases a : anc k w = true
      · simp [propObs, a] at hr
      · by_cases b : ms.ent k v w
        · simp [propObs, a, b] at hr
        · simp only [propObs, a, b, ite_false, Bool.false_eq_true, List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact cntAt_le_obsBound h vv
          · exact ih (hdr k) _ (ESup.addRecs (anc := anc) (h := k) h (h.markIrr k) vv hw) r hr

theorem unpropObs_le {hdr : Nat → Option Nat} {v w : Nat}
    (hval : ∀ k p, hdr k = some p → p ∈ verts) :
    ∀ (n : Nat) (hh : Option Nat) (ms : MState), (∀ p, hh = some p → p ∈ verts) →
      ESup verts E ms → ∀ r ∈ unpropObs verts hdr v w n hh ms, r ≤ obsBound verts E := by
  intro n
  induction n with
  | zero => intro hh ms _ _ r hr; simp [unpropObs] at hr
  | succ n ih =>
    intro hh ms hin h r hr
    cases hh with
    | none => simp [unpropObs] at hr
    | some k =>
      by_cases c : ∃ e f, ms.ent k e f
      · simp only [unpropObs, c, ite_true, List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact cntAt_le_obsBound h (hin k rfl)
        · exact ih (hdr k) _ (fun p e => hval k p e) ((h.dropRec k v w).demoteIfEmpty k) r hr
      · simp [unpropObs, c] at hr

section
variable {C' : NConf Nat} (hC : ∀ a b, C'.edge a b → E a b)
include hC

theorem groupPairs_esup {ms : MState} (h : ESup verts E ms) {v : Nat} (vv : v ∈ verts) :
    ∀ p ∈ groupPairs C' verts v ms, p.2 ∈ verts ∧ E p.1 p.2 := by
  classical
  intro p hp
  unfold groupPairs at hp
  rcases List.mem_append.mp hp with h1 | h2
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h1
    have := (List.mem_filter.mp hf).2
    simp only [decide_eq_true_eq] at this
    exact ⟨vv, hC f v this.1⟩
  · have m := List.mem_filter.mp h2
    obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp m.1
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hpe
    have := m.2
    simp only [decide_eq_true_eq] at this
    exact ⟨he, h v vv e f this.1⟩

omit hC in
theorem ESup.pairStep {hdr : Nat → Option Nat} {lf : Nat → Nat} {n h : Nat} {ms : MState}
    (hm : ESup verts E ms) {p : Nat × Nat} (pv : p.2 ∈ verts) (pe : E p.1 p.2) :
    ESup verts E (pairStep C' hdr lf n h ms p) := by
  unfold LNF.Irreducible.pairStep
  split
  · exact hm
  · exact ESup.propagate pv pe _ _ _ hm

omit hC in
theorem pairs_esup_obs (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h : Nat) :
    ∀ (L : List (Nat × Nat)) (ms : MState), ESup verts E ms →
      (∀ p ∈ L, p.2 ∈ verts ∧ E p.1 p.2) →
      ESup verts E (L.foldl (pairStep C' hdr lf n h) ms) ∧
      ∀ r ∈ pairsObs C' verts hdr lf n h L ms, r ≤ obsBound verts E
  | [], ms, hm, _ => ⟨hm, by simp [pairsObs]⟩
  | p :: L, ms, hm, hL => by
    classical
    have hp := hL p List.mem_cons_self
    have ih := pairs_esup_obs hdr lf n h L (pairStep C' hdr lf n h ms p)
      (hm.pairStep hp.1 hp.2) (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    refine ⟨by simpa using ih.1, fun r hr => ?_⟩
    simp only [pairsObs, List.mem_append] at hr
    rcases hr with hr | hr
    · unfold pairObs at hr
      split at hr
      · simp at hr
      · exact propObs_le hp.1 hp.2 _ _ _ hm r hr
    · exact ih.2 r hr

theorem popRec_esup_obs (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h v : Nat) (vv : v ∈ verts)
    (ms : MState) (hm : ESup verts E ms) :
    ESup verts E (popRec C' verts hdr lf n h v ms) ∧
      ∀ r ∈ popRecObs C' verts hdr lf n h v ms, r ≤ obsBound verts E := by
  have hc := hm.closeAt hC v
  exact pairs_esup_obs hdr lf n h _ _ hc (groupPairs_esup hC hc vv)

theorem stage_esup_obs (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h : Nat) :
    ∀ (L : List Nat) (ms : MState), (∀ v ∈ L, v ∈ verts) → ESup verts E ms →
      ESup verts E (stageRec C' verts hdr lf n h L ms) ∧
      ∀ r ∈ stageObs C' verts hdr lf n h L ms, r ≤ obsBound verts E
  | [], ms, _, hm => ⟨hm, by simp [stageObs]⟩
  | v :: L, ms, hL, hm => by
    have p := popRec_esup_obs hC hdr lf n h v (hL v List.mem_cons_self) ms hm
    have ih := stage_esup_obs hdr lf n h L _ (fun u hu => hL u (List.mem_cons_of_mem _ hu)) p.1
    refine ⟨by simpa [stageRec] using ih.1, fun r hr => ?_⟩
    simp only [stageObs, List.mem_append] at hr
    rcases hr with hr | hr
    · exact p.2 r hr
    · exact ih.2 r hr

open Classical in
theorem p3_esup_obs (All : Nat → Prop) (hdrOf : List Nat → Nat → Option Nat)
    (lfOf : List Nat → Nat → Nat → Nat) (clOf : List Nat → Nat → List Nat) (n : Nat)
    (hcl : ∀ done h, ∀ v ∈ clOf done h, v ∈ verts) :
    ∀ (done r : List Nat) (ms : MState), ESup verts E ms →
      ∀ x ∈ p3Obs C' verts All hdrOf lfOf clOf n done r ms, x ≤ obsBound verts E
  | _, [], _, _ => by simp [p3Obs]
  | done, h :: r, ms, hm => by
    have st := stage_esup_obs hC (hdrOf done) (lfOf done h) n h (clOf done h) ms (hcl done h) hm
    have hm' : ESup verts E
        (if All h then stageRec C' verts (hdrOf done) (lfOf done h) n h (clOf done h) ms else ms) := by
      split
      · exact st.1
      · exact hm
    have ih := p3_esup_obs All hdrOf lfOf clOf n hcl (done ++ [h]) r _ hm'
    intro x hx
    simp only [p3Obs, List.mem_append] at hx
    rcases hx with hx | hx
    · split at hx
      · exact st.2 x hx
      · simp at hx
    · exact ih x hx

end

end

/-! ### The update's observations -/

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}

/-- The edges of either configuration. -/
abbrev EdgeU (C C' : NConf Nat) (a b : Nat) : Prop := C.edge a b ∨ C'.edge a b

theorem Exact.esup {s : LState} (hs : Exact C verts Oc s) : ESup verts (EdgeU C C') s.ms :=
  fun k hk e f m => Or.inl ((hs.2.1 k hk e f).mp m).2.2.1

/-- Header values of the canonical collapse are listed vertices. -/
theorem hdr_val_mem (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (k p : Nat) (e : (KK C verts O).hdr k = some p) : p ∈ verts :=
  (memO p).mp ((laminarity C verts edgeIn parentIn memO sort).1 k p e).2.2

theorem popList_mem (All : Nat → Prop) (M : Nat → Option Nat) (F : Nat) :
    ∀ done h, ∀ v ∈ popList C C' verts Oc All M F done h, v ∈ verts := by
  intro done h v hv
  exact (List.mem_filter.mp hv).1

theorem delObs3_le (All : Nat → Prop) (M : Nat → Option Nat) (clOf : List Nat → Nat → List Nat)
    (n F : Nat) (ms0 : MState) (hcl : ∀ done h, ∀ v ∈ clOf done h, v ∈ verts)
    (h0 : ESup verts (EdgeU C C') ms0) :
    ∀ r ∈ delObs3 C C' verts O Oc All M clOf n F ms0, r ≤ obsBound verts (EdgeU C C') :=
  p3_esup_obs (fun _ _ ed => Or.inr ed) All _ _ clOf n hcl [] O _ ((h0.p2Typ _ All).p2Drop All)

open Classical in
theorem pairs_countP_swap (g : Nat → Nat → Prop) (verts : List Nat) :
    (pairs verts).countP (fun p => decide (g p.2 p.1)) =
      (pairs verts).countP (fun p => decide (g p.1 p.2)) := by
  have swap := sum_countP_swap (fun a b => g b a) verts verts
  unfold pairs
  rw [List.countP_flatMap, List.countP_flatMap]
  simp only [Function.comp_def, List.countP_map]
  exact swap

open Classical in
/-- `obsBound` of the union of both edge relations is at most `m + m'`. -/
theorem obsBound_or_le (C C' : NConf Nat) (verts : List Nat) :
    obsBound verts (EdgeU C C') ≤ edgeCount C verts + edgeCount C' verts := by
  unfold obsBound
  rw [pairs_countP_swap (EdgeU C C') verts]
  unfold edgeCount
  have : ∀ (L : List (Nat × Nat)) (p q t : Nat × Nat → Bool),
      (∀ z, p z = true → q z = true ∨ t z = true) → L.countP p ≤ L.countP q + L.countP t := by
    intro L p q t ht
    induction L with
    | nil => simp
    | cons z L ih =>
      simp only [List.countP_cons]
      have hz := ht z
      cases hp : p z <;> cases hq : q z <;> cases h3 : t z <;> simp_all <;> omega
  refine this _ _ _ _ (fun z hz => ?_)
  simp only [decide_eq_true_eq, EdgeU] at hz ⊢
  exact hz

/-! ### Structural `R_max` and re-annotation of the runs -/

/-- The structural record bound `n·(m + m') + 1` (positive: the zero-record and `m = 0` cases). -/
@[expose] def Rs (n m m' : Nat) : Nat := n * (m + m') + 1

theorem rs_pos (n m m' : Nat) : 1 ≤ Rs n m m' := by unfold Rs; omega

theorem rs_ge (n m m' : Nat) (hn : 1 ≤ n) : m + m' ≤ Rs n m m' := by
  unfold Rs
  have := Nat.le_mul_of_pos_left (m + m') hn
  omega

/-- Both record sizes are within `Rs` (`prop:space`: `R ≤ n·m`). -/
theorem recSize_pre_le_rs (D : P3Set C C' verts O Oc) :
    recSize (KK C verts Oc) verts Oc ≤
      Rs verts.length (edgeCount C verts) (edgeCount C' verts) := by
  have a := recSize_le D.edgeIn' D.parentIn' D.memOc D.sortc
  have b : Oc.length ≤ verts.length :=
    nodup_length_le Oc verts (D.sortc.imp (fun {a b} lt e => by subst e; exact Nat.lt_irrefl _ lt))
      (fun v hv => (D.memOc v).mp hv)
  have c := Nat.mul_le_mul_right (edgeCount C verts) b
  have d : verts.length * edgeCount C verts ≤
      verts.length * (edgeCount C verts + edgeCount C' verts) :=
    Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  unfold Rs
  omega

theorem recSize_post_le_rs (D : P3Set C C' verts O Oc) (vnd : verts.Nodup) :
    recSize (KK C' verts O) verts O ≤
      Rs verts.length (edgeCount C verts) (edgeCount C' verts) := by
  have a := recSize_le D.edgeIn D.parentIn D.memO D.sort
  have c := Nat.mul_le_mul_right (edgeCount C' verts) (order_length D vnd)
  have d : verts.length * edgeCount C' verts ≤
      verts.length * (edgeCount C verts + edgeCount C' verts) :=
    Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  unfold Rs
  omega

/-- **Every instrumented insertion run is a run annotated at any `R' ≥ m + m'`.**  The observation
and record-count premises are discharged by edge support; the state and charge are unchanged. -/
theorem IncCostI.retarget (D : P3Set C C' verts O Oc) (B : IncBackend C C' x y)
    (yv : y ∈ verts) {P W Rmax R' : Nat} (hR : edgeCount C verts + edgeCount C' verts ≤ R')
    {s s' : LState} {k : Nat} (hs : Exact C verts Oc s)
    (r : IncCostI C C' verts O Oc x y P W Rmax s s' k) :
    IncCostI C C' verts O Oc x y P W R' s s' k := by
  have ob := obsBound_or_le C C' verts
  have h0 := Exact.esup (C' := C') hs
  cases r with
  | self e => exact IncCostI.self e
  | fwd n hj a xy hn nP _ =>
    refine IncCostI.fwd n hj a xy hn nP (fun r hr => ?_)
    have := propObs_le yv (Or.inr ((B.edge' x y).mpr (Or.inr ⟨rfl, rfl⟩))) _ _ _ h0 r hr
    omega
  | nontree nu fuel n ks cl hj na hnu hn nuP fP nP _ _ hrun =>
    have sortc' : Oc.Pairwise (fun a b => C'.jungle.pre (some b) < C'.jungle.pre (some a)) := by
      rw [hj]; exact D.sortc
    refine IncCostI.nontree nu fuel n ks cl hj na hnu hn nuP fP nP (fun v hv => ?_) (fun v hv => ?_)
      hrun
    · have := recCount_le D.edgeIn' D.parentIn' D.memOc D.sortc ((D.memOc v).mpr hv)
      omega
    · have := recCount_le D.edgeIn D.parentIn D.memOc sortc' ((D.memOc v).mpr hv)
      omega
  | @tree l M c F n lw U rc hl hF hn hlw lwnd lwv FP nP _ =>
    refine IncCostI.tree F n lw U rc hl hF hn hlw lwnd lwv FP nP (fun r hr => ?_)
    have := delObs3_le _ M _ n F s.ms (popList_mem _ M F) h0 r hr
    omega

/-- **Every instrumented deletion run is a run annotated at any `R' ≥ m + m'`.** -/
theorem DecCostI.retarget {top : Option Nat} (D : P3Set C C' verts O Oc)
    {P W Rmax R' : Nat} (hR : edgeCount C verts + edgeCount C' verts ≤ R')
    {s s' : LState} {k : Nat} (hs : Exact C verts Oc s)
    (r : DecCostI C C' verts O Oc x y top P W Rmax s s' k) :
    DecCostI C C' verts O Oc x y top P W R' s s' k := by
  have ob := obsBound_or_le C C' verts
  have h0 := Exact.esup (C' := C') hs
  have hval := hdr_val_mem D.edgeIn' D.parentIn' D.memOc D.sortc
  cases r with
  | self e => exact DecCostI.self e
  | fwd n nt a xy hn nP _ =>
    refine DecCostI.fwd n nt a xy hn nP (fun r hr => ?_)
    rw [hs.1] at hr
    have := unpropObs_le (E := EdgeU C C') hval _ _ _ (fun p e => hval y p e) h0 r hr
    omega
  | @nontree l M c F n nu H wl0 fuel nt na rc hl hF hn hnu hH hx hwl hfuel wnd FP nP nuP _ =>
    refine DecCostI.nontree F n nu H wl0 fuel nt na rc hl hF hn hnu hH hx hwl hfuel wnd FP nP nuP
      (fun r hr => ?_)
    rcases List.mem_append.mp hr with hr | hr
    · have := unpropObs_le (E := EdgeU C C') hval _ _ _ (fun p e => hval y p e) h0 r hr
      omega
    · have := delObs3_le _ M _ n F _ (popList_mem _ M F) (ESup.unpropagate _ _ _ h0) r hr
      omega
  | @tree l M c F n wl0 fuel t rc hl hF hn hseed hwl hfuel wnd FP nP _ =>
    refine DecCostI.tree F n wl0 fuel t rc hl hF hn hseed hwl hfuel wnd FP nP (fun r hr => ?_)
    have := delObs3_le _ M _ n F s.ms (popList_mem _ M F) h0 r hr
    omega

/-- The closed form at the structural bound is cubic in `n + 1` and quadratic in `m + m' + 1`. -/
theorem paperBound_rs_le (n m m' : Nat) :
    paperBound n m' (Rs n m m') ≤ 4 * ((n + 1) * (n + 1) * (n + 1) * ((m + m' + 1) * (m + m' + 1))) := by
  unfold paperBound
  generalize hM : m + m' = M
  have hm' : m' ≤ M := by omega
  generalize hN : n + 1 = N
  have nN : n ≤ N := by omega
  have N1 : 1 ≤ N := by omega
  have Q1 : 1 ≤ M + 1 := by omega
  have hR : Rs n m m' ≤ N * (M + 1) := by
    unfold Rs
    rw [hM, ← hN, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  have hQ : M + 1 ≤ N * (M + 1) := Nat.le_mul_of_pos_left _ N1
  have hA : m' + Rs n m m' ≤ 2 * (N * (M + 1)) := by omega
  have t3 : (m' + Rs n m m') * n * Rs n m m' ≤ 2 * (N * (M + 1)) * N * (N * (M + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul hA nN) hR
  have e3 : 2 * (N * (M + 1)) * N * (N * (M + 1)) = 2 * (N * N * N * ((M + 1) * (M + 1))) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have big1 : N * N ≤ N * N * N * ((M + 1) * (M + 1)) := by
    have a : N * N ≤ N * N * N := Nat.le_mul_of_pos_right _ N1
    have b : N * N * N ≤ N * N * N * ((M + 1) * (M + 1)) :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos Q1 Q1)
    omega
  have big2 : M + 1 ≤ N * N * N * ((M + 1) * (M + 1)) := by
    have a : M + 1 ≤ (M + 1) * (M + 1) := Nat.le_mul_of_pos_right _ Q1
    have b : (M + 1) * (M + 1) ≤ N * N * N * ((M + 1) * (M + 1)) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos N1 N1) N1)
    omega
  have nn : n * n ≤ N * N := Nat.mul_le_mul nN nN
  omega

/-- **Insertion: the paper's closed form for every update, unconditionally** (`irred:prop:worst`
with `R_max` the structural bound `n(m + m') + 1 ≥ 1`, `prop:space`).  Instrumented runs exist;
every run, annotated at any bound, ends exact, and its charge plus the Phase-1 work of any scan
list is at most `60·paperBound n m' R_s`, hence at most `240 (n+1)³ (m+m'+1)²`.  No hypothesis on
records, timestamps or `R_max`. -/
theorem inc_update_structural (D : P3Set C C' verts O Oc) (B : IncBackend C C' x y)
    (nex : ¬ C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup)
    (s : LState) (hs : Exact C verts Oc s) :
    (∃ s' k, IncCostI C C' verts O Oc x y verts.length 0
      (Rs verts.length (edgeCount C verts) (edgeCount C' verts)) s s' k) ∧
    ∀ Rmax s' k, IncCostI C C' verts O Oc x y verts.length 0 Rmax s s' k →
      Exact C' verts O s' ∧
      ∀ (J : NJungle Nat) (scan : List Nat), scan.Nodup → (∀ v ∈ scan, v ∈ verts) →
        k + phase1Run (KK C verts Oc) J verts scan ≤
          60 * paperBound verts.length (edgeCount C' verts)
            (Rs verts.length (edgeCount C verts) (edgeCount C' verts)) ∧
        k + phase1Run (KK C verts Oc) J verts scan ≤
          240 * ((verts.length + 1) * (verts.length + 1) * (verts.length + 1) *
            ((edgeCount C verts + edgeCount C' verts + 1) *
              (edgeCount C verts + edgeCount C' verts + 1))) := by
  have hn : 1 ≤ verts.length := List.length_pos_of_mem xv
  have hR := rs_ge verts.length (edgeCount C verts) (edgeCount C' verts) hn
  have main := inc_correct_costedI D B nex xv yv vnd verts.length 0
    (fun _ hw => prk_lt_length _ _ hw) (fun _ hw => prk_lt_length _ _ hw) s hs
  refine ⟨?_, fun Rmax s' k r => ⟨(main.2 Rmax s' k r).1, fun J scan snd sv => ?_⟩⟩
  · obtain ⟨R0, s', k, r⟩ := main.1
    exact ⟨s', k, r.retarget D B yv hR hs⟩
  · have a := inc_paper_bound_n D B nex xv yv vnd _ s hs (r.retarget D B yv hR hs) J scan snd sv
      hn (rs_pos _ _ _) (recSize_post_le_rs D vnd) (recSize_pre_le_rs D)
    have b := paperBound_rs_le verts.length (edgeCount C verts) (edgeCount C' verts)
    omega

/-- **Deletion: the paper's closed form for every update, unconditionally** (as
`inc_update_structural`; `childIn` is the carrier-closure hypothesis of the existence part). -/
theorem dec_update_structural {top : Option Nat} (D : P3Set C C' verts O Oc)
    (B : DecBackend C C' x y top) (ex : C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts)
    (childIn : ∀ u p, C.jungle.parent u = some p → p ∈ verts → u ∈ verts) (vnd : verts.Nodup)
    (s : LState) (hs : Exact C verts Oc s) :
    (∃ s' k, DecCostI C C' verts O Oc x y top verts.length 0
      (Rs verts.length (edgeCount C verts) (edgeCount C' verts)) s s' k) ∧
    ∀ Rmax s' k, DecCostI C C' verts O Oc x y top verts.length 0 Rmax s s' k →
      Exact C' verts O s' ∧
      ∀ (J : NJungle Nat) (scan : List Nat), scan.Nodup → (∀ v ∈ scan, v ∈ verts) →
        k + phase1Run (KK C verts Oc) J verts scan ≤
          60 * paperBound verts.length (edgeCount C' verts)
            (Rs verts.length (edgeCount C verts) (edgeCount C' verts)) ∧
        k + phase1Run (KK C verts Oc) J verts scan ≤
          240 * ((verts.length + 1) * (verts.length + 1) * (verts.length + 1) *
            ((edgeCount C verts + edgeCount C' verts + 1) *
              (edgeCount C verts + edgeCount C' verts + 1))) := by
  have hn : 1 ≤ verts.length := List.length_pos_of_mem xv
  have hR := rs_ge verts.length (edgeCount C verts) (edgeCount C' verts) hn
  have main := dec_correct_costedI D B ex xv yv childIn vnd verts.length 0
    (fun _ hw => prk_lt_length _ _ hw) (fun _ hw => prk_lt_length _ _ hw) s hs
  refine ⟨?_, fun Rmax s' k r => ⟨(main.2 Rmax s' k r).1, fun J scan snd sv => ?_⟩⟩
  · obtain ⟨R0, s', k, r⟩ := main.1
    exact ⟨s', k, r.retarget D hR hs⟩
  · have a := dec_paper_bound_n D B ex xv yv vnd _ s hs (r.retarget D hR hs) J scan snd sv
      hn (rs_pos _ _ _) (recSize_post_le_rs D vnd) (recSize_pre_le_rs D)
    have b := paperBound_rs_le verts.length (edgeCount C verts) (edgeCount C' verts)
    omega

end

end LNF.Irreducible
