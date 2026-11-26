module

public import LNF.Irreducible.DispatchCost

public section

/-! The cost of the Phase-3 record rebuild (`irred:prop:worst`, the `(m+R)·n·R` term of a deletion
or tree-edge update).

Phase 3 visits the stages in the order `O`; at a candidate stage `h` each claimed vertex `v` is
popped once: its dictionary is rewritten to the closed form (`closeAt`, charged one unit per scanned
pair) and each scanned pair of its group whose lifted source leaves `T(h)` runs one propagation walk
(`propCost`, at most `n` stages of `scan` examinations).  `p3Cost` charges exactly that, plus one unit
per stage and per pop and one climb of `lift` steps per scanned pair (the lift of its source).

Charging is single-visit.  Claim lists of distinct stages are disjoint (a claimed vertex has the stage
as its post-state header), so every vertex is popped at most once; after its pop no later step
shrinks its dictionary (other pops rewrite only their own dictionaries, walks only add records), so
the entries scanned at its pop are at most its entries in the final state, which is the post-state
collapse.  The scanned pairs of a pop therefore number at most its in-degree plus its record count,
and the whole phase costs at most `|O| + n + (m + R)·(1 + F + n·scan)`, `F` the fuel of the
source lifts. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The dictionary of one vertex only grows. -/
def VLe (v : Nat) (a b : MState) : Prop := ∀ e f, a.ent v e f → b.ent v e f

theorem VLe.refl (v : Nat) (a : MState) : VLe v a a := fun _ _ m => m

theorem VLe.trans {v : Nat} {a b c : MState} (x : VLe v a b) (y : VLe v b c) : VLe v a c :=
  fun e f m => y e f (x e f m)

theorem MLe.vle {a b : MState} (le : MLe a b) (v : Nat) : VLe v a b := fun e f m => le.1 v e f m

section
variable (C' : NConf Nat) (verts : List Nat)

open Classical in
/-- The cost of one scanned pair: nothing when the lifted source lies inside `T(h)`, otherwise the
propagation walk. -/
@[expose] noncomputable def pairCost (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h scan : Nat) (ms : MState)
    (p : Nat × Nat) : Nat :=
  if C'.jungle.Anc h (lf p.1) then 0 else propCost (ancB C') hdr p.2 p.1 scan n (some h) ms

/-- The cost of the scanned pairs of one pop, in order. -/
@[expose] noncomputable def pairsCost (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h scan : Nat) :
    List (Nat × Nat) → MState → Nat
  | [], _ => 0
  | p :: L, ms => pairCost C' hdr lf n h scan ms p +
      pairsCost hdr lf n h scan L (pairStep C' hdr lf n h ms p)

/-- The cost of one pop: one unit, one per scanned pair for the closed-form rewrite and `lift` for
its source's climb, and the pairs' walks. -/
@[expose] noncomputable def popRecCost (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h scan lift v : Nat)
    (ms : MState) : Nat :=
  1 + (groupPairs C' verts v (closeAt C' v ms)).length * (1 + lift) +
    pairsCost C' hdr lf n h scan (groupPairs C' verts v (closeAt C' v ms)) (closeAt C' v ms)

/-- The cost of the pops of one stage. -/
@[expose] noncomputable def stageCost (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h scan lift : Nat) :
    List Nat → MState → Nat
  | [], _ => 0
  | v :: L, ms => popRecCost C' verts hdr lf n h scan lift v ms +
      stageCost hdr lf n h scan lift L (popRec C' verts hdr lf n h v ms)

open Classical in
/-- The cost of Phase 3 over the stage order: one unit per stage, and a candidate stage's pops. -/
@[expose] noncomputable def p3Cost (All : Nat → Prop) (hdrOf : List Nat → Nat → Option Nat)
    (lfOf : List Nat → Nat → Nat → Nat) (clOf : List Nat → Nat → List Nat) (n scan lift : Nat) :
    List Nat → List Nat → MState → Nat
  | _, [], _ => 0
  | done, h :: r, ms =>
    1 + (if All h then stageCost C' verts (hdrOf done) (lfOf done h) n h scan lift (clOf done h) ms
      else 0) +
      p3Cost All hdrOf lfOf clOf n scan lift (done ++ [h]) r
        (if All h then stageRec C' verts (hdrOf done) (lfOf done h) n h (clOf done h) ms else ms)

open Classical in
/-- The vertices Phase 3 pops, stage after stage. -/
noncomputable def p3Claims (All : Nat → Prop) (clOf : List Nat → Nat → List Nat) :
    List Nat → List Nat → List Nat
  | _, [] => []
  | done, h :: r => (if All h then clOf done h else []) ++ p3Claims All clOf (done ++ [h]) r

/-! ### Monotonicity -/

theorem pairStep_le (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h : Nat) (ms : MState)
    (p : Nat × Nat) : MLe ms (pairStep C' hdr lf n h ms p) := by
  classical
  unfold pairStep
  by_cases a : C'.jungle.Anc h (lf p.1)
  · rw [if_pos a]; exact MLe.refl _
  · rw [if_neg a]
    exact propagate_le (ancB C') ⟨fun v => v, hdr, fun _ => .nonheader, fun _ => []⟩ p.2 p.1 n
      (some h) ms

theorem pairs_le (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h : Nat) :
    ∀ (L : List (Nat × Nat)) (ms : MState), MLe ms (L.foldl (pairStep C' hdr lf n h) ms)
  | [], ms => MLe.refl _
  | p :: L, ms => (pairStep_le C' hdr lf n h ms p).trans (pairs_le hdr lf n h L _)

theorem closeAt_frame {v u : Nat} (ms : MState) (ne : u ≠ v) (e f : Nat) :
    (closeAt C' v ms).ent u e f ↔ ms.ent u e f := by
  unfold closeAt
  simp only
  constructor
  · rintro (⟨_, m⟩ | ⟨e', _⟩)
    · exact m
    · exact absurd e' ne
  · exact fun m => Or.inl ⟨ne, m⟩

/-- A pop leaves the dictionary of every other vertex growing. -/
theorem popRec_vle (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h v u : Nat) (ms : MState)
    (ne : u ≠ v) : VLe u ms (popRec C' verts hdr lf n h v ms) := by
  have c : VLe u ms (closeAt C' v ms) := fun e f m => (closeAt_frame C' ms ne e f).mpr m
  exact c.trans ((pairs_le C' hdr lf n h _ _).vle u)

/-- A pop leaves its own rewritten dictionary growing. -/
theorem closeAt_popRec_vle (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h v : Nat) (ms : MState) :
    VLe v (closeAt C' v ms) (popRec C' verts hdr lf n h v ms) :=
  (pairs_le C' hdr lf n h _ _).vle v

theorem stageRec_vle (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h u : Nat) :
    ∀ (L : List Nat) (ms : MState), u ∉ L → VLe u ms (stageRec C' verts hdr lf n h L ms)
  | [], ms, _ => VLe.refl _ _
  | v :: L, ms, nm => by
    have ne : u ≠ v := fun e => nm (by rw [e]; exact List.mem_cons_self)
    have nm' : u ∉ L := fun m => nm (List.mem_cons_of_mem _ m)
    exact (popRec_vle C' verts hdr lf n h v u ms ne).trans
      (stageRec_vle hdr lf n h u L _ nm')

theorem p3Rec_vle (All : Nat → Prop) (hdrOf : List Nat → Nat → Option Nat)
    (lfOf : List Nat → Nat → Nat → Nat) (clOf : List Nat → Nat → List Nat) (n u : Nat) :
    ∀ (done r : List Nat) (ms : MState), u ∉ p3Claims All clOf done r →
      VLe u ms (p3Rec C' verts All hdrOf lfOf clOf n done r ms)
  | _, [], ms, _ => VLe.refl _ _
  | done, h :: r, ms, nm => by
    classical
    have nm' : u ∉ p3Claims All clOf (done ++ [h]) r := fun m => nm (by
      show u ∈ (if All h then clOf done h else []) ++ p3Claims All clOf (done ++ [h]) r
      exact List.mem_append_right _ m)
    show VLe u ms (p3Rec C' verts All hdrOf lfOf clOf n (done ++ [h]) r
      (if All h then stageRec C' verts (hdrOf done) (lfOf done h) n h (clOf done h) ms else ms))
    by_cases a : All h
    · rw [if_pos a]
      have nc : u ∉ clOf done h := fun m => nm (by
        show u ∈ (if All h then clOf done h else []) ++ p3Claims All clOf (done ++ [h]) r
        rw [if_pos a]; exact List.mem_append_left _ m)
      exact (stageRec_vle C' verts _ _ n h u _ ms nc).trans
        (p3Rec_vle All hdrOf lfOf clOf n u (done ++ [h]) r _ nm')
    · rw [if_neg a]
      exact p3Rec_vle All hdrOf lfOf clOf n u (done ++ [h]) r ms nm'

/-! ### The cost bound -/

theorem pairCost_le (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h scan : Nat) (ms : MState)
    (p : Nat × Nat) : pairCost C' hdr lf n h scan ms p ≤ n * scan := by
  classical
  unfold pairCost
  by_cases a : C'.jungle.Anc h (lf p.1)
  · rw [if_pos a]; exact Nat.zero_le _
  · rw [if_neg a]; exact propCost_le _ _ _ _ _ _ _ _

theorem pairsCost_le (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h scan : Nat) :
    ∀ (L : List (Nat × Nat)) (ms : MState), pairsCost C' hdr lf n h scan L ms ≤ L.length * (n * scan)
  | [], _ => by simp [pairsCost]
  | p :: L, ms => by
    have a := pairCost_le C' hdr lf n h scan ms p
    have b := pairsCost_le hdr lf n h scan L (pairStep C' hdr lf n h ms p)
    simp only [pairsCost, List.length_cons, Nat.succ_mul]
    omega

/-- **The pops of one stage.**  If every claimed `v`'s dictionary only grows from its rewrite to the
final state `F`, and a pop scanning a dictionary below `F` scans at most `B v` pairs, the stage costs at
most `Σ (1 + B v · (1 + n · scan))`. -/
theorem stageCost_le (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h scan lift : Nat) (F : MState)
    (B : Nat → Nat) :
    ∀ (L : List Nat) (ms : MState), L.Nodup →
      (∀ v ∈ L, VLe v (stageRec C' verts hdr lf n h L ms) F) →
      (∀ v ∈ L, ∀ m, VLe v (closeAt C' v m) F → (groupPairs C' verts v (closeAt C' v m)).length ≤ B v) →
      stageCost C' verts hdr lf n h scan lift L ms ≤ (L.map fun v => 1 + B v * (1 + lift + n * scan)).sum
  | [], _, _, _, _ => by simp [stageCost]
  | v :: L, ms, nd, hF, hB => by
    have nd' := List.nodup_cons.mp nd
    have hF' : ∀ u ∈ L, VLe u (stageRec C' verts hdr lf n h L (popRec C' verts hdr lf n h v ms)) F :=
      fun u hu => hF u (List.mem_cons_of_mem _ hu)
    have ih := stageCost_le hdr lf n h scan lift F B L _ nd'.2 hF'
      (fun u hu => hB u (List.mem_cons_of_mem _ hu))
    have vF : VLe v (closeAt C' v ms) F :=
      (closeAt_popRec_vle C' verts hdr lf n h v ms).trans
        ((stageRec_vle C' verts hdr lf n h v L _ nd'.1).trans (hF v List.mem_cons_self))
    have b := hB v List.mem_cons_self ms vF
    have pc := pairsCost_le C' hdr lf n h scan (groupPairs C' verts v (closeAt C' v ms)) (closeAt C' v ms)
    have b2 := Nat.mul_le_mul_right (n * scan) b
    have b3 := Nat.mul_le_mul_right (1 + lift) b
    show popRecCost C' verts hdr lf n h scan lift v ms +
        stageCost C' verts hdr lf n h scan lift L (popRec C' verts hdr lf n h v ms) ≤ _
    unfold popRecCost
    generalize n * scan = W at pc b2 ih ⊢
    have e : B v * (1 + lift + W) = B v * (1 + lift) + B v * W := by rw [Nat.mul_add]
    simp only [List.map_cons, List.sum_cons]
    omega

open Classical in
/-- **Phase 3.**  The same bound over the stage order: one unit per stage, and the pops of all
stages, every popped vertex charged once. -/
theorem p3Cost_le (All : Nat → Prop) (hdrOf : List Nat → Nat → Option Nat)
    (lfOf : List Nat → Nat → Nat → Nat) (clOf : List Nat → Nat → List Nat) (n scan lift : Nat)
    (F : MState) (B : Nat → Nat) :
    ∀ (done r : List Nat) (ms : MState), (p3Claims All clOf done r).Nodup →
      (∀ v ∈ p3Claims All clOf done r, VLe v (p3Rec C' verts All hdrOf lfOf clOf n done r ms) F) →
      (∀ v ∈ p3Claims All clOf done r, ∀ m, VLe v (closeAt C' v m) F →
        (groupPairs C' verts v (closeAt C' v m)).length ≤ B v) →
      p3Cost C' verts All hdrOf lfOf clOf n scan lift done r ms ≤
        r.length + ((p3Claims All clOf done r).map fun v => 1 + B v * (1 + lift + n * scan)).sum
  | _, [], _, _, _, _ => by simp [p3Cost, p3Claims]
  | done, h :: r, ms, nd, hF, hB => by
    have ec : p3Claims All clOf done (h :: r) =
        (if All h then clOf done h else []) ++ p3Claims All clOf (done ++ [h]) r := rfl
    have er : p3Rec C' verts All hdrOf lfOf clOf n done (h :: r) ms =
        p3Rec C' verts All hdrOf lfOf clOf n (done ++ [h]) r
          (if All h then stageRec C' verts (hdrOf done) (lfOf done h) n h (clOf done h) ms else ms) := rfl
    have ep : p3Cost C' verts All hdrOf lfOf clOf n scan lift done (h :: r) ms =
        1 + (if All h then stageCost C' verts (hdrOf done) (lfOf done h) n h scan lift (clOf done h) ms
          else 0) +
        p3Cost C' verts All hdrOf lfOf clOf n scan lift (done ++ [h]) r
          (if All h then stageRec C' verts (hdrOf done) (lfOf done h) n h (clOf done h) ms else ms) :=
      rfl
    rw [ec] at nd hF hB
    rw [er] at hF
    rw [ep, ec]
    have ndr := (List.nodup_append.mp nd).2.1
    have hFr : ∀ v ∈ p3Claims All clOf (done ++ [h]) r, VLe v (p3Rec C' verts All hdrOf lfOf clOf n
        (done ++ [h]) r (if All h then stageRec C' verts (hdrOf done) (lfOf done h) n h (clOf done h) ms
          else ms)) F :=
      fun v hv => hF v (List.mem_append_right _ hv)
    have ih := p3Cost_le All hdrOf lfOf clOf n scan lift F B (done ++ [h]) r _ ndr hFr
      (fun v hv => hB v (List.mem_append_right _ hv))
    by_cases a : All h
    · simp only [if_pos a] at nd hF hB ih ⊢
      have ndc := (List.nodup_append.mp nd).1
      have dis := (List.nodup_append.mp nd).2.2
      have hFc : ∀ v ∈ clOf done h, VLe v (stageRec C' verts (hdrOf done) (lfOf done h) n h
          (clOf done h) ms) F := by
        intro v hv
        have nv : v ∉ p3Claims All clOf (done ++ [h]) r := fun m => dis v hv v m rfl
        exact (p3Rec_vle C' verts All hdrOf lfOf clOf n v (done ++ [h]) r _ nv).trans
          (hF v (List.mem_append_left _ hv))
      have sc := stageCost_le C' verts (hdrOf done) (lfOf done h) n h scan lift F B (clOf done h) ms ndc hFc
        (fun v hv => hB v (List.mem_append_left _ hv))
      rw [List.map_append, List.sum_append, List.length_cons]
      omega
    · simp only [if_neg a, List.nil_append] at ih ⊢
      rw [List.length_cons]
      omega

end

/-! ### Scanned pairs against record counts -/

open Classical in
/-- A pop scans at most the in-degree of `v` plus the entries of `v`'s dictionary. -/
theorem groupPairs_length_le (C' : NConf Nat) (verts : List Nat) (v : Nat) (ms : MState) :
    (groupPairs C' verts v ms).length ≤
      (verts.filter fun u => decide (C'.edge u v)).length +
        (verts.map fun e => verts.countP (fun f => decide (ms.ent v e f))).sum := by
  unfold groupPairs
  rw [List.length_append, List.length_map]
  refine Nat.add_le_add ?_ ?_
  · rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left (fun f _ h => ?_)
    simp only [decide_eq_true_eq] at h ⊢
    exact h.1
  · rw [← List.countP_eq_length_filter, List.countP_flatMap]
    refine sum_map_le_of_mem verts _ _ (fun e _ => ?_)
    simp only [Function.comp_apply, List.countP_map]
    refine List.countP_mono_left (fun f _ h => ?_)
    simp only [Function.comp_apply, decide_eq_true_eq] at h ⊢
    exact h.1

open Classical in
theorem entries_vle (verts : List Nat) {v : Nat} {a b : MState} (le : VLe v a b) :
    (verts.map fun e => verts.countP (fun f => decide (a.ent v e f))).sum ≤
      (verts.map fun e => verts.countP (fun f => decide (b.ent v e f))).sum :=
  sum_map_le_of_mem verts _ _ (fun e _ => List.countP_mono_left (fun f _ h => by
    simp only [decide_eq_true_eq] at h ⊢
    exact le e f h))

open Classical in
/-- The `recsOf_sum` form of `entries_exact`. -/
theorem entries_exact' (C : NConf Nat) (verts O : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (F : MState) (hF : ∀ k ∈ verts, ∀ e f, F.ent k e f ↔ Records C.edge (C.jungle.Anc k) k f e)
    {v : Nat} (vv : v ∈ verts) :
    (verts.map fun e => verts.countP (fun f => decide (F.ent v e f))).sum =
      recCount (KK C verts O) verts v := by
  have := entries_exact C verts O edgeIn parentIn memO sort F hF vv
  unfold recsOf at this
  rwa [recsOf_sum] at this

/-! ### The single-visit total -/

open Classical in
theorem p3Claims_nodup (All : Nat → Prop) (clOf : List Nat → Nat → List Nat) (O : List Nat)
    (hd : Nat → Option Nat) (ond : O.Nodup) (hcnd : ∀ d h, (clOf d h).Nodup)
    (hcl : ∀ d h R', O = d ++ h :: R' → All h → ∀ v ∈ clOf d h, hd v = some h) :
    ∀ (done r : List Nat), O = done ++ r → (p3Claims All clOf done r).Nodup
  | _, [], _ => List.nodup_nil
  | done, h :: r, eq => by
    have ih := p3Claims_nodup All clOf O hd ond hcnd hcl (done ++ [h]) r (by simp [eq])
    show ((if All h then clOf done h else []) ++ p3Claims All clOf (done ++ [h]) r).Nodup
    by_cases a : All h
    · rw [if_pos a, List.nodup_append]
      refine ⟨hcnd done h, ih, ?_⟩
      intro v hv w hw e
      subst e
      -- a later claim of `v` is at a stage `h'` after `h`, and both are `v`'s header
      have later : ∀ (d r' : List Nat), O = d ++ r' → (∀ g ∈ r', g ≠ h) →
          v ∉ p3Claims All clOf d r' := by
        intro d r'
        induction r' generalizing d with
        | nil => intro _ _ m; exact nomatch (show v ∈ ([] : List Nat) from m)
        | cons g r' ihr =>
          intro eq' ne m
          have m' : v ∈ (if All g then clOf d g else []) ++ p3Claims All clOf (d ++ [g]) r' := m
          rcases List.mem_append.mp m' with m1 | m1
          · by_cases ag : All g
            · rw [if_pos ag] at m1
              have e1 := hcl d g r' eq' ag v m1
              have e2 := hcl done h r eq a v hv
              rw [e1] at e2
              exact ne g List.mem_cons_self (Option.some.inj e2)
            · rw [if_neg ag] at m1; cases m1
          · exact ihr (d ++ [g]) (by simp [eq']) (fun g' hg' => ne g' (List.mem_cons_of_mem _ hg'))
              m1
      have hr : h ∉ r := by
        rw [eq] at ond
        exact (List.nodup_cons.mp (List.nodup_append.mp ond).2.1).1
      exact later (done ++ [h]) r (by simp [eq]) (fun g hg e => hr (e ▸ hg)) hw
    · rw [if_neg a, List.nil_append]; exact ih

theorem sum_one_add_mul (L : List Nat) (p r : Nat → Nat) (W : Nat) :
    (L.map fun v => 1 + (p v + r v) * W).sum = L.length + ((L.map p).sum + (L.map r).sum) * W := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
    omega

open Classical in
/-- **The single-visit total.**  Popped vertices distinct and inside `verts`, each charged
`1 + (in-degree + record count) · W`: at most `n + (m + R) · W`. -/
theorem claims_total (C' : NConf Nat) (K : CState) (verts O cl : List Nat) (vnd : verts.Nodup)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts) (nd : cl.Nodup) (sub : ∀ v ∈ cl, v ∈ verts) (W : Nat) :
    (cl.map fun v => 1 + ((verts.filter fun u => decide (C'.edge u v)).length +
        recCount K verts v) * W).sum ≤
      verts.length + (edgeCount C' verts + recSize K verts O) * W := by
  classical
  have s1 := sum_le_of_nodup_subset (fun v => 1 + ((verts.filter fun u => decide (C'.edge u v)).length +
    recCount K verts v) * W) cl verts nd sub
  have s2 : (verts.map fun v => 1 + ((verts.filter fun u => decide (C'.edge u v)).length +
      recCount K verts v) * W).sum =
      verts.length + ((verts.map fun v => (verts.filter fun u => decide (C'.edge u v)).length).sum +
        (verts.map (recCount K verts)).sum) * W :=
    sum_one_add_mul verts (fun v => (verts.filter fun u => decide (C'.edge u v)).length)
      (recCount K verts) W
  rw [sum_pred_edgeCount] at s2
  have s3 : (verts.map (recCount K verts)).sum ≤ recSize K verts O :=
    sum_le_of_nodup_subset (recCount K verts) verts O vnd (fun v hv => (memO v).mpr hv)
  have s5 := Nat.mul_le_mul_right W (Nat.add_le_add_left s3 (edgeCount C' verts))
  omega

open Classical in
theorem p3Claims_sub (All : Nat → Prop) (clOf : List Nat → Nat → List Nat) (verts : List Nat)
    (hcv : ∀ d h, ∀ v ∈ clOf d h, v ∈ verts) :
    ∀ (done r : List Nat), ∀ v ∈ p3Claims All clOf done r, v ∈ verts
  | _, [], _, hv => by cases hv
  | done, h :: r, v, hv => by
    have hv' : v ∈ (if All h then clOf done h else []) ++ p3Claims All clOf (done ++ [h]) r := hv
    rcases List.mem_append.mp hv' with m | m
    · by_cases a : All h
      · rw [if_pos a] at m; exact hcv done h v m
      · rw [if_neg a] at m; cases m
    · exact p3Claims_sub All clOf verts hcv (done ++ [h]) r v m

/-! ### Phases 2-3 of a deletion or tree-edge update -/

section
variable {C C' : NConf Nat} {verts O Oc : List Nat}

/-- The cost of the dictionary side of Phases 2-3 (`delState`): Phase 3's pops over the stage order,
started from the Phase-2 drop. -/
noncomputable abbrev delCost3 (C C' : NConf Nat) (verts O Oc : List Nat) (All : Nat → Prop)
    (M : Nat → Option Nat) (clOf : List Nat → Nat → List Nat) (n F scan : Nat) (ms0 : MState) :
    Nat :=
  p3Cost C' verts All (fun done => mixMap C C' verts Oc done All M)
    (fun done h => p3Lift C C' verts Oc done All M h F F) clOf n scan F [] O
    (p2Drop All (p2Typ (Flow.ofConfiguration C' verts) All ms0))

open Classical in
/-- **Phase 3 costs at most `|O| + n + (m + R) · (1 + F + n · scan)`** whenever its claim lists are
duplicate-free lists of vertices, a vertex claimed at stage `h` has `h` as post-state header, and the
final dictionary is the post-state record map. -/
theorem delCost3_le (D : P3Set C C' verts O Oc) (vnd : verts.Nodup) (All : Nat → Prop)
    (M : Nat → Option Nat) (clOf : List Nat → Nat → List Nat) (n F scan : Nat) (ms0 : MState)
    (hcnd : ∀ d h, (clOf d h).Nodup) (hcv : ∀ d h, ∀ v ∈ clOf d h, v ∈ verts)
    (hcl : ∀ d h R', O = d ++ h :: R' → All h → ∀ v ∈ clOf d h, (KK C' verts O).hdr v = some h)
    (hF : ∀ k ∈ verts, ∀ e f, (delState C C' verts O Oc All M clOf n F ms0).ent k e f ↔
      Records C'.edge (C'.jungle.Anc k) k f e) :
    delCost3 C C' verts O Oc All M clOf n F scan ms0 ≤
      O.length + verts.length +
        (edgeCount C' verts + recSize (KK C' verts O) verts O) * (1 + F + n * scan) := by
  have ond : O.Nodup := D.sort.imp (fun {a b} lt e => by subst e; exact Nat.lt_irrefl _ lt)
  have nd := p3Claims_nodup All clOf O (KK C' verts O).hdr ond hcnd hcl [] O rfl
  have sub := p3Claims_sub All clOf verts hcv [] O
  let B : Nat → Nat := fun v =>
    (verts.filter fun u => decide (C'.edge u v)).length + recCount (KK C' verts O) verts v
  have c : delCost3 C C' verts O Oc All M clOf n F scan ms0 ≤
      O.length + ((p3Claims All clOf [] O).map fun v => 1 + B v * (1 + F + n * scan)).sum :=
    p3Cost_le C' verts All _ _ clOf n scan F (delState C C' verts O Oc All M clOf n F ms0) B [] O _ nd
      (fun _ _ => VLe.refl _ _) (fun v hv m le => by
        have g := groupPairs_length_le C' verts v (closeAt C' v m)
        have e := entries_vle verts le
        rw [entries_exact' C' verts O D.edgeIn D.parentIn D.memO D.sort _ hF (sub v hv)] at e
        exact Nat.le_trans g (Nat.add_le_add_left e _))
  have t : ((p3Claims All clOf [] O).map fun v => 1 + B v * (1 + F + n * scan)).sum ≤
      verts.length + (edgeCount C' verts + recSize (KK C' verts O) verts O) * (1 + F + n * scan) :=
    claims_total C' (KK C' verts O) verts O _ vnd D.memO nd sub (1 + F + n * scan)
  omega

end

end LNF.Irreducible
