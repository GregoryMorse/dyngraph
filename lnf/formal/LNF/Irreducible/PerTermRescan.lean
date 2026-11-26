module

public import LNF.Irreducible.PerTermParts
public import LNF.Irreducible.RescanDispatchTotal

public section

/-! L05 third pass (paper claim `irred:inline:per_term_cost`), families, part 1: the terms of the rescan
insertion.

On the rescan family of `prop:rescan` (the back-edge insertion `3 → 0`) the real dispatch run of
`nontreeIncParts` has, field by field,

* `X_rec  = p · q` (`rf_parts_xrec`; the pre-pass walk is empty and the claims examine `p · q` records),
* `X_scan = n + 1` (`rf_parts_xscan`: one unit per stage of the order and the driver step),
* `X_chain = lift · I`, where `I` is the number of predecessor/record-group entries the claims inspect
  (`rf_parts_xchain`: each inspected pair is lifted by one climb of `lift = n` steps), and
* `I ≥ p + 2` (`rf_insp_ge`: the claim of vertex `1` inspects its `p + 2` predecessors), so
  `X_chain ≥ n (p + 2)` (`rf_xchain_ge`) with `n ≥ |V|` (`rf_n_ge`).

`X_pred` is the inspection count `I` itself (`claimsInsp`): the dispatch charges an inspected pair
once, inside its lift (`lift · grpSize`), whereas Phase 3 charges the pairs separately
(`popRecParts`).  `X_path` is zero here (Phase 1 is not run by a non-tree insertion) and is realized
on a tree deletion in `PerTermPath`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

theorem CostParts.ext' {a b : CostParts} (h1 : a.xrec = b.xrec) (h2 : a.xchain = b.xchain)
    (h3 : a.xpath = b.xpath) (h4 : a.xpred = b.xpred) (h5 : a.xscan = b.xscan) : a = b := by
  cases a; cases b; simp_all

section
variable (verts : List Nat) (anc : Nat → Nat → Bool) (K : CState) (fuel lift : Nat)
  (env : Nat → Nat → MState → CollEnv)

/-- The predecessor / record-group entries a claim list inspects (the `grpSize` of each claim). -/
noncomputable def claimsInsp (g : Nat) : List Nat → MState → Nat
  | [], _ => 0
  | v :: L, ms => grpSize (env g v ms) v +
      claimsInsp g L (runCalls anc K g fuel (callsOf (env g v ms) g v) ms)

/-- Each inspected pair is lifted once: the group-scan charge is `lift` times the inspections. -/
theorem grpPart_eq_insp (g : Nat) : ∀ (L : List Nat) (ms : MState),
    grpPart anc K fuel lift env g L ms = lift * claimsInsp anc K fuel env g L ms
  | [], _ => by simp [grpPart, claimsInsp]
  | v :: L, ms => by
    simp only [grpPart, claimsInsp, grpPart_eq_insp g L, Nat.mul_add]

theorem claimsParts_xchain (g : Nat) : ∀ (L : List Nat) (ms : MState),
    (claimsParts verts anc K fuel lift env g L ms).xchain = grpPart anc K fuel lift env g L ms
  | [], _ => rfl
  | v :: L, ms => by
    simp only [claimsParts, CostParts.add, grpPart, claimsParts_xchain g L]

theorem claimsParts_xrec (g : Nat) : ∀ (L : List Nat) (ms : MState),
    (claimsParts verts anc K fuel lift env g L ms).xrec = recPart verts anc K fuel env g L ms
  | [], _ => rfl
  | v :: L, ms => by
    simp only [claimsParts, CostParts.add, recPart, claimsParts_xrec g L]

theorem claimsParts_xpath_pred (g : Nat) : ∀ (L : List Nat) (ms : MState),
    (claimsParts verts anc K fuel lift env g L ms).xpath = 0 ∧
      (claimsParts verts anc K fuel lift env g L ms).xpred = 0
  | [], _ => ⟨rfl, rfl⟩
  | v :: L, ms => by
    have ih := claimsParts_xpath_pred g L (runCalls anc K g fuel (callsOf (env g v ms) g v) ms)
    refine ⟨?_, ?_⟩ <;> simp [claimsParts, CostParts.add, ih.1, ih.2]

open Classical in
/-- Unaffected stages charge only their scan unit. -/
theorem dispParts_nonaff (A : Nat → Prop) (cl : Nat → List Nat) :
    ∀ (L rest : List Nat) (ms : MState), (∀ g ∈ L, ¬ A g) →
      dispParts verts anc K fuel lift env A cl (L ++ rest) ms =
        (⟨0, 0, 0, 0, L.length⟩ : CostParts).add (dispParts verts anc K fuel lift env A cl rest ms) := by
  intro L
  induction L with
  | nil =>
    intro rest ms _
    refine CostParts.ext' ?_ ?_ ?_ ?_ ?_ <;> simp [CostParts.add]
  | cons g L ih =>
    intro rest ms h
    have na := h g (List.mem_cons_self ..)
    have ih' := ih rest ms (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
    simp only [List.cons_append, dispParts, if_neg na, ih']
    refine CostParts.ext' ?_ ?_ ?_ ?_ ?_ <;> simp only [CostParts.add, List.length_cons] <;> omega

end

section
variable (P Q : Nat) (hP : 1 ≤ P) (hQ : 1 ≤ Q)

include hP hQ in
/-- **The dispatch's five terms on the rescan insertion.**  Written as the four equalities of the
fields, with the claim list `realCl` of stage `0`. -/
theorem rf_dispParts (anc : Nat → Nat → Bool) (K : CState) (fuel lift : Nat)
    (env : Nat → Nat → MState → CollEnv) (cl : Nat → List Nat) (ms : MState) :
    dispParts (rverts P Q) anc K fuel lift env (Aff (rConf P Q hP hQ false) 3 0) cl (rO P Q) ms =
      (⟨0, 0, 0, 0, 3 + P + Q⟩ : CostParts).add ((⟨0, 0, 0, 0, 1⟩ : CostParts).add
        ((claimsParts (rverts P Q) anc K fuel lift env 0 (cl 0) (markHdr ms 0)).add
          (dispParts (rverts P Q) anc K fuel lift env (Aff (rConf P Q hP hQ false) 3 0) cl []
            (insClaim anc K fuel env 0 (cl 0) (markHdr ms 0))))) := by
  rw [rO_eq P Q hP hQ, dispParts_nonaff _ _ _ _ _ _ _ _ _ _ _ (fun g hg => by
    intro a
    have := (rf_aff P Q hP hQ g).mp a
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hg)
    omega)]
  simp only [List.length_reverse, List.length_map, List.length_range]
  have a0 : Aff (rConf P Q hP hQ false) 3 0 0 := (rf_aff P Q hP hQ 0).mpr rfl
  simp only [dispParts, if_pos a0]

include hP hQ in
/-- **The rescan insertion, term by term.**  For the real dispatch run (any ancestry oracle agreeing with
the jungle, any pre-state whose records are the pre-state collapse): the five fields of the insertion's
`CostParts` are exactly the records examined (`p · q`), the stages scanned (`n + 1`), the group
inspections lifted by `n` steps each (`X_chain = n · I`), and no path or Phase-3 term. -/
theorem rf_parts (anc : Nat → Nat → Bool)
    (hanc : ∀ a b, anc a b = true ↔ (rJungle P Q hP hQ).Anc a b) (nu fuel n : Nat)
    (hn : ∀ w ∈ rverts P Q, prk (rConf P Q hP hQ true).jungle (rverts P Q) w < n) (ms0 : MState)
    (hent : ∀ k ∈ rverts P Q, ∀ e f, ms0.ent k e f ↔
      (e, f) ∈ (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).ent k) :
    (nontreeIncParts (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) anc 3 0 nu
        fuel n ms0).xrec = P * Q ∧
    (nontreeIncParts (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) anc 3 0 nu
        fuel n ms0).xscan = 5 + P + Q ∧
    (nontreeIncParts (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) anc 3 0 nu
        fuel n ms0).xchain =
      n * claimsInsp anc (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q)) fuel
        (envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n) 0
        (realCl (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0)
        (markHdr ms0 0) ∧
    (nontreeIncParts (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) anc 3 0 nu
        fuel n ms0).xpath = 0 ∧
    (nontreeIncParts (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) anc 3 0 nu
        fuel n ms0).xpred = 0 := by
  have h0 := rf_hdr_top_ins P Q hP hQ false
  have pre : propCostI (rverts P Q) anc (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).hdr 0 3 nu
      ((KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).hdr 0) ms0 = 0 := by
    rw [h0]; cases nu <;> simp [propCostI]
  have eq : insPre (rConf P Q hP hQ false) (rverts P Q) (rO P Q) anc 3 0 nu ms0 = ms0 := by
    show (propagate anc (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).hdr 0 3 nu
      ((KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).hdr 0) ms0).2 = ms0
    rw [h0]; cases nu <;> simp [propagate]
  have disp := rf_dispParts P Q hP hQ anc (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q)) fuel n
    (envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n)
    (realCl (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n) ms0
  obtain ⟨R, hcl, hR⟩ := rf_cl0 P Q hP hQ n hn
  have rc := rf_recPart P Q hP hQ n hn anc hanc fuel ms0 (markHdr ms0 0) hent
    (fun _ _ _ => Iff.rfl) R hR
  have cx := claimsParts_xchain (rverts P Q) anc (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q)) fuel n
    (envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n) 0
    (realCl (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0)
    (markHdr ms0 0)
  have cr := claimsParts_xrec (rverts P Q) anc (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q)) fuel n
    (envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n) 0
    (realCl (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0)
    (markHdr ms0 0)
  have cs := claimsParts_xscan (rverts P Q) anc (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q)) fuel n
    (envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n) 0
    (realCl (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0)
    (markHdr ms0 0)
  have cp := claimsParts_xpath_pred (rverts P Q) anc (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q))
    fuel n (envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n) 0
    (realCl (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0)
    (markHdr ms0 0)
  have gp := grpPart_eq_insp anc (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q)) fuel n
    (envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n) 0
    (realCl (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0)
    (markHdr ms0 0)
  unfold nontreeIncParts
  rw [eq, disp]
  have cr2 : (claimsParts (rverts P Q) anc (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q)) fuel n
      (envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n) 0
      (realCl (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0)
      (markHdr ms0 0)).xrec = P * Q := by
    rw [cr, hcl]; exact rc
  simp only [CostParts.add, pre, cs, cp.1, cp.2, cr2, cx, gp, dispParts, CostParts.zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals first | omega | trivial

include hP hQ in
/-- The rank bound `n` of the family is at least the number of vertices (ranks of listed vertices
are distinct). -/
theorem rf_n_ge (n : Nat) (hn : ∀ w ∈ rverts P Q, prk (rConf P Q hP hQ true).jungle (rverts P Q) w < n) :
    4 + P + Q ≤ n := by
  have vnd : (rverts P Q).Nodup := by unfold rverts; exact List.nodup_range
  have nd : ((rverts P Q).map fun h => prk (rConf P Q hP hQ true).jungle (rverts P Q) h).Nodup :=
    List.Pairwise.map (fun h => prk (rConf P Q hP hQ true).jungle (rverts P Q) h) (fun _ _ h => h)
      (List.Pairwise.imp_of_mem (fun {u v} hu hv hne e => hne (prk_inj _ _ hu hv e)) vnd)
  have := nodup_length_le _ (List.range n) nd (fun r hr => by
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hr
    exact List.mem_range.mpr (hn h hh))
  simpa [rverts] using this

open Classical in
include hP hQ in
/-- **The inspected pairs.**  The claim of vertex `1` at stage `0` inspects its `p + 2` predecessors
(`0`, `3` and the `p` outside roots), so the claim list inspects at least `p + 2` pairs. -/
theorem rf_insp_ge (anc : Nat → Nat → Bool) (fuel n : Nat)
    (hn : ∀ w ∈ rverts P Q, prk (rConf P Q hP hQ true).jungle (rverts P Q) w < n) (ms : MState) :
    P + 2 ≤ claimsInsp anc (KK (rConf P Q hP hQ true) (rverts P Q) (rO P Q)) fuel
      (envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n) 0
      (realCl (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0) ms := by
  obtain ⟨R, hcl, _⟩ := rf_cl0 P Q hP hQ n hn
  rw [hcl]
  simp only [claimsInsp, grpSize]
  have hp : (envReal (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) 3 0 n 0 1 ms).pred 1 =
      (rverts P Q).filter (fun w => decide (rE P Q true w 1)) := rfl
  rw [hp]
  have nd : (0 :: 3 :: (List.range P).map (fun j => 4 + Q + j)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ?_⟩⟩
    · simp only [List.mem_cons, List.mem_map, List.mem_range]
      rintro (h | ⟨j, _, h⟩) <;> omega
    · simp only [List.mem_map, List.mem_range]
      rintro ⟨j, _, h⟩; omega
    · exact List.Pairwise.map _ (fun a b hab e => hab (by omega)) List.nodup_range
  have := nodup_length_le _ ((rverts P Q).filter (fun w => decide (rE P Q true w 1))) nd (fun v hv => by
    refine List.mem_filter.mpr ⟨?_, ?_⟩
    · simp only [List.mem_cons, List.mem_map, List.mem_range] at hv
      simp only [rverts, List.mem_range]
      rcases hv with rfl | rfl | ⟨j, hj, rfl⟩ <;> omega
    · simp only [List.mem_cons, List.mem_map, List.mem_range] at hv
      simp only [decide_eq_true_eq]
      rcases hv with rfl | rfl | ⟨j, hj, rfl⟩ <;> simp [rE] <;> omega)
  simp only [List.length_cons, List.length_map, List.length_range] at this
  omega

include hP hQ in
/-- **`X_chain = Ω(n · m)` on the family**: the group inspections of the claims, each lifted by a climb
of `n ≥ |V|` steps, charge at least `|V| · (p + 2)`. -/
theorem rf_xchain_ge (anc : Nat → Nat → Bool)
    (hanc : ∀ a b, anc a b = true ↔ (rJungle P Q hP hQ).Anc a b) (nu fuel n : Nat)
    (hn : ∀ w ∈ rverts P Q, prk (rConf P Q hP hQ true).jungle (rverts P Q) w < n) (ms0 : MState)
    (hent : ∀ k ∈ rverts P Q, ∀ e f, ms0.ent k e f ↔
      (e, f) ∈ (KK (rConf P Q hP hQ false) (rverts P Q) (rO P Q)).ent k) :
    (4 + P + Q) * (P + 2) ≤
      (nontreeIncParts (rConf P Q hP hQ false) (rConf P Q hP hQ true) (rverts P Q) (rO P Q) anc 3 0 nu
        fuel n ms0).xchain := by
  rw [(rf_parts P Q hP hQ anc hanc nu fuel n hn ms0 hent).2.2.1]
  exact Nat.mul_le_mul (rf_n_ge P Q hP hQ n hn) (rf_insp_ge P Q hP hQ anc fuel n hn _)

end

end LNF.Irreducible
