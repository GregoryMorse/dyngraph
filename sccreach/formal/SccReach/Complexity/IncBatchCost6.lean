module

public import SccReach.Complexity.IncBatchCost5

/-! X19, cost, part 6: the total cost of the repaired incremental batch, and totality of the counted relation.

`IncRunBC.cost_le`: at most `b (3 n + 7) + 8 n^2 + 10 n + 7 + (4 n + 10) m` units; `IncRunBC.exists_full` and
`IncRunBC.exists_part`: counted runs exist (the code with `fullrebuild=True`, and with the `subgnodes` variant). -/

namespace SccReach

public section

open Classical

variable {n : Nat}

/-- **The repaired incremental batch costs `O(n m + n^2 + b n)`.** -/
theorem IncRunBC.cost_le {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {pr : Fin n → List (Fin n)}
    (hp : Complexity.PredND G pr) {es : List (Fin n × Fin n)} {st s2 : State n} {c : Nat} (hI : Inv G0 st)
    (hG : G = batchG G0 es) (h : IncRunBC G O pr es st s2 c) :
    c ≤ es.length * (3 * n + 7) + 8 * n * n + 10 * n + 7 + (4 * n + 10) * G.edgeCount := by
  subst hG
  have e1 : es.length * (n + 3) = n * es.length + 3 * es.length := by
    rw [Nat.mul_add, Nat.mul_comm es.length n]; omega
  have e2 : es.length * (3 * n + 7) = 3 * (n * es.length) + 7 * es.length := by
    rw [Nat.mul_add, Nat.mul_comm es.length (3 * n), Nat.mul_assoc]; omega
  have e3 : (4 + 2 * n) * es.length = 4 * es.length + 2 * (n * es.length) := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have e4 : (4 * n + 10) * (batchG G0 es).edgeCount = 4 * (n * (batchG G0 es).edgeCount) + 10 * (batchG G0 es).edgeCount := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have e5 : (3 * n + 2) * (batchG G0 es).edgeCount = 3 * (n * (batchG G0 es).edgeCount) + 2 * (batchG G0 es).edgeCount := by
    rw [Nat.add_mul, Nat.mul_assoc]
  have e6 : (n + 4) * (batchG G0 es).edgeCount = n * (batchG G0 es).edgeCount + 4 * (batchG G0 es).edgeCount := by
    rw [Nat.add_mul]
  have e7 : 8 * n * n = 8 * (n * n) := Nat.mul_assoc _ _ _
  have e8 : 2 * n * n = 2 * (n * n) := Nat.mul_assoc _ _ _
  have e9 : n * (1 + 6 * n) = n + 6 * (n * n) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
  have B := ib1_spec hI es
  cases h with
  | empty _ => omega
  | single hE hr =>
    have := hr.cost_le (bridge_of_single hI es hE)
    omega
  | @full lroots lw _ _ hnd hroots hlw =>
    have c := stage_full hI es
    have hok : SubOK (incGin (batchG G0 es) (ib1 st es).st) (incAll (ib1 st es))
        (incSub O (batchG G0 es) (ib1 st es) (incAll (ib1 st es))) := hO.subOK _ _
    have i1 := condC_le c
    have i2 := Complexity.nuutilaOn_work_le (incGin (batchG G0 es) (ib1 st es).st) (incAll (ib1 st es))
    have i3 := incGin_edgeCount_le (batchG G0 es) (ib1 st es).st
    have i4 : (3 * n + 2) * (incGin (batchG G0 es) (ib1 st es).st).edgeCount ≤ (3 * n + 2) * (batchG G0 es).edgeCount :=
      Nat.mul_le_mul_left _ i3
    have i5 := incMerge_cost c hok hlw lroots [] (ib1 st es).st hnd (fun v hv => ⟨(hroots v).1 hv, by simp⟩)
      (by simp) (IM.init _ _ _)
    have i6 : lroots.length ≤ n := Complexity.list_len_le_n lroots hnd
    have i7 : lroots.length * (1 + 6 * n) ≤ n * (1 + 6 * n) := Nat.mul_le_mul_right _ i6
    omega
  | @part _ lroots lw c3 _ _ hnd hroots hlw hl =>
    have c := stage_part hI es
    have hok : SubOK (incGin (batchG G0 es) (ib1 st es).st) (incSub0 (ib1 st es))
        (incSub O (batchG G0 es) (ib1 st es) (incSub0 (ib1 st es))) := hO.subOK _ _
    have i1 := condC_le c
    have i2 := Complexity.nuutilaOn_work_le (incGin (batchG G0 es) (ib1 st es).st) (incSub0 (ib1 st es))
    have i3 := incGin_edgeCount_le (batchG G0 es) (ib1 st es).st
    have i4 : (3 * n + 2) * (incGin (batchG G0 es) (ib1 st es).st).edgeCount ≤ (3 * n + 2) * (batchG G0 es).edgeCount :=
      Nat.mul_le_mul_left _ i3
    have i5 := incMerge_cost c hok hlw lroots [] (ib1 st es).st hnd (fun v hv => ⟨(hroots v).1 hv, by simp⟩)
      (by simp) (IM.init _ _ _)
    have i6 : lroots.length ≤ n := Complexity.list_len_le_n lroots hnd
    have i7 : lroots.length * (1 + 6 * n) ≤ n * (1 + 6 * n) := Nat.mul_le_mul_right _ i6
    have m := IM.final c hok hroots (multi_IM c hok hlw hnd hroots)
    have i8 : seedsC (batchG G0 es) (incS1 O (batchG G0 es) (ib1 st es) (incSub0 (ib1 st es)) lroots lw)
        (incSub O (batchG G0 es) (ib1 st es) (incSub0 (ib1 st es))).roots ≤ n + 2 * (batchG G0 es).edgeCount :=
      seedsC_le m
    have i9 := IncLoops3C.cost_le m.fo hp (fun z hz => m.R_root z hz) hl
    have i10 := subnodesC_le hI es
    omega

/-- **Totality**, with the full rebuild (`fullrebuild=True`). -/
theorem IncRunBC.exists_full {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {pr : Fin n → List (Fin n)}
    {es : List (Fin n × Fin n)} {st : State n} (hI : Inv G0 st) (hG : G = batchG G0 es) :
    ∃ s2 c, IncRunBC G O pr es st s2 c := by
  by_cases hne : ∃ p q, q ∈ (ib1 st es).E p
  · by_cases hs : ∃ p q, ∀ p' q', q' ∈ (ib1 st es).E p' ↔ (p' = p ∧ q' = q)
    · obtain ⟨p, q, hE⟩ := hs
      have hb := bridge_of_single hI es hE
      subst hG
      obtain ⟨st2, hr⟩ := hb.run_exists
      obtain ⟨c, hc⟩ := hr.toC
      exact ⟨st2, _, IncRunBC.single hE hc⟩
    · obtain ⟨lroots, lw, hnd, hroots, hlw⟩ := exists_roots_lw (incSub O G (ib1 st es) (incAll (ib1 st es)))
      exact ⟨_, _, IncRunBC.full hne hs hnd hroots hlw⟩
  · exact ⟨_, _, IncRunBC.empty fun p q hq => hne ⟨p, q, hq⟩⟩

/-- **Totality**, with the `subgnodes` variant (`fullrebuild=False`). -/
theorem IncRunBC.exists_part {G0 G : Digraph n} {O : Oracle n} (hO : O.Good) {pr : Fin n → List (Fin n)}
    (hp : PredOK G pr) {es : List (Fin n × Fin n)} {st : State n} (hI : Inv G0 st) (hG : G = batchG G0 es) :
    ∃ s2 c, IncRunBC G O pr es st s2 c := by
  by_cases hne : ∃ p q, q ∈ (ib1 st es).E p
  · by_cases hs : ∃ p q, ∀ p' q', q' ∈ (ib1 st es).E p' ↔ (p' = p ∧ q' = q)
    · obtain ⟨p, q, hE⟩ := hs
      have hb := bridge_of_single hI es hE
      subst hG
      obtain ⟨st2, hr⟩ := hb.run_exists
      obtain ⟨c, hc⟩ := hr.toC
      exact ⟨st2, _, IncRunBC.single hE hc⟩
    · subst hG
      obtain ⟨lroots, lw, hnd, hroots, hlw⟩ :=
        exists_roots_lw (incSub O (batchG G0 es) (ib1 st es) (incSub0 (ib1 st es)))
      have m := IM.final (stage_part hI es) (hO.subOK _ _) hroots
        (multi_IM (stage_part hI es) (hO.subOK _ _) hlw hnd hroots)
      obtain ⟨s2, c, hl⟩ := IncLoops3C.exists m hp
        (incSeeds (batchG G0 es) (incSub O (batchG G0 es) (ib1 st es) (incSub0 (ib1 st es))).roots
          (incS1 O (batchG G0 es) (ib1 st es) (incSub0 (ib1 st es)) lroots lw))
      exact ⟨s2, _, IncRunBC.part hne hs hnd hroots hlw hl⟩
  · exact ⟨_, _, IncRunBC.empty fun p q hq => hne ⟨p, q, hq⟩⟩

end

end SccReach
