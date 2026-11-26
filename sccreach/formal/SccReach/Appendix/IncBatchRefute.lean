module

public import SccReach.Basic.Closure
public import SccReach.Spec.State

/-! X04: the released incremental batch `do_inc_batch_reach_scc` (identical to the ICAI2026 tag) is not correct.

`incBatchComp` is a line-by-line, computable port of the released function for a batch in which every edge closes a cycle
(`xcomp in reach[ycomp]`, so `edgesprop` is empty and neither `fullrebuild` branch is entered; two such edges, so the
single-edge shortcut is not taken): the loop over `edgescomp` with the merging of the components on the cycle, followed by
the propagation to the ancestors (`allpreds`, `visited`, `reachFrom`, `reach[v] |= sccs[z]`). The iteration orders of the
Python sets are the ascending order of CPython for small integers; both orders of the two batch edges are checked. The
search of `visited` and `reachFrom` is evaluated by its specification (ancestor closure; `v` reaches `z` by a path of length
`>= 1` between members), as in `DecPass.lean`.

Two defects, each on a graph with five vertices that is acyclic before the batch (`evidence/X04/inc_batch_counterexamples.py`
runs the released Python on the same inputs and its output agrees with the evaluation below):
* example A: the ancestors of the merged component receive `sccs[z]` but not `reach[z]` (`reach[v] |= sccs[z]` at the end
  of the released function), so a vertex that reached one merged vertex misses what the other merged vertices reach;
* example B: a cycle through two batch edges is not detected, because every edge is tested against the reachability of the
  graph before the batch (`xcomp in reach[ycomp]`) and merged components are not re-examined, so the components of the
  cycle are only merged pairwise.
In both examples the resulting state violates `Inv` for the new graph (`not_inv_A_*`, `not_inv_B_*`). -/

namespace SccReach.Appendix.IncBatchRefute

public section

open Digraph

variable {n : Nat}

/-- A computable state: `find`, the keys of `sccs`/`reach`, and the two dictionaries as Boolean matrices. -/
structure CS (n : Nat) where
  find : Fin n → Fin n
  dom : Fin n → Bool
  scc : Fin n → Fin n → Bool
  reach : Fin n → Fin n → Bool

@[expose] def CS.toState (s : CS n) : State n where
  find := s.find
  dom := VSet.ofPred fun r => s.dom r = true
  scc := fun r => VSet.ofPred fun w => s.scc r w = true
  reach := fun r => VSet.ofPred fun w => s.reach r w = true

/-- `djs_scc.find(x) if not x in sccs else x`. -/
@[expose] def compOf (s : CS n) (x : Fin n) : Fin n := if s.dom x then x else s.find x

/-- `djs_scc.union(a, b, True)` on the root map: the class of `b` joins the class of `a`. -/
@[expose] def CS.union (s : CS n) (a b : Fin n) : CS n :=
  { s with find := fun w => if s.find w = s.find b then s.find a else s.find w }

/-- `d[q] |= add` on a dictionary of sets. -/
@[expose] def orRow (f : Fin n → Fin n → Bool) (q : Fin n) (add : Fin n → Bool) : Fin n → Fin n → Bool :=
  fun r w => if r = q then f r w || add w else f r w

/-- One iteration of `for comp in reach[ycomp]` of the released loop. -/
@[expose] def mergeStep (xc yc : Fin n) (acc : CS n × (Fin n → Bool)) (comp : Fin n) : CS n × (Fin n → Bool) :=
  if (!acc.1.dom comp) || comp == xc || !(acc.1.reach comp xc) then acc
  else
    let t1 := acc.1.union xc comp
    let t2 : CS n := { t1 with scc := orRow t1.scc xc (acc.1.scc comp) }
    let t3 : CS n := if comp == yc then t2 else { t2 with reach := orRow t2.reach xc (acc.1.reach comp) }
    ({ t3 with dom := fun q => if q == comp then false else t3.dom q }, fun w => if w == comp then false else acc.2 w)

/-- One edge `(x, y)` of the loop over `edgescomp`. -/
@[expose] def edgeStep (acc : CS n × (Fin n → Bool)) (e : Fin n × Fin n) : CS n × (Fin n → Bool) :=
  let xc := compOf acc.1 e.1
  let yc := compOf acc.1 e.2
  if xc == yc then acc
  else
    let reachY : Fin n → Bool := fun w => acc.1.reach yc w || w == yc
    let s1 : CS n := { acc.1 with reach := fun r w =>
      if r == yc then (reachY w) else (if r == xc then (acc.1.reach xc w || reachY w) else acc.1.reach r w) }
    (List.finRange n).foldl (fun a comp => if reachY comp then mergeStep xc yc a comp else a)
      (s1, fun w => acc.2 w || w == xc)

/-- The set `allpreds` before the `while` loop. -/
@[expose] def seeds (adj : Mat n) (s : CS n) (reachset : Fin n → Bool) : Fin n → Bool := fun c =>
  (List.finRange n).any fun xc => reachset xc && (List.finRange n).any fun w => s.scc xc w &&
    (List.finRange n).any fun z => adj z w && !(s.scc xc z) && s.find z == c

/-- One round of the `while` loop's closure. -/
@[expose] def visStep (adj : Mat n) (s : CS n) (vis : Fin n → Bool) : Fin n → Bool := fun c =>
  vis c || (List.finRange n).any fun v => vis v && (List.finRange n).any fun w => s.scc v w &&
    (List.finRange n).any fun z => adj z w && !(s.scc v z) && s.find z == c

/-- `visited`: the closure of `allpreds` (n rounds reach the fixed point). -/
@[expose] def visited (adj : Mat n) (s : CS n) (reachset : Fin n → Bool) : Fin n → Bool :=
  (List.range n).foldl (fun vis _ => visStep adj s vis) (seeds adj s reachset)

/-- `v in reachFrom[z]`: `v` is visited and reaches `z` (members) by a path of length `>= 1`. -/
@[expose] def reachFrom (adj : Mat n) (s : CS n) (vis : Fin n → Bool) (z v : Fin n) : Bool :=
  vis v && (List.finRange n).any fun a => s.find a == v && (List.finRange n).any fun b =>
    s.find b == z && warshall adj a b

/-- The final loop `for v in visited: for z in reachset: if v in reachFrom[z]: reach[v] |= sccs[z]`. -/
@[expose] def finalProp (adj : Mat n) (s : CS n) (reachset : Fin n → Bool) : CS n :=
  let vis := visited adj s reachset
  { s with reach := fun r w =>
      s.reach r w || (vis r && (List.finRange n).any fun z => reachset z && reachFrom adj s vis z r && s.scc z w) }

/-- `do_inc_batch_reach_scc` for a batch whose edges all close a cycle; `adj` is the graph after the batch
(`succ`/`pred` are updated before the call), `edges` the order in which the set `edgescomp` is iterated. -/
@[expose] def incBatchComp (adj : Mat n) (s : CS n) (edges : List (Fin n × Fin n)) : CS n :=
  let r := edges.foldl edgeStep (s, fun _ => false)
  finalProp adj r.1 r.2

/-- The state of an acyclic graph: singletons, `reach` the closure. -/
@[expose] def initCS (adj : Mat n) : CS n where
  find := fun v => v
  dom := fun _ => true
  scc := fun r w => r == w
  reach := fun r w => warshall adj r w

theorem initCS_inv (adj : Mat n) (hac : ∀ v, warshall adj v v = false) : Inv (ofMat adj) (initCS adj).toState := by
  have hsame : ∀ v w, (ofMat adj).SameSCC v w ↔ v = w := by
    intro v w
    constructor
    · rintro (h | ⟨p, q⟩)
      · exact h
      · have := (warshall_iff adj v v).2 (p.trans q)
        rw [hac v] at this
        exact absurd this (by decide)
    · intro h
      exact Or.inl h
  refine ⟨fun v => rfl, ?_, ?_, ?_, ?_⟩
  · intro r
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · intro v w
    exact (hsame v w).symm.trans (by exact Iff.rfl)
  · intro r _ w
    show (r == w) = true ↔ w = r
    constructor
    · intro h; exact (eq_of_beq h).symm
    · intro h; subst h; exact beq_self_eq_true _
  · intro r _ w
    show warshall adj r w = true ↔ ∃ v, v = r ∧ (ofMat adj).Reaches v w
    constructor
    · intro h; exact ⟨r, rfl, (warshall_iff adj r w).1 h⟩
    · rintro ⟨v, rfl, h⟩; exact (warshall_iff adj v w).2 h

/-! ### Example A -/

@[expose] def baseA : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (4, 1)]
@[expose] def batchA : List (Fin 5 × Fin 5) := [(1, 0), (2, 0)]
@[expose] def adj0A : Mat 5 := fun i j => baseA.contains (i.val, j.val)
@[expose] def adj1A : Mat 5 := fun i j => (baseA ++ [(1, 0), (2, 0)]).contains (i.val, j.val)

theorem acyclic0A : ∀ v, warshall adj0A v v = false := by decide

/-- The state before the batch is valid. -/
theorem inv0_A : Inv (ofMat adj0A) (initCS adj0A).toState := initCS_inv adj0A acyclic0A

/-- The released function on example A agrees with the output of the released Python
(`find = [2,2,2,3,4]`, `reach[2] = {0,1,2,3}`, `reach[3] = {}`, `reach[4] = {0,1,2}`). -/
theorem result_A_matches :
    (List.finRange 5).map (incBatchComp adj1A (initCS adj0A) batchA).find = [2, 2, 2, 3, 4] ∧
    (List.finRange 5).map (fun w => (incBatchComp adj1A (initCS adj0A) batchA).reach 2 w) = [true, true, true, true, false] ∧
    (List.finRange 5).map (fun w => (incBatchComp adj1A (initCS adj0A) batchA).reach 4 w) = [true, true, true, false, false] := by
  decide

theorem not_inv_A_order1 : ¬ Inv (ofMat adj1A) (incBatchComp adj1A (initCS adj0A) batchA).toState := by
  intro h
  have hd : (4 : Fin 5) ∈ (incBatchComp adj1A (initCS adj0A) batchA).toState.dom := by
    show (incBatchComp adj1A (initCS adj0A) batchA).dom 4 = true
    decide
  have hf : (incBatchComp adj1A (initCS adj0A) batchA).toState.find 4 = 4 := by
    show (incBatchComp adj1A (initCS adj0A) batchA).find 4 = 4
    decide
  have hr : (ofMat adj1A).Reaches 4 3 := (warshall_iff adj1A 4 3).1 (by decide)
  have h1 : (incBatchComp adj1A (initCS adj0A) batchA).reach 4 3 = true :=
    (h.reach_eq 4 hd 3).2 ⟨4, hf, hr⟩
  have h2 : (incBatchComp adj1A (initCS adj0A) batchA).reach 4 3 = false := by decide
  rw [h2] at h1
  exact Bool.false_ne_true h1

theorem not_inv_A_order2 :
    ¬ Inv (ofMat adj1A) (incBatchComp adj1A (initCS adj0A) [(2, 0), (1, 0)]).toState := by
  intro h
  have hd : (4 : Fin 5) ∈ (incBatchComp adj1A (initCS adj0A) [(2, 0), (1, 0)]).toState.dom := by
    show (incBatchComp adj1A (initCS adj0A) [(2, 0), (1, 0)]).dom 4 = true
    decide
  have hf : (incBatchComp adj1A (initCS adj0A) [(2, 0), (1, 0)]).toState.find 4 = 4 := by
    show (incBatchComp adj1A (initCS adj0A) [(2, 0), (1, 0)]).find 4 = 4
    decide
  have hr : (ofMat adj1A).Reaches 4 3 := (warshall_iff adj1A 4 3).1 (by decide)
  have h1 : (incBatchComp adj1A (initCS adj0A) [(2, 0), (1, 0)]).reach 4 3 = true :=
    (h.reach_eq 4 hd 3).2 ⟨4, hf, hr⟩
  have h2 : (incBatchComp adj1A (initCS adj0A) [(2, 0), (1, 0)]).reach 4 3 = false := by decide
  rw [h2] at h1
  exact Bool.false_ne_true h1

/-! ### Example B -/

@[expose] def baseB : List (Nat × Nat) := [(1, 3), (1, 4), (2, 0), (2, 4), (3, 0)]
@[expose] def batchB : List (Fin 5 × Fin 5) := [(0, 2), (4, 1)]
@[expose] def adj0B : Mat 5 := fun i j => baseB.contains (i.val, j.val)
@[expose] def adj1B : Mat 5 := fun i j => (baseB ++ [(0, 2), (4, 1)]).contains (i.val, j.val)

theorem acyclic0B : ∀ v, warshall adj0B v v = false := by decide

theorem inv0_B : Inv (ofMat adj0B) (initCS adj0B).toState := initCS_inv adj0B acyclic0B

/-- Agrees with the released Python: `find = [4,4,4,3,4]`, `sccs[4] = {0,1,2,4}`, `sccs[3] = {3}`. -/
theorem result_B_matches :
    (List.finRange 5).map (incBatchComp adj1B (initCS adj0B) batchB).find = [4, 4, 4, 3, 4] ∧
    (List.finRange 5).map (fun w => (incBatchComp adj1B (initCS adj0B) batchB).scc 4 w) = [true, true, true, false, true] := by
  decide

/-- Vertices `0` and `3` lie on a common cycle of the new graph. -/
theorem sameSCC_B : (ofMat adj1B).SameSCC 3 0 :=
  Or.inr ⟨(warshall_iff adj1B 3 0).1 (by decide), (warshall_iff adj1B 0 3).1 (by decide)⟩

theorem not_inv_B_order1 : ¬ Inv (ofMat adj1B) (incBatchComp adj1B (initCS adj0B) batchB).toState := by
  intro h
  have := (h.find_same 3 0).2 sameSCC_B
  revert this
  decide

theorem not_inv_B_order2 :
    ¬ Inv (ofMat adj1B) (incBatchComp adj1B (initCS adj0B) [(4, 1), (0, 2)]).toState := by
  intro h
  have := (h.find_same 3 0).2 sameSCC_B
  revert this
  decide

end

end SccReach.Appendix.IncBatchRefute
