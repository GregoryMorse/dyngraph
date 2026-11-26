module

public import SccReach.Basic.SCC

/-! X03: the released `nuutila_reach_scc` (identical to the ICAI2026 tag), as a functional model.

The released function simulates the recursion `index = nuutila(w, index)` (its comment) by an explicit stack of triples
`(v, w, iterator)`. We model the recursion itself: the stack of frames is the call stack, a frame `(v, w, it)` with
`w is not None` is the point where the callee `w` has returned, `it` is the remaining list of successors. The early
`return index` is the flag `done` (it leaves all frames at once). Python dictionaries and sets are total functions on `Fin n`
(`cr w = none` is `w not in croot`, `rt v` is `v in sccs`); `s` and `sc` are lists with the top of the Python list first.
`slen` is `len(subg)` and `inS` the membership test `w in subg`. -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

/-- Point update of a function on vertices. -/
@[expose] def upd {α : Type} (f : Fin n → α) (a : Fin n) (b : α) : Fin n → α :=
  fun x => if x = a then b else f x

@[simp] theorem upd_same {α : Type} (f : Fin n → α) (a : Fin n) (b : α) : upd f a b a = b := by
  simp [upd]

theorem upd_ne {α : Type} (f : Fin n → α) {a x : Fin n} (b : α) (h : x ≠ a) : upd f a b x = f x := by
  simp [upd, h]

/-- The mutable state: `index`, `indexes` (`dsc`, `idx`), `lowlink`, `stackheight`, `croot`, `s`, `sc`, `sccs` (`rt`, `comp`),
`reach` (`rch`) and the early-exit flag. -/
structure NSt (n : Nat) where
  cnt : Nat
  dsc : Fin n → Bool
  idx : Fin n → Nat
  low : Fin n → Fin n
  ht : Fin n → Nat
  cr : Fin n → Option (Fin n)
  s : List (Fin n)
  sc : List (Fin n)
  rt : Fin n → Bool
  comp : Fin n → Fin n → Bool
  rch : Fin n → Fin n → Bool
  done : Bool

@[expose] def NSt.init (n : Nat) : NSt n where
  cnt := 0
  dsc := fun _ => false
  idx := fun _ => 0
  low := fun v => v
  ht := fun _ => 0
  cr := fun _ => none
  s := []
  sc := []
  rt := fun _ => false
  comp := fun _ _ => false
  rch := fun _ _ => false
  done := false

/-- `indexes[v], lowlink[v] = index, v; stackheight[v] = len(sc); index += 1; s.append(v)`. -/
@[expose] def discover (v : Fin n) (st : NSt n) : NSt n :=
  { st with cnt := st.cnt + 1, dsc := upd st.dsc v true, idx := upd st.idx v st.cnt, low := upd st.low v v,
            ht := upd st.ht v st.sc.length, s := v :: st.s }

/-- `if indexes[lowlink[w]] < indexes[lowlink[v]]: lowlink[v] = lowlink[w]`. -/
@[expose] def lowUpd (v w : Fin n) (st : NSt n) : NSt n :=
  if st.idx (st.low w) < st.idx (st.low v) then { st with low := upd st.low v (st.low w) } else st

/-- Resumption after the callee `w` returned: `elif not w in croot: lowUpd else: sc.append(croot[w])`. -/
@[expose] def retStep (v w : Fin n) (st : NSt n) : NSt n :=
  match st.cr w with
  | none => lowUpd v w st
  | some y => { st with sc := y :: st.sc }

/-- An already indexed successor `w` of `v`: `forward_edge = indexes[v] < indexes[w]`, then the update or the push. -/
@[expose] def edgeStep (v w : Fin n) (st : NSt n) : NSt n :=
  match st.cr w with
  | none => lowUpd v w st
  | some y => if st.idx v < st.idx w then st else { st with sc := y :: st.sc }

/-- Pop `s` down to and including `v`: the component and the remainder. -/
@[expose] def popUntil (v : Fin n) : List (Fin n) → List (Fin n) × List (Fin n)
  | [] => ([], [])
  | x :: t => if x = v then ([x], t) else ((x :: (popUntil v t).1), (popUntil v t).2)

/-- `if not x in reach[v]: reach[v] |= reach[x]; reach[v] |= sccs[x]`. -/
@[expose] def absorb (v y : Fin n) (st : NSt n) : NSt n :=
  if st.rch v y = true then st
  else { st with rch := upd st.rch v (fun t => st.rch v t || st.rch y t || st.comp y t) }

/-- `for x in sorted(l, reverse=True, key=lambda y: indexes[y])`. -/
@[expose] def absorbAll (v : Fin n) (ys : List (Fin n)) (st : NSt n) : NSt n :=
  ys.foldl (fun st y => absorb v y st) st

/-- `while len(sc) != stackheight[v]: x = sc.pop(); l.add(x); for ...` (fuel: the number of pops). -/
@[expose] def mergeLoop (v : Fin n) : Nat → List (Fin n) → NSt n → NSt n
  | 0, _, st => st
  | k + 1, l, st =>
    match st.sc with
    | [] => st
    | x :: t =>
      let l' := l.insert x
      mergeLoop v k l' (absorbAll v (l'.mergeSort (fun a b => decide (st.idx b ≤ st.idx a))) { st with sc := t })

/-- The popped entries as the Python set `l` (`l.add(x)` for every `x = sc.pop()`). -/
@[expose] def popSet (Y : List (Fin n)) : List (Fin n) := Y.foldl (fun l x => l.insert x) []

/-- The merging loop of the repaired `nuutila_reach_scc` (erratum E29): the `for x in sorted(l, ...)` loop is outside the
`while len(sc) != stackheight[v]` loop, so the popped set is sorted and tested once. `mergeLoop` above is the loop of the
ICAI2026 tag, which sorts and tests the accumulated set after every pop (`NuutilaCost.lean`). -/
@[expose] def mergeFix (v : Fin n) (k : Nat) (st : NSt n) : NSt n :=
  absorbAll v ((popSet (st.sc.take k)).mergeSort (fun a b => decide (st.idx b ≤ st.idx a))) { st with sc := st.sc.drop k }

/-- The end of the loop over the successors of `v`: the component is complete if `lowlink[v] == v`. -/
@[expose] def finalize (adj : Fin n → List (Fin n)) (slen : Nat) (v : Fin n) (st : NSt n) : NSt n :=
  if st.low v = v then
    let selfl := (match st.s with | [] => true | x :: _ => decide (x ≠ v)) || decide (v ∈ adj v)
    let p := popUntil v st.s
    let st1 : NSt n :=
      { st with s := p.2, rt := upd st.rt v true, comp := upd st.comp v (fun x => decide (x ∈ p.1)),
                rch := upd st.rch v (fun x => selfl && decide (x ∈ p.1)) }
    if p.1.length = slen then { st1 with done := true }
    else
      mergeFix v (st1.sc.length - st1.ht v)
        { st1 with cr := fun x => if x ∈ p.1 then some v else st1.cr x }
  else st

/-- The loop `for w in succv` of the frame of `v`; `rec` is the callee. -/
@[expose] def loopW (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) (slen : Nat)
    (rec : Fin n → NSt n → NSt n) (v : Fin n) : List (Fin n) → NSt n → NSt n
  | [], st => finalize adj slen v st
  | w :: L, st =>
    if inS w = false then loopW adj inS slen rec v L st
    else if st.dsc w = false then
      (let st1 := rec w st
       if st1.done then st1 else loopW adj inS slen rec v L (retStep v w st1))
    else loopW adj inS slen rec v L (edgeStep v w st)

/-- `nuutila(v, index)` with a recursion depth bound (never exhausted, see `visit_spec`). -/
@[expose] def visit (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) (slen : Nat) :
    Nat → Fin n → NSt n → NSt n
  | 0, _, st => st
  | f + 1, v, st => loopW adj inS slen (visit adj inS slen f) v (adj v) (discover v st)

/-- `for v in succ: if v in subg and not v in indexes: nuutila(v, index)`. -/
@[expose] def runAll (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) (slen : Nat) (f : Nat) :
    List (Fin n) → NSt n → NSt n
  | [], st => st
  | v :: vs, st =>
    runAll adj inS slen f vs (if inS v = true ∧ st.dsc v = false then visit adj inS slen f v st else st)

/-- The size of `subg`. -/
@[expose] def sizeOf' (inS : Fin n → Bool) : Nat := ((List.finRange n).filter inS).length

/-- `nuutila_reach_scc(succ, subg)`. -/
@[expose] def nuutila (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) : NSt n :=
  runAll adj inS (sizeOf' inS) (n + 1) (List.finRange n) (NSt.init n)

end Nuutila

end

end SccReach
