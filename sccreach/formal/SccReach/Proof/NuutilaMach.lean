module

public import SccReach.Proof.NuutilaRun

/-! X03b: the released iterative `nuutila_reach_scc` as a small-step machine, and its simulation of the recursive model.

The machine transcribes the released Python (`sccreach.py` lines 56-99) without recursion: `stack` is a list of frames
`(v, w, iterator)`; the modes are the control points of the `while` loop (`pop`), of the `for w in succv` loop (`scan`) and of its
`else` clause (`fin`). A halting run ends in mode `pop` with an empty stack: either the stack ran out, or the early
`return index` emptied it. The machine is deterministic (`mstep` is a function), so a halting run is unique
(`MStar.halt_unique`); `IterRun` is the outer loop `for v in succ` with one call of the machine per undiscovered vertex. -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

/-- A frame `(v, w, iterator)` of the explicit stack: `w = none` for a fresh call, `iterator` is the rest of `succ[v]`. -/
structure Frame (n : Nat) where
  v : Fin n
  w : Option (Fin n)
  it : List (Fin n)

/-- The control points of the loop body. -/
inductive Mode (n : Nat)
  | pop
  | scan (v : Fin n) (it : List (Fin n))
  | fin (v : Fin n)

/-- A configuration of the machine. -/
structure Cfg (n : Nat) where
  mode : Mode n
  stack : List (Frame n)
  st : NSt n

/-- The head of the loop body for the popped frame: `w is None` starts a call, otherwise the callee `w` returned. -/
@[expose] def resume (v : Fin n) : Option (Fin n) → NSt n → NSt n
  | none, st => discover v st
  | some w, st => retStep v w st

/-- One step of the machine; `none` when the machine has halted (`while len(stack) != 0` fails). -/
@[expose] def mstep (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) (slen : Nat) : Cfg n → Option (Cfg n)
  | ⟨.pop, [], _⟩ => none
  | ⟨.pop, fr :: K, st⟩ => some ⟨.scan fr.v fr.it, K, resume fr.v fr.w st⟩
  | ⟨.scan v [], K, st⟩ => some ⟨.fin v, K, st⟩
  | ⟨.scan v (w :: it), K, st⟩ =>
    if inS w = false then some ⟨.scan v it, K, st⟩
    else if st.dsc w = false then some ⟨.pop, ⟨w, none, adj w⟩ :: ⟨v, some w, it⟩ :: K, st⟩
    else some ⟨.scan v it, K, edgeStep v w st⟩
  | ⟨.fin v, K, st⟩ =>
    some ⟨.pop, if (finalize adj slen v st).done then [] else K, finalize adj slen v st⟩

/-- Reflexive-transitive closure of `mstep`. -/
inductive MStar (adj : Fin n → List (Fin n)) (inS : Fin n → Bool) (slen : Nat) : Cfg n → Cfg n → Prop
  | refl (c : Cfg n) : MStar adj inS slen c c
  | step {c c' c'' : Cfg n} : mstep adj inS slen c = some c' → MStar adj inS slen c' c'' → MStar adj inS slen c c''

section mstar

variable {adj : Fin n → List (Fin n)} {inS : Fin n → Bool} {slen : Nat}

theorem MStar.single {c c' : Cfg n} (h : mstep adj inS slen c = some c') : MStar adj inS slen c c' :=
  MStar.step h (MStar.refl _)

theorem MStar.trans {a b c : Cfg n} (h1 : MStar adj inS slen a b) (h2 : MStar adj inS slen b c) :
    MStar adj inS slen a c := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact MStar.step hs (ih h2)

/-- The machine is deterministic: a halting run is unique. -/
theorem MStar.halt_unique {c c1 : Cfg n} (h1 : MStar adj inS slen c c1) :
    ∀ {c2 : Cfg n}, MStar adj inS slen c c2 → mstep adj inS slen c1 = none → mstep adj inS slen c2 = none →
      c1 = c2 := by
  induction h1 with
  | refl c =>
    intro c2 h2 e1 e2
    cases h2 with
    | refl => rfl
    | step hs _ => rw [hs] at e1; exact absurd e1 (by simp)
  | step hs _ ih =>
    intro c2 h2 e1 e2
    cases h2 with
    | refl => rw [hs] at e2; exact absurd e2 (by simp)
    | step hs2 h2' =>
      rw [hs] at hs2
      cases hs2
      exact ih h2' e1 e2

end mstar

section sim

variable {P : Prob n}

/-- The callee specification for the machine: a call frame on top of any stack `K` runs to the result of the recursive
`visit`, and drops `K` when that result is the early exit. -/
@[expose] def RecM (P : Prob n) (F : Nat) : Prop :=
  ∀ w st, GInv P st → P.inS w = true → st.dsc w = false → undisc P st ≤ F → ∀ K,
    MStar P.adj P.inS P.slen ⟨.pop, ⟨w, none, P.adj w⟩ :: K, st⟩
      ⟨.pop, if (visit P.adj P.inS P.slen F w st).done then [] else K, visit P.adj P.inS P.slen F w st⟩

/-- The loop invariant after a callee returned (any outcome that is not the early exit). -/
theorem LInv.ret {st0 : NSt n} {v : Fin n} {pre : List (Fin n)} {st st1 : NSt n}
    (h : LInv P st0 v pre st) {w : Fin n} (hS : P.inS w = true) (hw : w ∈ P.adj v) (hp : Post P st w st1) :
    LInv P st0 v (pre ++ [w]) (retStep v w st1) := by
  rcases hp.c_cases with hc | hc
  · have : retStep v w st1 = lowUpd v w st1 := by unfold retStep; rw [hc]
    rw [this]
    exact h.tree_open hS hw hp hc
  · have : retStep v w st1 = { st1 with sc := w :: st1.sc } := by unfold retStep; rw [hc]
    rw [this]
    exact h.tree_root hS hw hp hc

/-- The loop invariant after an already indexed successor. -/
theorem LInv.old {st0 : NSt n} {v : Fin n} {pre : List (Fin n)} {st : NSt n}
    (h : LInv P st0 v pre st) {w : Fin n} (hS : P.inS w = true) (hw : w ∈ P.adj v) (hd : st.dsc w = true) :
    LInv P st0 v (pre ++ [w]) (edgeStep v w st) := by
  cases hc : st.cr w with
  | none =>
    have : edgeStep v w st = lowUpd v w st := by unfold edgeStep; rw [hc]
    rw [this]
    exact h.edge_none hS hw ((h.g.s_mem w).2 ⟨hd, hc⟩)
  | some y =>
    by_cases hf : st.idx v < st.idx w
    · have : edgeStep v w st = st := by simp [edgeStep, hc, hf]
      rw [this]
      exact h.edge_fwd hd hc hf
    · have : edgeStep v w st = { st with sc := y :: st.sc } := by simp [edgeStep, hc, hf]
      rw [this]
      exact h.edge_push hS hw hd hc

/-- The `for w in succv` loop of the machine simulates `loopW`. -/
theorem loopM_spec {st0 : NSt n} {v : Fin n} {F : Nat} (hr : RecM P F) (hu : undisc P st0 ≤ F + 1) :
    ∀ (L pre : List (Fin n)) (st : NSt n), LInv P st0 v pre st → pre ++ L = P.adj v → ∀ K,
      MStar P.adj P.inS P.slen ⟨.scan v L, K, st⟩
        ⟨.pop, if (loopW P.adj P.inS P.slen (visit P.adj P.inS P.slen F) v L st).done then [] else K,
          loopW P.adj P.inS P.slen (visit P.adj P.inS P.slen F) v L st⟩
  | [], pre, st, h, hpre, K =>
    MStar.step (by rfl) (MStar.single (by rfl))
  | w :: L, pre, st, h, hpre, K => by
    have hw : w ∈ P.adj v := by
      rw [← hpre]
      exact List.mem_append_right _ List.mem_cons_self
    have hpre' : (pre ++ [w]) ++ L = P.adj v := by simpa [List.append_assoc] using hpre
    have hust : undisc P st ≤ F := by
      have := undisc_ext h.ext h.v_new h.v_dsc (h.g.dsc_inS v h.v_dsc)
      omega
    by_cases hS : P.inS w = false
    · have hl : loopW P.adj P.inS P.slen (visit P.adj P.inS P.slen F) v (w :: L) st =
          loopW P.adj P.inS P.slen (visit P.adj P.inS P.slen F) v L st := by
        simp only [loopW, if_pos hS]
      rw [hl]
      refine MStar.step ?_ (loopM_spec hr hu L (pre ++ [w]) st (h.skip hS) hpre' K)
      simp [mstep, hS]
    · have hS' : P.inS w = true := by
        cases hh : P.inS w
        · exact absurd hh hS
        · rfl
      by_cases hd : st.dsc w = false
      · have hout := visit_spec F w st h.g hS' hd hust
        have hcall := hr w st h.g hS' hd hust (⟨v, some w, L⟩ :: K)
        have hstep : mstep P.adj P.inS P.slen ⟨.scan v (w :: L), K, st⟩ =
            some ⟨.pop, ⟨w, none, P.adj w⟩ :: ⟨v, some w, L⟩ :: K, st⟩ := by
          simp [mstep, hS, hd]
        have hl : loopW P.adj P.inS P.slen (visit P.adj P.inS P.slen F) v (w :: L) st =
            (if (visit P.adj P.inS P.slen F w st).done then visit P.adj P.inS P.slen F w st
             else loopW P.adj P.inS P.slen (visit P.adj P.inS P.slen F) v L
               (retStep v w (visit P.adj P.inS P.slen F w st))) := by
          simp only [loopW, if_neg hS, if_pos hd]
        rw [hl]
        refine MStar.step hstep ?_
        rcases hout with ⟨hdn, hp⟩ | ⟨hdn, hf, ha⟩
        · simp only [hdn, Bool.false_eq_true, ite_false] at hcall ⊢
          refine hcall.trans (MStar.step (c' := ⟨.scan v L, K, retStep v w (visit P.adj P.inS P.slen F w st)⟩) ?_ ?_)
          · exact (rfl : mstep P.adj P.inS P.slen
              ⟨.pop, ⟨v, some w, L⟩ :: K, visit P.adj P.inS P.slen F w st⟩ =
              some ⟨.scan v L, K, retStep v w (visit P.adj P.inS P.slen F w st)⟩)
          · exact loopM_spec hr hu L (pre ++ [w]) _ (h.ret hS' hw hp) hpre' K
        · simp only [hdn, ite_true] at hcall ⊢
          exact hcall
      · have hd' : st.dsc w = true := by
          cases hh : st.dsc w
          · exact absurd hh hd
          · rfl
        have hl : loopW P.adj P.inS P.slen (visit P.adj P.inS P.slen F) v (w :: L) st =
            loopW P.adj P.inS P.slen (visit P.adj P.inS P.slen F) v L (edgeStep v w st) := by
          simp only [loopW, if_neg hS, if_neg hd]
        rw [hl]
        refine MStar.step ?_ (loopM_spec hr hu L (pre ++ [w]) _ (h.old hS' hw hd') hpre' K)
        simp [mstep, hS, hd]

/-- A call frame runs to the result of the recursive `visit`. -/
theorem callM_spec : ∀ (F : Nat) (v : Fin n) (st : NSt n), GInv P st → P.inS v = true → st.dsc v = false →
    undisc P st ≤ F → ∀ K,
      MStar P.adj P.inS P.slen ⟨.pop, ⟨v, none, P.adj v⟩ :: K, st⟩
        ⟨.pop, if (visit P.adj P.inS P.slen F v st).done then [] else K, visit P.adj P.inS P.slen F v st⟩
  | 0, v, st, _, hS, hd, hu, K => by
    have := undisc_pos hd hS
    omega
  | F + 1, v, st, g, hS, hd, hu, K => by
    refine MStar.step (c' := ⟨.scan v (P.adj v), K, discover v st⟩) (by rfl) ?_
    exact loopM_spec (st0 := st) (v := v) (F := F)
      (fun w st' g' hS' hd' hu' K' => callM_spec F w st' g' hS' hd' hu' K') hu (P.adj v) [] _
      (LInv.init g v hd hS) (by simp) K

end sim

/-- The outer loop `for v in succ: if (subg is None or v in subg) and not v in indexes: index = nuutila(v, index)`, with
one halting run of the machine per call. -/
inductive IterRun (P : Prob n) : List (Fin n) → NSt n → NSt n → Prop
  | nil {st : NSt n} : IterRun P [] st st
  | skip {v : Fin n} {vs : List (Fin n)} {st st' : NSt n} :
      ¬ (P.inS v = true ∧ st.dsc v = false) → IterRun P vs st st' → IterRun P (v :: vs) st st'
  | call {v : Fin n} {vs : List (Fin n)} {st st1 st' : NSt n} :
      (P.inS v = true ∧ st.dsc v = false) →
      MStar P.adj P.inS P.slen ⟨.pop, [⟨v, none, P.adj v⟩], st⟩ ⟨.pop, [], st1⟩ →
      IterRun P vs st1 st' → IterRun P (v :: vs) st st'

/-- The released algorithm is a function: any two complete runs agree. -/
theorem IterRun.unique {P : Prob n} {vs : List (Fin n)} {st a : NSt n} (h1 : IterRun P vs st a) :
    ∀ {b : NSt n}, IterRun P vs st b → a = b := by
  induction h1 with
  | nil =>
    intro b h2
    cases h2
    rfl
  | skip hc _ ih =>
    intro b h2
    cases h2 with
    | skip _ h2' => exact ih h2'
    | call hc' _ _ => exact absurd hc' hc
  | call hc m1 _ ih =>
    intro b h2
    cases h2 with
    | skip hc' _ => exact absurd hc hc'
    | call _ m2 h2' =>
      have := MStar.halt_unique m1 m2 rfl rfl
      cases this
      exact ih h2'

/-- After a call from a state with empty stacks: again empty stacks, or the early exit. -/
theorem visit_inv {P : Prob n} {v : Fin n} {st : NSt n} (hri : RI P st) (hc : P.inS v = true ∧ st.dsc v = false) :
    RI P (visit P.adj P.inS P.slen (n + 1) v st) ∨ Dn P (visit P.adj P.inS P.slen (n + 1) v st) := by
  have hout := visit_spec (n + 1) v st hri.1 hc.1 hc.2 (Nat.le_trans (undisc_le P st) (Nat.le_succ n))
  rcases hout with ⟨_, hp⟩ | hD
  · have hnc := hp.no_open hri.2.1
    have hcr : (visit P.adj P.inS P.slen (n + 1) v st).cr v = some v := by
      rcases hp.c_cases with h0 | h0
      · exact absurd h0 hnc
      · exact h0
    obtain ⟨hs1, hsc1⟩ := hp.root_case hcr
    exact Or.inl ⟨hp.g, by rw [hs1, hri.2.1], by rw [hsc1, hri.2.2]⟩
  · exact Or.inr hD

/-- The iterative algorithm halts on every input, with the result of the recursive model. -/
theorem iterRun_exists {P : Prob n} :
    ∀ (vs : List (Fin n)) (st : NSt n), RI P st ∨ Dn P st →
      IterRun P vs st (runAll P.adj P.inS P.slen (n + 1) vs st)
  | [], st, _ => IterRun.nil
  | v :: vs, st, hinv => by
    by_cases hc : P.inS v = true ∧ st.dsc v = false
    · have hri : RI P st := by
        rcases hinv with h | h
        · exact h
        · have := h.2.2 v hc.1
          rw [hc.2] at this
          exact absurd this (by simp)
      have hl : runAll P.adj P.inS P.slen (n + 1) (v :: vs) st =
          runAll P.adj P.inS P.slen (n + 1) vs (visit P.adj P.inS P.slen (n + 1) v st) := by
        simp only [runAll, if_pos hc]
      rw [hl]
      have hm := callM_spec (P := P) (n + 1) v st hri.1 hc.1 hc.2
        (Nat.le_trans (undisc_le P st) (Nat.le_succ n)) []
      have hm' : MStar P.adj P.inS P.slen ⟨.pop, [⟨v, none, P.adj v⟩], st⟩
          ⟨.pop, [], visit P.adj P.inS P.slen (n + 1) v st⟩ := by
        have e : (if (visit P.adj P.inS P.slen (n + 1) v st).done then ([] : List (Frame n)) else []) = [] :=
          ite_self _
        rw [e] at hm
        exact hm
      exact IterRun.call hc hm' (iterRun_exists vs _ (visit_inv hri hc))
    · have hl : runAll P.adj P.inS P.slen (n + 1) (v :: vs) st =
          runAll P.adj P.inS P.slen (n + 1) vs st := by
        simp only [runAll, if_neg hc]
      rw [hl]
      exact IterRun.skip hc (iterRun_exists vs st hinv)

/-- The released iterative `nuutila_reach_scc` halts, and every halting run produces a final state, whatever the order of the
keys of `succ` (a list of all vertices). -/
theorem iter_final {P : Prob n} (order : List (Fin n)) (hord : ∀ u, u ∈ order) :
    (∃ st', IterRun P order (NSt.init n) st') ∧ ∀ st', IterRun P order (NSt.init n) st' → Final P st' := by
  have hex := iterRun_exists (P := P) order (NSt.init n) (Or.inl ⟨GInv.init P, rfl, rfl⟩)
  refine ⟨⟨_, hex⟩, fun st' h => ?_⟩
  rw [← hex.unique h]
  exact runAll_final P order hord

end Nuutila

end

end SccReach
