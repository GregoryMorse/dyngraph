module

public import SccReach.Proof.NuutilaDef

/-! X03: the invariants of the model of `nuutila_reach_scc` (definitions and their basic API).

`GInv` holds in every state between the steps (Tarjan's structure: indexes, stack, lowlinks, finished components and their
exact `sccs`/`reach`); `Ext st0 st1` says that `st1` is an extension of `st0` by the work of a call; `LInv` is the loop
invariant of one frame; `Post` is the postcondition of a call (the frame property). -/

namespace SccReach

public section

namespace Nuutila

variable {n : Nat}

/-- The data of one call: the successor lists and the membership test of `subg`. -/
structure Prob (n : Nat) where
  adj : Fin n → List (Fin n)
  inS : Fin n → Bool
  /-- `len(subg)`, or a number above `n` when `subg is None` (the test `len(subg) == len(sccs[v])` never holds then). -/
  slen : Nat
  slen_ok : slen = sizeOf' inS ∨ n < slen

namespace Prob

/-- The graph that the algorithm explores: edges of `adj` between members of `subg`. -/
@[expose] def gr (P : Prob n) : Digraph n := fun u => VSet.ofPred fun w => P.inS u = true ∧ P.inS w = true ∧ w ∈ P.adj u

theorem edge_iff (P : Prob n) (u w : Fin n) : P.gr.Edge u w ↔ P.inS u = true ∧ P.inS w = true ∧ w ∈ P.adj u := Iff.rfl

end Prob

/-- The top `|sc| - h` entries of `sc` (those pushed since the stack height was `h`). -/
@[expose] def seg (sc : List (Fin n)) (h : Nat) : List (Fin n) := sc.take (sc.length - h)

/-- `sccs[e] | reach[e]`. -/
@[expose] def Tset (st : NSt n) (e t : Fin n) : Prop := st.comp e t = true ∨ st.rch e t = true

/-- `t` lies in `sccs[e] | reach[e]` for an entry `e` pushed since the stack height was `h`. -/
@[expose] def cov (st : NSt n) (h : Nat) (t : Fin n) : Prop := ∃ e ∈ seg st.sc h, Tset st e t

/-- Global invariant, between all steps. -/
structure GInv (P : Prob n) (st : NSt n) : Prop where
  done_false : st.done = false
  dsc_inS : ∀ u, st.dsc u = true → P.inS u = true
  idx_lt : ∀ u, st.dsc u = true → st.idx u < st.cnt
  idx_inj : ∀ a b, st.dsc a = true → st.dsc b = true → st.idx a = st.idx b → a = b
  s_nodup : st.s.Nodup
  s_sorted : st.s.Pairwise (fun a b => st.idx b < st.idx a)
  s_mem : ∀ u, u ∈ st.s ↔ st.dsc u = true ∧ st.cr u = none
  low_mem : ∀ u ∈ st.s, st.low u ∈ st.s
  low_idx : ∀ u ∈ st.s, st.idx (st.low u) ≤ st.idx u
  low_reach : ∀ u ∈ st.s, P.gr.ReachesRefl u (st.low u)
  cr_dsc : ∀ x y, st.cr x = some y → st.dsc x = true
  cr_root : ∀ x y, st.cr x = some y → st.rt y = true
  rt_cr : ∀ y, st.rt y = true → st.cr y = some y
  cr_scc : ∀ y, st.rt y = true → ∀ z, st.cr z = some y ↔ (P.inS z = true ∧ P.gr.SameSCC y z)
  comp_eq : ∀ y, st.rt y = true → ∀ z, st.comp y z = true ↔ st.cr z = some y
  rch_eq : ∀ y, st.rt y = true → ∀ t, st.rch y t = true ↔ P.gr.Reaches y t
  fin_closed : ∀ x w, st.cr x ≠ none → P.gr.Edge x w → st.cr w ≠ none
  sc_rt : ∀ e ∈ st.sc, st.rt e = true

/-- `st1` extends `st0` by the work of a call (vertices of `st0` keep their data; new stack entries are on top). -/
structure Ext (st0 st1 : NSt n) : Prop where
  cnt_le : st0.cnt ≤ st1.cnt
  dsc_mono : ∀ u, st0.dsc u = true →
    st1.dsc u = true ∧ st1.idx u = st0.idx u ∧ st1.low u = st0.low u ∧ st1.ht u = st0.ht u
  new_idx : ∀ u, st1.dsc u = true → st0.dsc u = false → st0.cnt ≤ st1.idx u
  s_ext : ∃ X, st1.s = X ++ st0.s ∧ ∀ x ∈ X, st0.dsc x = false
  sc_ext : ∃ Y, st1.sc = Y ++ st0.sc
  cr_old : ∀ u, st0.cr u ≠ none → st1.cr u = st0.cr u
  rt_old : ∀ y, st0.rt y = true → st1.rt y = true ∧ (∀ z, st1.comp y z = st0.comp y z) ∧ (∀ z, st1.rch y z = st0.rch y z)

/-- The component of the call `v` is below all entries of `s` that are deeper than `v`... the descendants of `v` on the stack
are reachable from `v`. -/
@[expose] def Desc (P : Prob n) (st : NSt n) (v : Fin n) : Prop :=
  ∀ x ∈ st.s, st.idx v ≤ st.idx x → P.gr.ReachesRefl v x

/-- No (processed) edge from the region of `v` reaches a stack vertex of smaller index than `lowlink[v]`. -/
@[expose] def LowB (P : Prob n) (st : NSt n) (v : Fin n) (pr : Fin n → Prop) : Prop :=
  ∀ x ∈ st.s, st.idx v ≤ st.idx x → ∀ w, P.gr.Edge x w → (x = v → pr w) → w ∈ st.s →
    st.idx (st.low v) ≤ st.idx w

/-- Stack vertices deeper than `v` are not component roots. -/
@[expose] def NonRoot (st : NSt n) (v : Fin n) : Prop := ∀ u ∈ st.s, st.idx v ≤ st.idx u → u = v ∨ st.low u ≠ u

/-- The finished targets of (processed) edges from the region of `v` are covered by the entries pushed since `h`. -/
@[expose] def Covx (P : Prob n) (st : NSt n) (v : Fin n) (pr : Fin n → Prop) (h : Nat) : Prop :=
  ∀ x ∈ st.s, st.idx v ≤ st.idx x → ∀ w, P.gr.Edge x w → (x = v → pr w) → ∀ y, st.cr w = some y →
    ∀ t, Tset st y t → cov st h t

/-- The entries pushed since `h` are reachable from `v`. -/
@[expose] def Snd (P : Prob n) (st : NSt n) (v : Fin n) (h : Nat) : Prop :=
  ∀ e ∈ seg st.sc h, P.gr.ReachesRefl v e

/-- Loop invariant of the frame of `v` (entered from `st0`, successors `pre` already processed). -/
structure LInv (P : Prob n) (st0 : NSt n) (v : Fin n) (pre : List (Fin n)) (st : NSt n) : Prop where
  g0 : GInv P st0
  g : GInv P st
  ext : Ext st0 st
  v_new : st0.dsc v = false
  v_dsc : st.dsc v = true
  v_s : v ∈ st.s
  idx_v : st.idx v = st0.cnt
  ht_v : st.ht v = st0.sc.length
  complete : ∀ u, st.dsc u = true → st.idx v < st.idx u → ∀ w, P.gr.Edge u w → st.dsc w = true
  desc : Desc P st v
  lowb : LowB P st v (· ∈ pre)
  nonroot : NonRoot st v
  covx : Covx P st v (· ∈ pre) (st.ht v)
  fi : ∀ w y, st.cr w = some y → st.idx v < st.idx w → ∀ t, Tset st y t → cov st (st.ht v) t
  snd : Snd P st v (st.ht v)
  pre_dsc : ∀ w ∈ pre, P.gr.Edge v w → st.dsc w = true

/-- Postcondition of the call `c` (entered from `st0`, left in `st1`, not an early exit). -/
structure Post (P : Prob n) (st0 : NSt n) (c : Fin n) (st1 : NSt n) : Prop where
  g : GInv P st1
  ext : Ext st0 st1
  c_new : st0.dsc c = false
  c_dsc : st1.dsc c = true
  c_idx : st1.idx c = st0.cnt
  c_ht : st1.ht c = st0.sc.length
  complete : ∀ u, st1.dsc u = true → st1.idx c ≤ st1.idx u → ∀ w, P.gr.Edge u w → st1.dsc w = true
  fi_new : ∀ w y, st1.cr w = some y → st0.cnt ≤ st1.idx w → ∀ t, Tset st1 y t →
    cov st1 st0.sc.length t ∨ (st1.cr c = some c ∧ Tset st1 c t)
  c_cases : st1.cr c = none ∨ st1.cr c = some c
  root_case : st1.cr c = some c → st1.s = st0.s ∧ st1.sc = st0.sc
  open_case : st1.cr c = none → c ∈ st1.s ∧ Desc P st1 c ∧ LowB P st1 c (fun _ => True) ∧ NonRoot st1 c ∧
    st1.low c ≠ c ∧ Covx P st1 c (fun _ => True) st0.sc.length ∧ Snd P st1 c st0.sc.length

/-- The result of an early exit or of the end of the algorithm. -/
@[expose] def Final (P : Prob n) (st : NSt n) : Prop :=
  (∀ y, st.rt y = true → P.inS y = true) ∧
  (∀ y z, st.rt y = true → (st.comp y z = true ↔ P.inS z = true ∧ P.gr.SameSCC y z)) ∧
  (∀ y y', st.rt y = true → st.rt y' = true → P.gr.SameSCC y y' → y = y') ∧
  (∀ z, P.inS z = true → ∃ y, st.rt y = true ∧ st.comp y z = true) ∧
  (∀ y t, st.rt y = true → (st.rch y t = true ↔ P.gr.Reaches y t))

end Nuutila

end

end SccReach
