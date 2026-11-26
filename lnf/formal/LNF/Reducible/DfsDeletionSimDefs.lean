module

public import LNF.Reducible.DfsDeletionWalkOld
public import LNF.Reducible.DfsDeletionTour
import LNF.Reducible.DfsDeletionWF

public section

/-! The simulation of `DFS_DELETION_PROOF.md` Sections 4-5, stated against an abstract target.

    `Tgt c I` is the target state `J_W` (entry/exit times `p`/`q`, ordered kids, parents, the window end
    `c1`, the group point/end `g`/`e` of `P`-vertices, the graph-frame loop trace `gp` of `C`-vertices)
    together with exactly the structural facts the simulation uses (tree laminarity, Euler adjacency in the
    form `top`, the `P`-skeleton W2, the time facts W1/W3/W4, the group facts W5).  The oracle walk is
    one such target (`DfsDeletionSimWalk`).

    `GI` is the simulation invariant "the state is `J_W` up to `ts`, the old state after it". `CPre`/`CPost`
    are the call spec CS, `LIT`/`LIG` the loop invariants of tree and graph frames. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

/-- the target `J_W` and the facts about it that the simulation uses -/
structure Tgt (c : Cfg W) (I : WIn W) where
  p : W → Nat
  q : W → Nat
  kids : W → List W
  par : W → W
  c1 : Nat
  g : W → Nat
  e : W → Nat
  gp : W → Nat → Nat
  /- the tree and its numbering -/
  p_lt_q : ∀ v, p v < q v
  p_inj : ∀ v w, p v = p w → v = w
  q_inj : ∀ v w, q v = q w → v = w
  p_ne_q : ∀ v w, p v ≠ q w
  lam : ∀ v w, (p v ≤ p w ∧ q w ≤ q v) ∨ (p w ≤ p v ∧ q v ≤ q w) ∨ q v < p w ∨ q w < p v
  kids_iff : ∀ v w, w ∈ kids v ↔ (w ≠ c.root ∧ par w = v)
  kids_nodup : ∀ v, (kids v).Nodup
  kids_sorted : ∀ v, (kids v).Pairwise (fun x z => p x < p z)
  kid_in : ∀ v w, w ∈ kids v → p v < p w ∧ q w < q v
  /-- a proper descendant lies inside a kid -/
  desc_kid : ∀ v w, p v < p w → q w < q v → ∃ k ∈ kids v, p k ≤ p w ∧ q w ≤ q k
  /-- Euler adjacency: when no kid of `v` is open at `t` inside `v`, the event at `t` is a kid's entry or
      `v`'s exit -/
  top : ∀ v t, p v < t → t ≤ q v → (∀ w ∈ kids v, ¬ (p w < t ∧ t ≤ q w)) → (∃ w ∈ kids v, p w = t) ∨ q v = t
  root_out : ∀ v, p c.root ≤ p v ∧ q v ≤ q c.root
  /-- a proper interval-ancestor of `w` contains `w`'s parent -/
  anc_par : ∀ v w, w ≠ c.root → p v < p w → q w < q v → p v ≤ p (par w) ∧ q (par w) ≤ q v
  root_P : inCW I c.root = false
  root_lt : p c.root < I.a c.y
  x_P : inCW I c.x = false
  y_C : inCW I c.y = true
  /- old versus new (W1-W4) -/
  par_P : ∀ v, inCW I v = false → v ≠ c.root → I.T0.pred v = some (par v)
  kids_P : ∀ x, inCW I x = false →
    (kids x).filter (fun v => !inCW I v) = (kidsOf c I.T0 x).filter (fun k => decide (k ≠ c.y))
  /-- `C` is closed downwards (W5.5) -/
  C_sub : ∀ v w, inCW I v = true → p v ≤ p w → q w ≤ q v → inCW I w = true
  p_le_a : ∀ v, inCW I v = false → p v ≤ I.a v
  q_le_b : ∀ v, inCW I v = false → q v ≤ I.b v
  early_p : ∀ v, I.a v < I.a c.y → p v = I.a v
  early_q : ∀ v, I.b v < I.a c.y → q v = I.b v
  /-- W1 read backwards: an event before `c0` is at its old time -/
  p_early : ∀ v, p v < I.a c.y → p v = I.a v
  q_early : ∀ v, q v < I.a c.y → q v = I.b v
  late_p : ∀ v, c1 < p v → p v = I.a v
  late_q : ∀ v, c1 < q v → q v = I.b v
  C_win : ∀ z, inCW I z = true → I.a c.y ≤ p z ∧ q z ≤ c1
  c1_att : ∃ z, inCW I z = true ∧ q z = c1
  /-- `P`-events keep their relative order (W2.3) -/
  order : ∀ e1 e2 : W × Bool, inCW I e1.1 = false → inCW I e2.1 = false →
    timeOf p q e1 < timeOf p q e2 → timeOf I.a I.b e1 < timeOf I.a I.b e2
  /- groups of `P`-vertices (W5) -/
  g_rng : ∀ x, inCW I x = false → p x < g x ∧ g x ≤ e x ∧ e x ≤ q x
  /-- the anchor: `g x - 1` is the time of `(x,in)` or of the last before-kid's exit -/
  g_anchor : ∀ x, inCW I x = false →
    (g x = p x + 1 ∧ ∀ w ∈ kids x, inCW I w = false → I.a c.y ≤ I.a w) ∨
    (∃ w ∈ kids x, inCW I w = false ∧ I.a w < I.a c.y ∧ g x = q w + 1 ∧
      ∀ w' ∈ kids x, inCW I w' = false → I.a w' < I.a c.y → I.a w' ≤ I.a w)
  g_inj : ∀ x x', inCW I x = false → inCW I x' = false → g x = g x' → x = x'
  g_x : g c.x = I.a c.y
  before_fin : ∀ x w, inCW I x = false → w ∈ kids x → inCW I w = false → I.a w < I.a c.y → q w < g x
  after_late : ∀ x w, inCW I x = false → w ∈ kids x → inCW I w = false → I.a c.y ≤ I.a w → e x ≤ p w
  root_rng : ∀ x t, inCW I x = false → t ∈ kids x → inCW I t = true → g x ≤ p t ∧ q t < e x
  grp_lt : ∀ x z, inCW I x = false → z ∈ grpOf c I x → p z < e x
  grp_first : ∀ x, inCW I x = false → (∃ z ∈ grpOf c I x, g x ≤ p z) →
    ∃ t ∈ kids x, inCW I t = true ∧ p t = g x
  grp_least : ∀ x t, inCW I x = false → t ∈ kids x → inCW I t = true →
    t ∈ grpOf c I x ∧ ∀ z ∈ grpOf c I x, p t ≤ p z → I.a t ≤ I.a z
  /- graph frames of `C`-vertices: the loop over `gsucc` (W5.4) -/
  gp0 : ∀ z, inCW I z = true → gp z 0 = p z + 1
  gp_in : ∀ z i (v : W), inCW I z = true → (c.gsucc z)[i]? = some v → inCW I v = true → gp z i ≤ p v →
    p v = gp z i ∧ v ∈ kids z ∧ gp z (i + 1) = q v + 1
  gp_skip : ∀ z i (v : W), inCW I z = true → (c.gsucc z)[i]? = some v → ¬ (inCW I v = true ∧ gp z i ≤ p v) →
    gp z (i + 1) = gp z i
  gp_end : ∀ z, inCW I z = true → gp z (c.gsucc z).length = q z
  /- the old state and the configuration -/
  wh : WHyp c I
  xy : I.T0.pred c.y = some c.x
  gsym : ∀ u v, u ∈ c.gpred v ↔ v ∈ c.gsucc u
  lab_inj : ∀ x y, c.lab x = c.lab y → x = y
  /-- `lca` climbs have enough fuel -/
  wbud_ok : sz I.a I.b c.root ≤ c.wbud

variable {c : Cfg W} {I : WIn W}

/-- `v` is W-active at `t`: entered before `t`, not yet exited -/
@[expose] def Tgt.act (T : Tgt c I) (t : Nat) (v : W) : Prop := T.p v < t ∧ t ≤ T.q v

/-- between blocks: no `C`-vertex is W-active -/
@[expose] def Tgt.BB (T : Tgt c I) (t : Nat) : Prop := ∀ z, inCW I z = true → ¬ T.act t z

/-- membership test of a `P`-list: `P`-vertex, entered block root, or the pending trigger -/
@[expose] def plFilt (T : Tgt c I) (s : DS W) (v : W) : Bool :=
  !inCW I v || decide (T.p v < s.ts) || (decide (s.trig = some v) && decide (v ∈ s.vc))

/-- `w` is an old descendant of `r` -/
@[expose] def ancJ (I : WIn W) (r w : W) : Prop := I.a r ≤ I.a w ∧ I.b w ≤ I.b r

/-- the pass root only climbs: the new root is an old ancestor of the old one -/
@[expose] def RC (I : WIn W) (s s' : DS W) : Prop := ∀ R, s.r = some R → ∃ R', s'.r = some R' ∧ ancJ I R' R

/-- the simulation invariant GI (`DFS_DELETION_PROOF.md` Section 4) -/
structure GI (T : Tgt c I) (s : DS W) : Prop where
  pre : ∀ v, s.pre v = if T.p v < s.ts then T.p v else I.a v
  post : ∀ v, s.post v = if T.q v < s.ts then T.q v else I.b v
  revP : ∀ v, T.p v < s.ts → s.rev (T.p v) = v
  revQ : ∀ v, T.q v < s.ts → s.rev (T.q v) = v
  revA : ∀ v, s.ts ≤ I.a v → s.rev (I.a v) = v
  revB : ∀ v, s.ts ≤ I.b v → s.rev (I.b v) = v
  vc : ∀ z, z ∈ s.vc ↔ (inCW I z = true ∧ s.ts ≤ T.p z)
  visC : ∀ z, inCW I z = true → (z ∈ s.vis ↔ T.p z < s.ts)
  ppar : ∀ v, inCW I v = false → s.tr.pred v = I.T0.pred v
  /-- only `C`-vertices hang under `C`-vertices -/
  predC : ∀ v z, s.tr.pred v = some z → inCW I z = true → inCW I v = true
  plist : ∀ x, inCW I x = false → kidsOf c s.tr x = (T.kids x).filter (plFilt T s)
  cpar : ∀ z, inCW I z = true → T.p z < s.ts → s.tr.pred z = some (T.par z)
  clist : ∀ z, inCW I z = true → T.p z < s.ts →
    (kidsOf c s.tr z).filter (fun w => decide (T.p w < s.ts)) = (T.kids z).filter (fun w => decide (T.p w < s.ts))
  cstale : ∀ z, inCW I z = true → ∀ w ∈ kidsOf c s.tr z, s.ts ≤ T.p w → inCW I w = true
  inv : TInv c s
  ts0 : I.a c.y ≤ s.ts
  tsle : s.ts ≤ T.c1 + 1
  ci0a : I.a c.y ≤ s.ci0
  ci0b : s.ci0 ≤ s.ts
  ci0c : ∀ v, T.q v < s.ts → T.q v < s.ci0
  ci1 : s.ci1 = none ∨ s.ci1 = some T.c1
  ci1a : s.ts ≤ T.c1 → s.ci1 = none
  ci1b : s.ci1 = some T.c1 → s.ts = T.c1 + 1
  trig : ∀ t, s.trig = some t → inCW I t = true ∧ inCW I (T.par t) = false
  trigMin : ∀ t, s.trig = some t → t ∈ s.vc → ∀ z ∈ s.vc, T.p t ≤ T.p z
  trigLast : ∀ t, s.trig = some t → t ∉ s.vc → T.p t < s.ts ∧
    ∀ t', inCW I t' = true → inCW I (T.par t') = false → T.p t' < s.ts → T.p t' ≤ T.p t
  pendPred : ∀ t, s.trig = some t → t ∈ s.vc → s.tr.pred t = some (T.par t)
  pr : ∀ r, s.r = some r → inCW I r = false ∧ I.a r < I.a c.y ∧ I.b c.y < I.b r ∧
    ∀ t, s.trig = some t → t ∈ s.vc → ancJ I r (T.par t)

/-- GI9.3: between blocks, a pending `vc` has a pending trigger -/
@[expose] def TrigOK (T : Tgt c I) (s : DS W) : Prop :=
  T.BB s.ts → s.vc ≠ [] → ∃ t, s.trig = some t ∧ t ∈ s.vc

/-- the call precondition: a fresh entry (with the parent link of a `C`-vertex in place) or a resume
    entry of an ancestor of `y` whose open descendants are all early -/
@[expose] def CPre (T : Tgt c I) (u : W) (s : DS W) : Prop :=
  s.ci1 = none ∧ s.ts ≤ T.c1 ∧ TrigOK T s ∧
  ((T.p u = s.ts ∧ (inCW I u = true → s.tr.pred u = some (T.par u) ∧
      (∀ t, s.trig = some t → t ∈ s.vc → t = u) ∧
      (inCW I (T.par u) = false → s.trig = some u) ∧
      (inCW I (T.par u) = true →
        (kidsOf c s.tr (T.par u)).filter (fun w => decide (T.p w ≤ s.ts)) =
          (T.kids (T.par u)).filter (fun w => decide (T.p w ≤ s.ts))))) ∨
   (inCW I u = false ∧ T.p u < I.a c.y ∧ s.ts ≤ T.q u ∧
      ∀ w, T.p u ≤ T.p w → T.q w ≤ T.q u → T.act s.ts w → T.p w < I.a c.y))

/-- the call postcondition -/
@[expose] def CPost (T : Tgt c I) (u : W) (s s' : DS W) : Prop :=
  GI T s' ∧
  (T.q u ≤ T.c1 → s'.ts = T.q u + 1 ∧ s'.ci1 = none) ∧
  (T.c1 < T.q u → s'.ts = T.c1 + 1 ∧ s'.ci1 = some T.c1) ∧
  (inCW I u = true → s'.trig = s.trig) ∧
  (¬ (inCW I u = true ∧ inCW I (T.par u) = false) → TrigOK T s') ∧
  RC I s s'

/-- loop invariant of a tree frame (`u ∈ P`) at cursor `i`: the prefix is finished (or frozen), open proper
    descendants are early (the resume path), and when frozen the rest is W-future. The first unfinished
    element and the exit time follow (`tree_fu`, `tree_af`). -/
@[expose] def LIT (T : Tgt c I) (u : W) (i : Nat) (s : DS W) : Prop :=
  GI T s ∧ TrigOK T s ∧ T.p u < s.ts ∧
  ((s.ci1 = none ∧ s.ts ≤ T.q u ∧ s.ts ≤ T.c1) ∨ (s.ci1 = some T.c1 ∧ T.c1 < T.q u)) ∧
  (∀ j (w : W), (kidsOf c s.tr u)[j]? = some w → j < i → T.q w < s.ts ∨ (s.ci1 = some T.c1 ∧ T.c1 < T.q w)) ∧
  (s.ci1 = none → ∀ w, T.p u < T.p w → T.q w < T.q u → T.act s.ts w → T.p w < I.a c.y) ∧
  (s.ci1 = some T.c1 → ∀ j (w : W), (kidsOf c s.tr u)[j]? = some w → i ≤ j → s.ts ≤ T.p w)

/-- loop invariant of a graph frame (`u ∈ C`) at cursor `i`: W's block loop of `u` is at position `i`, and
    the trigger `tg` (entered) is fixed -/
@[expose] def LIG (T : Tgt c I) (u : W) (tg : Option W) (i : Nat) (s : DS W) : Prop :=
  GI T s ∧ s.ci1 = none ∧ s.ts = T.gp u i ∧ i ≤ (c.gsucc u).length ∧ s.trig = tg ∧
  (∀ t, tg = some t → t ∉ s.vc)

end LNF.Reducible.DfsDel
