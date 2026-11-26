module

public import LNF.Reducible.DfsDeletionWalkWin

public section

/-! The walk tree's skeleton read off the local shapes (W2, W5): `P`-parents and `P`-kids are the old ones,
    `C` is closed downwards, and the group point `g`, the group end `e` and the graph-frame points `gp`
    have the properties the simulation uses. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

theorem first_split {α : Type _} [DecidableEq α] (x : α) :
    ∀ (l : List α), x ∈ l → ∃ l1 l2, l = l1 ++ x :: l2 ∧ x ∉ l1 := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons a l ih =>
    intro h
    by_cases hax : a = x
    · exact ⟨[], l, by rw [hax]; rfl, by simp⟩
    · obtain ⟨l1, l2, e, hn⟩ := ih ((List.mem_cons.mp h).resolve_left (fun e => hax e.symm))
      refine ⟨a :: l1, l2, by rw [e]; rfl, fun m => ?_⟩
      rcases List.mem_cons.mp m with e' | e'
      · exact hax e'.symm
      · exact hn e'

theorem nil_or_snoc {α : Type _} : ∀ (l : List α), l = [] ∨ ∃ L b, l = L ++ [b]
  | [] => Or.inl rfl
  | a :: l => by
    right
    rcases nil_or_snoc l with h | ⟨L, b, h⟩
    · exact ⟨[], a, by rw [h]; rfl⟩
    · exact ⟨a :: L, b, by rw [h]; rfl⟩

theorem mem_of_getElem_some {α : Type _} (l : List α) (i : Nat) (v : α) (h : l[i]? = some v) : v ∈ l := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
  rw [← he]; exact List.getElem_mem hi

/-- filtering by a predicate closed towards the front keeps a prefix -/
theorem filter_prefix {α : Type _} (P : α → Bool) :
    ∀ (K : List α), (∀ X a Y b, K = X ++ a :: Y → b ∈ Y → P b = true → P a = true) →
      K.filter P = K.take (K.filter P).length := by
  intro K
  induction K with
  | nil => intro _; rfl
  | cons a K ih =>
    intro h
    have h' : ∀ X a' Y b, K = X ++ a' :: Y → b ∈ Y → P b = true → P a' = true :=
      fun X a' Y b e hb hp => h (a :: X) a' Y b (by rw [e]; rfl) hb hp
    by_cases ha : P a = true
    · rw [List.filter_cons_of_pos ha, List.length_cons, List.take_succ_cons, ← ih h']
    · have hnil : K.filter P = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb hpb
        exact ha (h [] a K b rfl hb hpb)
      rw [List.filter_cons_of_neg ha, hnil]; rfl

theorem filter_split {α : Type _} (P : α → Bool) (K : List α)
    (hpre : ∀ X a Y b, K = X ++ a :: Y → b ∈ Y → P b = true → P a = true) :
    K = K.filter P ++ K.drop (K.filter P).length ∧ ∀ r ∈ K.drop (K.filter P).length, P r = false := by
  have hF := filter_prefix P K hpre
  generalize hj : (K.filter P).length = j at hF ⊢
  refine ⟨by rw [hF, List.take_append_drop], fun r hr => ?_⟩
  have h1 : K.filter P = (K.take j).filter P ++ (K.drop j).filter P := by
    conv => lhs; rw [← List.take_append_drop j K]
    rw [List.filter_append]
  have h2 : (K.take j).filter P = K.take j := by
    rw [← hF]; exact List.filter_eq_self.mpr (fun a ha => (List.mem_filter.mp ha).2)
  have h3 : (K.drop j).filter P = [] := by
    have := congrArg List.length h1
    rw [h2, ← hF, List.length_append] at this
    exact List.eq_nil_of_length_eq_zero (by omega)
  cases hp : P r with
  | false => rfl
  | true =>
    have := List.mem_filter.mpr ⟨hr, hp⟩
    rw [h3] at this; simp at this

theorem sorted_before {α : Type _} (f : α → Nat) (l l1 l2 : List α) (x z : α)
    (hs : l.Pairwise (fun v w => f v < f w)) (hl : l = l1 ++ x :: l2) (hz : z ∈ l) (hlt : f z < f x) : z ∈ l1 := by
  rw [hl] at hs hz
  rcases List.mem_append.mp hz with h | h
  · exact h
  · rcases List.mem_cons.mp h with e | e
    · rw [e] at hlt; omega
    · have := (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 z e
      omega

section
variable (t : RT W) (base : Nat) (hnd : t.euler.Nodup)

include hnd in
/-- a subtree's exit time from its kids' tours -/
theorem RT.self_pos {s : RT W} (hs : RT.Sub s t) :
    t.tq base s.lab = t.tp base s.lab + 1 + (RT.eulerL s.kids).length := by
  obtain ⟨A, B, hAB⟩ := RT.sub_infix hs
  obtain ⟨h1, h2⟩ := RT.tp_split t base hnd s.lab s rfl A B hAB
  rw [h1, h2, RT.euler_eq s]
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

include hnd in
/-- entry and exit of a kid from the tours of the kids before it -/
theorem RT.kid_pos {s : RT W} (hs : RT.Sub s t) (X Y : List (RT W)) (k : RT W) (hk : s.kids = X ++ k :: Y) :
    t.tp base k.lab = t.tp base s.lab + 1 + (RT.eulerL X).length ∧
    t.tq base k.lab + 1 = t.tp base s.lab + 1 + (RT.eulerL X).length + k.euler.length := by
  obtain ⟨A, B, hAB⟩ := RT.sub_infix hs
  obtain ⟨h1, _⟩ := RT.tp_split t base hnd s.lab s rfl A B hAB
  have e : t.euler = (A ++ [(s.lab, false)] ++ RT.eulerL X) ++ k.euler ++
      (RT.eulerL Y ++ [(s.lab, true)] ++ B) := by
    rw [hAB, RT.euler_eq s, hk, RT.eulerL_append, RT.eulerL_cons]; simp [List.append_assoc]
  obtain ⟨k1, k2⟩ := RT.tp_split t base hnd k.lab k rfl _ _ e
  have := RT.euler_ne_nil k
  have : k.euler.length ≠ 0 := fun e => this (List.eq_nil_of_length_eq_zero e)
  simp only [List.length_append, List.length_singleton] at k1 k2
  omega

include hnd in
/-- an earlier kid exits before a later kid enters -/
theorem RT.kid_order {s : RT W} (hs : RT.Sub s t) (X Y : List (RT W)) (a b : RT W) (hK : s.kids = X ++ a :: Y)
    (hb : b ∈ Y) : t.tq base a.lab < t.tp base b.lab := by
  obtain ⟨Y1, Y2, hY⟩ := List.append_of_mem hb
  have h2 : s.kids = (X ++ a :: Y1) ++ b :: Y2 := by rw [hK, hY]; simp
  obtain ⟨_, a2⟩ := RT.kid_pos t base hnd hs X Y a hK
  obtain ⟨b1, _⟩ := RT.kid_pos t base hnd hs _ Y2 b h2
  rw [RT.eulerL_append, RT.eulerL_cons] at b1
  simp only [List.length_append] at b1
  omega

end

/-- before-kids of a walk node -/
@[expose] def befP (c : Cfg W) (I : WIn W) (k : RT W) : Bool := !inCW I k.lab && decide (I.a k.lab < I.a c.y)

/-- block roots of a walk node -/
@[expose] def inCP (I : WIn W) (k : RT W) : Bool := inCW I k.lab

/-- `C`-successors examined by step `i` of a graph frame -/
@[expose] def gsel (c : Cfg W) (z : W) (i : Nat) (k : RT W) : Bool := decide (k.lab ∈ (c.gsucc z).take i)

@[expose] noncomputable def wKB (c : Cfg W) (I : WIn W) (n nb : Nat) (x : W) : List (RT W) :=
  ((walkTree c I (n + 1) nb).at x).kids.filter (befP c I)

@[expose] noncomputable def wKG (c : Cfg W) (I : WIn W) (n nb : Nat) (x : W) : List (RT W) :=
  ((walkTree c I (n + 1) nb).at x).kids.filter (inCP I)

/-- the group point: the start of the group loop -/
@[expose] noncomputable def wg (c : Cfg W) (I : WIn W) (n nb : Nat) (x : W) : Nat :=
  (walkTree c I (n + 1) nb).tp (I.a c.root) x + 1 + (RT.eulerL (wKB c I n nb x)).length

/-- the group end -/
@[expose] noncomputable def we (c : Cfg W) (I : WIn W) (n nb : Nat) (x : W) : Nat :=
  wg c I n nb x + (RT.eulerL (wKG c I n nb x)).length

/-- the graph-frame point after examining `i` successors -/
@[expose] noncomputable def wgp (c : Cfg W) (I : WIn W) (n nb : Nat) (z : W) (i : Nat) : Nat :=
  (walkTree c I (n + 1) nb).tp (I.a c.root) z + 1 +
    (RT.eulerL (((walkTree c I (n + 1) nb).at z).kids.filter (gsel c z i))).length

theorem gsel_succ (c : Cfg W) (z : W) (i : Nat) (v : W) (hv : (c.gsucc z)[i]? = some v) (k : RT W) :
    gsel c z (i + 1) k = (gsel c z i k || decide (k.lab = v)) := by
  unfold gsel; rw [List.take_add_one, hv]; simp

theorem not_early (c : Cfg W) (I : WIn W) (e : W × Bool)
    (h : inCW I e.1 = true ∨ I.a c.y ≤ timeOf I.a I.b e) : earlyEv c I e = false := by
  cases he : earlyEv c I e with
  | false => rfl
  | true =>
    obtain ⟨h1, h2⟩ := (early_iff c I e).mp he
    rcases h with h | h
    · rw [h1] at h; cases h
    · omega

section
variable (c : Cfg W) (I : WIn W) (H : WHyp c I) (hd : Dense c I.a I.b) (n nb : Nat)
  (hN : I.b c.root - I.a c.root < n + 1) (hnb : I.cl.length ≤ nb)

local notation "𝒯" => walkTree c I (n + 1) nb

include H hd hN hnb in
theorem good_sub (s : RT W) (hs : RT.Sub s 𝒯) : WGood c I (𝒯).euler s := by
  have hsh := walkTree_shape c I H n nb hN hnb (walkEv_nodup c I H hd (n + 1) nb hN (root_notC c I H))
  rw [← walkTree_euler] at hsh
  exact hsh s hs

include H hd hN hnb in
theorem at_ok (v : W) : RT.Sub ((𝒯).at v) 𝒯 ∧ ((𝒯).at v).lab = v :=
  RT.at_spec _ (walkTree_span c I n nb H hd hN hnb) v

include H hd hN hnb in
/-- the decomposition of a walk node: before-kids, block roots, after-kids -/
theorem np_dec (x : W) (hx : inCW I x = false) :
    ∃ KA, ((𝒯).at x).kids = wKB c I n nb x ++ wKG c I n nb x ++ KA ∧
      (∀ k ∈ wKB c I n nb x, inCW I k.lab = false ∧ I.a k.lab < I.a c.y) ∧
      (∀ k ∈ wKG c I n nb x, inCW I k.lab = true ∧ k.lab ∈ grpOf c I x) ∧
      (∀ k ∈ KA, inCW I k.lab = false ∧ I.b c.y < I.a k.lab) ∧
      (wKB c I n nb x).map RT.lab = kidsBefore c I x ∧ KA.map RT.lab = kidsAfter c I x ∧
      (∀ X k Y, wKG c I n nb x = X ++ k :: Y → ∀ l1 l2, grpOf c I x = l1 ++ k.lab :: l2 → k.lab ∉ l1 →
        ∀ v ∈ l1, (𝒯).euler.idxOf (v, false) < (𝒯).euler.idxOf (k.lab, false)) ∧
      ∀ v ∈ grpOf c I x, (𝒯).euler.idxOf (v, false) <
        (𝒯).euler.idxOf (x, false) + 1 + (RT.eulerL (wKB c I n nb x)).length +
          (RT.eulerL (wKG c I n nb x)).length := by
  obtain ⟨hs, hl⟩ := at_ok c I H hd n nb hN hnb x
  have hg := good_sub c I H hd n nb hN hnb _ hs
  have hx' : inCW I ((𝒯).at x).lab = false := by rw [hl]; exact hx
  obtain ⟨KB, KG, KA, hk, hB, hA, hG1, hG2, hG3⟩ := hg.2 hx'
  rw [hl] at hB hA hG1 hG2 hG3
  have hKB : ∀ k ∈ KB, inCW I k.lab = false ∧ I.a k.lab < I.a c.y := by
    intro k hk'
    have hm : k.lab ∈ kidsBefore c I x := by rw [← hB]; exact List.mem_map_of_mem hk'
    obtain ⟨h1, h2, h3⟩ := kid_before_mem c I x k.lab hm
    exact ⟨kid_notC c I H x hx k.lab h1 h2, h3⟩
  have hKA : ∀ k ∈ KA, inCW I k.lab = false ∧ I.b c.y < I.a k.lab := by
    intro k hk'
    have hm : k.lab ∈ kidsAfter c I x := by rw [← hA]; exact List.mem_map_of_mem hk'
    obtain ⟨h1, h2, h3⟩ := kid_after_mem c I x k.lab hm
    exact ⟨kid_notC c I H x hx k.lab h1 h2, h3⟩
  have hy := H.old.ab c.y
  have f1 : KB.filter (befP c I) = KB := List.filter_eq_self.mpr (fun k h => by
    obtain ⟨a1, a2⟩ := hKB k h; simp [befP, a1, a2])
  have f2 : KG.filter (befP c I) = [] := List.filter_eq_nil_iff.mpr (fun k h => by
    have a1 := (hG1 k h).2; simp [befP, a1])
  have f3 : KA.filter (befP c I) = [] := List.filter_eq_nil_iff.mpr (fun k h => by
    obtain ⟨a1, a2⟩ := hKA k h; simp [befP, a1]; omega)
  have g1 : KB.filter (inCP I) = [] := List.filter_eq_nil_iff.mpr (fun k h => by
    obtain ⟨a1, _⟩ := hKB k h; simp [inCP, a1])
  have g2 : KG.filter (inCP I) = KG := List.filter_eq_self.mpr (fun k h => by
    have a1 := (hG1 k h).2; simp [inCP, a1])
  have g3 : KA.filter (inCP I) = [] := List.filter_eq_nil_iff.mpr (fun k h => by
    obtain ⟨a1, _⟩ := hKA k h; simp [inCP, a1])
  have eB : wKB c I n nb x = KB := by
    unfold wKB; rw [hk, List.filter_append, List.filter_append, f1, f2, f3]; simp
  have eG : wKG c I n nb x = KG := by
    unfold wKG; rw [hk, List.filter_append, List.filter_append, g1, g2, g3]; simp
  rw [eB, eG]
  exact ⟨KA, hk, hKB, fun k h => ⟨(hG1 k h).2, (hG1 k h).1⟩, hKA, hB, hA, hG2, hG3⟩

include H hd hN hnb in
/-- kids of a `C`-vertex are in `C` -/
theorem kidC (v w : W) (hv : inCW I v = true) (hw : w ∈ (𝒯).kidsAt v) : inCW I w = true := by
  obtain ⟨hs, hl⟩ := at_ok c I H hd n nb hN hnb v
  have hg := good_sub c I H hd n nb hN hnb _ hs
  unfold RT.kidsAt at hw
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
  have hv' : inCW I ((𝒯).at v).lab = true := by rw [hl]; exact hv
  exact ((hg.1 hv').1 k hk).2

include H hd hN hnb in
/-- W2.1: a `P`-vertex keeps its old parent -/
theorem w_par_P (v : W) (hv : inCW I v = false) (hr : v ≠ c.root) : I.T0.pred v = some ((𝒯).parAt v) := by
  obtain ⟨s, k, hs, hsl, hk, hkl⟩ := RT.parAt_spec (𝒯) (walkTree_span c I n nb H hd hN hnb) v hr
  have hg := good_sub c I H hd n nb hN hnb s hs
  rw [← hsl]
  cases hsC : inCW I s.lab with
  | true => have := ((hg.1 hsC).1 k hk).2; rw [hkl, hv] at this; cases this
  | false =>
    obtain ⟨KB, KG, KA, hkd, hB, hA, hG1, _, _⟩ := hg.2 hsC
    rw [hkd] at hk
    rcases List.mem_append.mp hk with hk | hk
    · rcases List.mem_append.mp hk with hk | hk
      · have hm : v ∈ kidsBefore c I s.lab := by rw [← hB, ← hkl]; exact List.mem_map_of_mem hk
        exact H.old.twf.pred _ _ (kid_before_mem c I _ _ hm).1
      · have := (hG1 k hk).2; rw [hkl, hv] at this; cases this
    · have hm : v ∈ kidsAfter c I s.lab := by rw [← hA, ← hkl]; exact List.mem_map_of_mem hk
      exact H.old.twf.pred _ _ (kid_after_mem c I _ _ hm).1

include H hd hN hnb in
/-- W2.2: the `P`-kids of a `P`-vertex are its old kids other than `y`, in order -/
theorem w_kids_P (x : W) (hx : inCW I x = false) :
    ((𝒯).kidsAt x).filter (fun v => !inCW I v) = (kidsOf c I.T0 x).filter (fun k => decide (k ≠ c.y)) := by
  obtain ⟨KA, hk, _, hG, _, hBm, hAm, _, _⟩ := np_dec c I H hd n nb hN hnb x hx
  have p1 : (kidsBefore c I x).filter (fun v => !inCW I v) = kidsBefore c I x :=
    List.filter_eq_self.mpr (fun v h => by
      obtain ⟨h1, h2, _⟩ := kid_before_mem c I x v h; simp [kid_notC c I H x hx v h1 h2])
  have p2 : ((wKG c I n nb x).map RT.lab).filter (fun v => !inCW I v) = [] :=
    List.filter_eq_nil_iff.mpr (fun v h => by
      obtain ⟨k, hk', rfl⟩ := List.mem_map.mp h; simp [(hG k hk').1])
  have p3 : (kidsAfter c I x).filter (fun v => !inCW I v) = kidsAfter c I x :=
    List.filter_eq_self.mpr (fun v h => by
      obtain ⟨h1, h2, _⟩ := kid_after_mem c I x v h; simp [kid_notC c I H x hx v h1 h2])
  unfold RT.kidsAt
  rw [hk, List.map_append, List.map_append, hBm, hAm, ← splitOK_of c I H x hx, List.filter_append,
    List.filter_append, p1, p2, p3]
  simp

include H hd hN hnb in
/-- W5.5: `C` is closed downwards in the walk tree -/
theorem w_C_sub : ∀ (m : Nat) (v w : W),
    (𝒯).tq (I.a c.root) v - (𝒯).tp (I.a c.root) v < m → inCW I v = true →
    (𝒯).tp (I.a c.root) v ≤ (𝒯).tp (I.a c.root) w → (𝒯).tq (I.a c.root) w ≤ (𝒯).tq (I.a c.root) v →
    inCW I w = true := by
  have hnd := walkTree_nodup c I n nb H hd hN
  have hsp := walkTree_span c I n nb H hd hN hnb
  intro m
  induction m with
  | zero => intro v w h; omega
  | succ m ih =>
    intro v w hm hv h1 h2
    by_cases hvw : v = w
    · rw [← hvw]; exact hv
    · have h1' : (𝒯).tp (I.a c.root) v < (𝒯).tp (I.a c.root) w :=
        Nat.lt_of_le_of_ne h1 (fun e => hvw (RT.tp_inj _ _ hsp _ _ e))
      have h2' : (𝒯).tq (I.a c.root) w < (𝒯).tq (I.a c.root) v :=
        Nat.lt_of_le_of_ne h2 (fun e => hvw (RT.tq_inj _ _ hsp _ _ e).symm)
      obtain ⟨k, hk, hk1, hk2⟩ := RT.desc_kidAt _ _ hnd hsp v w h1' h2'
      have hkin := RT.kidsAt_in _ (I.a c.root) hnd hsp v k hk
      have := RT.tp_lt _ (I.a c.root) hnd hsp k
      exact ih k w (by omega) (kidC c I H hd n nb hN hnb v k hv hk) hk1 hk2

include H hd hN hnb in
theorem w_g_rng (x : W) (hx : inCW I x = false) :
    (𝒯).tp (I.a c.root) x < wg c I n nb x ∧ wg c I n nb x ≤ we c I n nb x ∧
      we c I n nb x ≤ (𝒯).tq (I.a c.root) x := by
  obtain ⟨hs, hl⟩ := at_ok c I H hd n nb hN hnb x
  obtain ⟨KA, hk, -⟩ := np_dec c I H hd n nb hN hnb x hx
  have hq := RT.self_pos _ (I.a c.root) (walkTree_nodup c I n nb H hd hN) hs
  rw [hl, hk, RT.eulerL_append, RT.eulerL_append] at hq
  simp only [List.length_append] at hq
  unfold we wg; omega

/-- a `P`-kid starting before `a y` is a before-kid -/
theorem kid_bef (x : W) (k : RT W) (hk : k ∈ ((𝒯).at x).kids)
    (hP : inCW I k.lab = false) (ha : I.a k.lab < I.a c.y) : k ∈ wKB c I n nb x :=
  List.mem_filter.mpr ⟨hk, by simp [befP, hP, ha]⟩

include H hd hN hnb in
/-- the anchor of the group point -/
theorem w_g_anchor (x : W) (hx : inCW I x = false) :
    (wg c I n nb x = (𝒯).tp (I.a c.root) x + 1 ∧
      ∀ w ∈ (𝒯).kidsAt x, inCW I w = false → I.a c.y ≤ I.a w) ∨
    (∃ w ∈ (𝒯).kidsAt x, inCW I w = false ∧ I.a w < I.a c.y ∧ wg c I n nb x = (𝒯).tq (I.a c.root) w + 1 ∧
      ∀ w' ∈ (𝒯).kidsAt x, inCW I w' = false → I.a w' < I.a c.y → I.a w' ≤ I.a w) := by
  obtain ⟨hs, hl⟩ := at_ok c I H hd n nb hN hnb x
  obtain ⟨KA, hk, hB, _, _, hBm, _, _, _⟩ := np_dec c I H hd n nb hN hnb x hx
  have hnd := walkTree_nodup c I n nb H hd hN
  have hPB : ∀ w ∈ (𝒯).kidsAt x, inCW I w = false → I.a w < I.a c.y → w ∈ kidsBefore c I x := by
    intro w hw hwP hwa
    unfold RT.kidsAt at hw
    obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hw
    rw [← hBm]
    exact List.mem_map_of_mem (kid_bef c I n nb x k hk' hwP hwa)
  rcases nil_or_snoc (wKB c I n nb x) with hnil | ⟨L, kl, hL⟩
  · left
    refine ⟨by unfold wg; rw [hnil, RT.eulerL_nil]; rfl, fun w hw hwP => ?_⟩
    apply Nat.le_of_not_lt; intro hlt
    have := hPB w hw hwP hlt
    rw [← hBm, hnil] at this; simp at this
  · right
    have hkl : kl ∈ wKB c I n nb x := by rw [hL]; simp
    have hkk : kl ∈ ((𝒯).at x).kids := by rw [hk]; exact List.mem_append_left _ (List.mem_append_left _ hkl)
    refine ⟨kl.lab, ?_, (hB kl hkl).1, (hB kl hkl).2, ?_, ?_⟩
    · unfold RT.kidsAt; exact List.mem_map_of_mem hkk
    · have hdec : ((𝒯).at x).kids = L ++ kl :: (wKG c I n nb x ++ KA) := by rw [hk, hL]; simp
      obtain ⟨_, h2⟩ := RT.kid_pos _ (I.a c.root) hnd hs L _ kl hdec
      rw [hl] at h2
      unfold wg; rw [hL, RT.eulerL_append, RT.eulerL_cons, RT.eulerL_nil]
      simp only [List.length_append, List.append_nil]; omega
    · intro w' hw' hw'P hw'a
      have hm := hPB w' hw' hw'P hw'a
      have hsorted : (kidsBefore c I x).Pairwise (fun v w => I.a v < I.a w) :=
        List.Pairwise.filter _ (List.Pairwise.filter _ (H.old.sorted x))
      rw [← hBm, hL, List.map_append] at hm hsorted
      rcases List.mem_append.mp hm with h | h
      · have := (List.pairwise_append.mp hsorted).2.2 w' h kl.lab (by simp)
        omega
      · simp at h; subst h; exact Nat.le_refl _

include H hd hN hnb in
theorem w_g_inj (x x' : W) (hx : inCW I x = false) (hx' : inCW I x' = false)
    (h : wg c I n nb x = wg c I n nb x') : x = x' := by
  have hnd := walkTree_nodup c I n nb H hd hN
  have hsp := walkTree_span c I n nb H hd hN hnb
  rcases w_g_anchor c I H hd n nb hN hnb x hx with ⟨h1, _⟩ | ⟨w, hw, _, _, h1, _⟩ <;>
    rcases w_g_anchor c I H hd n nb hN hnb x' hx' with ⟨h2, _⟩ | ⟨w', hw', _, _, h2, _⟩
  · exact RT.tp_inj _ (I.a c.root) hsp x x' (by omega)
  · exact absurd (show (𝒯).tp (I.a c.root) x = (𝒯).tq (I.a c.root) w' by omega) (RT.tp_ne_tq _ _ hsp x w')
  · exact absurd (show (𝒯).tp (I.a c.root) x' = (𝒯).tq (I.a c.root) w by omega) (RT.tp_ne_tq _ _ hsp x' w)
  · have hww : w = w' := RT.tq_inj _ (I.a c.root) hsp w w' (by omega)
    subst hww
    have e1 := ((RT.kidsAt_iff _ hnd hsp x w).mp hw).2
    have e2 := ((RT.kidsAt_iff _ hnd hsp x' w).mp hw').2
    rw [← e1, ← e2]

include H hd hN hnb in
/-- a tree kid of a walk node, outside `C`, is an old kid -/
theorem kid_old (x w : W) (hw : w ∈ (𝒯).kidsAt x) (hwP : inCW I w = false) :
    w ∈ kidsOf c I.T0 x := by
  have hnd := walkTree_nodup c I n nb H hd hN
  have hsp := walkTree_span c I n nb H hd hN hnb
  obtain ⟨hr, hp⟩ := (RT.kidsAt_iff _ hnd hsp x w).mp hw
  have := w_par_P c I H hd n nb hN hnb w hwP hr
  rw [hp] at this
  exact H.old.attached w x this

include H hd hN hnb in
/-- W1: the group of `x` starts at `c0` -/
theorem w_g_x (hxy : I.T0.pred c.y = some c.x) : wg c I n nb c.x = I.a c.y := by
  have hnd := walkTree_nodup c I n nb H hd hN
  have hyk := H.old.attached c.y c.x hxy
  have hk := H.old.kidIn c.x c.y hyk
  have hy := H.old.ab c.y
  have hxP : inCW I c.x = false := by
    cases h : inCW I c.x with
    | false => rfl
    | true => have := ((inCW_iff c I H c.x).mp h).1; omega
  have hup : wg c I n nb c.x ≤ I.a c.y := by
    rcases w_g_anchor c I H hd n nb hN hnb c.x hxP with ⟨h1, _⟩ | ⟨w, hw, hwP, hwa, h1, _⟩
    · have := early_wt c I H hd n nb hN hnb (c.x, false)
        ((early_iff c I _).mpr ⟨hxP, by simp [timeOf]; omega⟩)
      rw [← tp_wt] at this; simp [timeOf] at this; omega
    · have hwk := kid_old c I H hd n nb hN hnb c.x w hw hwP
      have hwy : w ≠ c.y := fun e => by rw [e] at hwa; omega
      have hbw : I.b w < I.a c.y := by
        rcases H.old.lam w c.y with h | h | h | h
        · have := H.old.inner c.y c.x w hxy hwy h.1 h.2
          have := H.old.kidIn c.x w hwk; omega
        · omega
        · exact h
        · omega
      have := early_wt c I H hd n nb hN hnb (w, true) ((early_iff c I _).mpr ⟨hwP, by simp [timeOf]; omega⟩)
      rw [← tq_wt] at this; simp [timeOf] at this; omega
  have hlo : I.a c.y ≤ wg c I n nb c.x := by
    obtain ⟨hs, hl⟩ := at_ok c I H hd n nb hN hnb c.x
    obtain ⟨KA, hkd, _, hG, hA, -⟩ := np_dec c I H hd n nb hN hnb c.x hxP
    cases hKG : wKG c I n nb c.x with
    | cons k0 KG' =>
      have hdec : ((𝒯).at c.x).kids = wKB c I n nb c.x ++ k0 :: (KG' ++ KA) := by rw [hkd, hKG]; simp
      obtain ⟨h1, _⟩ := RT.kid_pos _ (I.a c.root) hnd hs _ _ k0 hdec
      have hk0 := (hG k0 (by rw [hKG]; simp)).1
      have := late_ge c I H hd n nb hN hnb (k0.lab, false) (not_early c I _ (Or.inl hk0))
      rw [← tp_wt, h1, hl] at this; unfold wg; omega
    | nil =>
      cases hKA : KA with
      | cons k0 KA' =>
        have hdec : ((𝒯).at c.x).kids = wKB c I n nb c.x ++ k0 :: KA' := by rw [hkd, hKG, hKA]; simp
        obtain ⟨h1, _⟩ := RT.kid_pos _ (I.a c.root) hnd hs _ _ k0 hdec
        have hk0 := (hA k0 (by rw [hKA]; simp)).2
        have := late_ge c I H hd n nb hN hnb (k0.lab, false)
          (not_early c I _ (Or.inr (by simp [timeOf]; omega)))
        rw [← tp_wt, h1, hl] at this; unfold wg; omega
      | nil =>
        have hq := RT.self_pos _ (I.a c.root) hnd hs
        rw [hl, hkd, hKG, hKA, RT.eulerL_append, RT.eulerL_append] at hq
        simp only [RT.eulerL_nil, List.length_append, List.length_nil] at hq
        have := late_ge c I H hd n nb hN hnb (c.x, true)
          (not_early c I _ (Or.inr (by simp [timeOf]; omega)))
        rw [← tq_wt, hq] at this; unfold wg; omega
  omega

include H hd hN hnb in
theorem w_before_fin (x w : W) (hx : inCW I x = false) (hw : w ∈ (𝒯).kidsAt x) (hwP : inCW I w = false)
    (hwa : I.a w < I.a c.y) : (𝒯).tq (I.a c.root) w < wg c I n nb x := by
  have hnd := walkTree_nodup c I n nb H hd hN
  obtain ⟨hs, hl⟩ := at_ok c I H hd n nb hN hnb x
  obtain ⟨KA, hk, -⟩ := np_dec c I H hd n nb hN hnb x hx
  unfold RT.kidsAt at hw
  obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hw
  have hkB := kid_bef c I n nb x k hk' hwP hwa
  obtain ⟨X, Y, hXY⟩ := List.append_of_mem hkB
  have hdec : ((𝒯).at x).kids = X ++ k :: (Y ++ wKG c I n nb x ++ KA) := by rw [hk, hXY]; simp
  obtain ⟨_, h2⟩ := RT.kid_pos _ (I.a c.root) hnd hs X _ k hdec
  rw [hl] at h2
  unfold wg; rw [hXY, RT.eulerL_append, RT.eulerL_cons]
  simp only [List.length_append]; omega

include H hd hN hnb in
theorem w_after_late (x w : W) (hx : inCW I x = false) (hw : w ∈ (𝒯).kidsAt x) (hwP : inCW I w = false)
    (hwa : I.a c.y ≤ I.a w) : we c I n nb x ≤ (𝒯).tp (I.a c.root) w := by
  have hnd := walkTree_nodup c I n nb H hd hN
  obtain ⟨hs, hl⟩ := at_ok c I H hd n nb hN hnb x
  obtain ⟨KA, hk, hB, hG, _⟩ := np_dec c I H hd n nb hN hnb x hx
  unfold RT.kidsAt at hw
  obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hw
  have hkA : k ∈ KA := by
    rw [hk] at hk'
    rcases List.mem_append.mp hk' with h | h
    · rcases List.mem_append.mp h with h | h
      · have := (hB k h).2; omega
      · have := (hG k h).1; rw [hwP] at this; cases this
    · exact h
  obtain ⟨X, Y, hXY⟩ := List.append_of_mem hkA
  have hdec : ((𝒯).at x).kids = (wKB c I n nb x ++ wKG c I n nb x ++ X) ++ k :: Y := by rw [hk, hXY]; simp
  obtain ⟨h1, _⟩ := RT.kid_pos _ (I.a c.root) hnd hs _ Y k hdec
  rw [hl, RT.eulerL_append, RT.eulerL_append] at h1
  simp only [List.length_append] at h1
  unfold we wg; omega

include H hd hN hnb in
theorem w_root_rng (x w : W) (hx : inCW I x = false) (hw : w ∈ (𝒯).kidsAt x) (hwC : inCW I w = true) :
    wg c I n nb x ≤ (𝒯).tp (I.a c.root) w ∧ (𝒯).tq (I.a c.root) w < we c I n nb x := by
  have hnd := walkTree_nodup c I n nb H hd hN
  obtain ⟨hs, hl⟩ := at_ok c I H hd n nb hN hnb x
  obtain ⟨KA, hk, -⟩ := np_dec c I H hd n nb hN hnb x hx
  unfold RT.kidsAt at hw
  obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hw
  have hkG : k ∈ wKG c I n nb x := List.mem_filter.mpr ⟨hk', by simp [inCP, hwC]⟩
  obtain ⟨X, Y, hXY⟩ := List.append_of_mem hkG
  have hdec : ((𝒯).at x).kids = (wKB c I n nb x ++ X) ++ k :: (Y ++ KA) := by rw [hk, hXY]; simp
  obtain ⟨h1, h2⟩ := RT.kid_pos _ (I.a c.root) hnd hs _ _ k hdec
  rw [hl, RT.eulerL_append] at h1 h2
  simp only [List.length_append] at h1 h2
  unfold we wg; rw [hXY, RT.eulerL_append, RT.eulerL_cons]
  simp only [List.length_append]
  have := RT.euler_ne_nil k
  have : k.euler.length ≠ 0 := fun e => this (List.eq_nil_of_length_eq_zero e)
  omega

include H hd hN hnb in
/-- W5.1: every group member is entered before the group ends -/
theorem w_grp_lt (x z : W) (hx : inCW I x = false) (hz : z ∈ grpOf c I x) :
    (𝒯).tp (I.a c.root) z < we c I n nb x := by
  obtain ⟨_, hl⟩ := at_ok c I H hd n nb hN hnb x
  obtain ⟨KA, -, -, -, -, -, -, -, hcov⟩ := np_dec c I H hd n nb hN hnb x hx
  have := hcov z hz
  unfold we wg RT.tp RT.pos; omega

include H hd hN hnb in
theorem w_grp_first (x : W) (hx : inCW I x = false) (h : ∃ z ∈ grpOf c I x, wg c I n nb x ≤ (𝒯).tp (I.a c.root) z) :
    ∃ t ∈ (𝒯).kidsAt x, inCW I t = true ∧ (𝒯).tp (I.a c.root) t = wg c I n nb x := by
  have hnd := walkTree_nodup c I n nb H hd hN
  obtain ⟨hs, hl⟩ := at_ok c I H hd n nb hN hnb x
  obtain ⟨KA, hk, _, hG, -⟩ := np_dec c I H hd n nb hN hnb x hx
  obtain ⟨z, hz, hle⟩ := h
  cases hKG : wKG c I n nb x with
  | nil =>
    have := w_grp_lt c I H hd n nb hN hnb x z hx hz
    unfold we at this; rw [hKG, RT.eulerL_nil] at this; simp at this; omega
  | cons k0 KG' =>
    have hk0 : k0 ∈ wKG c I n nb x := by rw [hKG]; simp
    have hdec : ((𝒯).at x).kids = wKB c I n nb x ++ k0 :: (KG' ++ KA) := by rw [hk, hKG]; simp
    obtain ⟨h1, _⟩ := RT.kid_pos _ (I.a c.root) hnd hs _ _ k0 hdec
    rw [hl] at h1
    refine ⟨k0.lab, ?_, (hG k0 hk0).1, by unfold wg; omega⟩
    unfold RT.kidsAt; rw [hdec]; simp

include H hd hN hnb in
/-- W5.3: a block root is the `a`-least member of its group not yet entered -/
theorem w_grp_least (x w : W) (hx : inCW I x = false) (hw : w ∈ (𝒯).kidsAt x) (hwC : inCW I w = true) :
    w ∈ grpOf c I x ∧ ∀ z ∈ grpOf c I x, (𝒯).tp (I.a c.root) w ≤ (𝒯).tp (I.a c.root) z → I.a w ≤ I.a z := by
  obtain ⟨KA, -, -, hG, -, -, -, hS3, -⟩ := np_dec c I H hd n nb hN hnb x hx
  unfold RT.kidsAt at hw
  obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hw
  have hkG : k ∈ wKG c I n nb x := List.mem_filter.mpr ⟨hk', by simp [inCP, hwC]⟩
  refine ⟨(hG k hkG).2, fun z hz hle => ?_⟩
  apply Nat.le_of_not_lt; intro hlt'
  obtain ⟨X, Y, hXY⟩ := List.append_of_mem hkG
  obtain ⟨l1, l2, hl12, hn⟩ := first_split k.lab (grpOf c I x) (hG k hkG).2
  have hsorted : (grpOf c I x).Pairwise (fun v w => I.a v < I.a w) := List.Pairwise.filter _ H.cl_sorted
  have hz1 : z ∈ l1 := sorted_before I.a _ l1 l2 k.lab z hsorted hl12 hz hlt'
  have := hS3 X k Y hXY l1 l2 hl12 hn z hz1
  unfold RT.tp RT.pos at hle; omega

/-! Graph frames: the frame points `gp`. -/

include H hd hN hnb in
/-- the kids of a `C`-vertex examined by step `i` form a prefix of its kids -/
theorem gp_pre (z : W) (hz : inCW I z = true) (i : Nat) :
    ∀ X a Y b, ((𝒯).at z).kids = X ++ a :: Y → b ∈ Y → gsel c z i b = true → gsel c z i a = true := by
  have hnd := walkTree_nodup c I n nb H hd hN
  have hsp := walkTree_span c I n nb H hd hN hnb
  obtain ⟨hs, hl⟩ := at_ok c I H hd n nb hN hnb z
  have hg := good_sub c I H hd n nb hN hnb _ hs
  have hz' : inCW I ((𝒯).at z).lab = true := by rw [hl]; exact hz
  obtain ⟨n1, n2, _⟩ := hg.1 hz'
  rw [hl] at n1 n2
  intro X a Y b hK hb hPb
  unfold gsel at hPb ⊢
  simp only [decide_eq_true_eq] at hPb ⊢
  refine Classical.byContradiction (fun ha => ?_)
  have hord := RT.kid_order _ (I.a c.root) hnd hs X Y a b hK hb
  have haK : a ∈ ((𝒯).at z).kids := by rw [hK]; simp
  have hbK : b ∈ ((𝒯).at z).kids := by rw [hK]; simp [hb]
  have haS : a.lab ∈ c.gsucc z := (n1 a haK).1
  have had : a.lab ∈ (c.gsucc z).drop i := by
    rw [← List.take_append_drop i (c.gsucc z)] at haS
    exact (List.mem_append.mp haS).resolve_left ha
  obtain ⟨m1, m2, hm, hn⟩ := first_split a.lab _ had
  have hg2 : c.gsucc z = ((c.gsucc z).take i ++ m1) ++ a.lab :: m2 := by
    rw [List.append_assoc, ← hm, List.take_append_drop]
  have hnot : a.lab ∉ (c.gsucc z).take i ++ m1 := fun m => (List.mem_append.mp m).elim ha hn
  have := n2 X a Y hK _ _ hg2 hnot b.lab (List.mem_append_left _ hPb) (n1 b hbK).2
  have htp := RT.tp_lt _ (I.a c.root) hnd hsp a.lab
  unfold RT.tp RT.tq RT.pos at hord htp; omega

theorem w_gp0 (z : W) : wgp c I n nb z 0 = (𝒯).tp (I.a c.root) z + 1 := by
  have : ((𝒯).at z).kids.filter (gsel c z 0) = [] := by
    rw [List.filter_eq_nil_iff]; intro k _; simp [gsel]
  unfold wgp; rw [this, RT.eulerL_nil]; rfl

include H hd hN hnb in
theorem w_gp_end (z : W) (hz : inCW I z = true) :
    wgp c I n nb z (c.gsucc z).length = (𝒯).tq (I.a c.root) z := by
  have hnd := walkTree_nodup c I n nb H hd hN
  obtain ⟨hs, hl⟩ := at_ok c I H hd n nb hN hnb z
  have hg := good_sub c I H hd n nb hN hnb _ hs
  have hz' : inCW I ((𝒯).at z).lab = true := by rw [hl]; exact hz
  obtain ⟨n1, _, _⟩ := hg.1 hz'
  rw [hl] at n1
  have : ((𝒯).at z).kids.filter (gsel c z (c.gsucc z).length) = ((𝒯).at z).kids := by
    rw [List.filter_eq_self]; intro k hk; simp [gsel, List.take_length, (n1 k hk).1]
  have hq := RT.self_pos _ (I.a c.root) hnd hs
  rw [hl] at hq
  unfold wgp; rw [this, hq]

include H hd hN hnb in
/-- a frame step that enters `v` -/
theorem w_gp_in (z : W) (i : Nat) (v : W) (hz : inCW I z = true) (hv : (c.gsucc z)[i]? = some v)
    (hvC : inCW I v = true) (hle : wgp c I n nb z i ≤ (𝒯).tp (I.a c.root) v) :
    (𝒯).tp (I.a c.root) v = wgp c I n nb z i ∧ v ∈ (𝒯).kidsAt z ∧
      wgp c I n nb z (i + 1) = (𝒯).tq (I.a c.root) v + 1 := by
  have hnd := walkTree_nodup c I n nb H hd hN
  have hsp := walkTree_span c I n nb H hd hN hnb
  obtain ⟨hs, hl⟩ := at_ok c I H hd n nb hN hnb z
  have hg := good_sub c I H hd n nb hN hnb _ hs
  have hz' : inCW I ((𝒯).at z).lab = true := by rw [hl]; exact hz
  obtain ⟨n1, n2, n3⟩ := hg.1 hz'
  rw [hl] at n1 n2 n3
  obtain ⟨hKFR, hRf⟩ := filter_split _ _ (gp_pre c I H hd n nb hN hnb z hz i)
  have hvS : v ∈ c.gsucc z := mem_of_getElem_some _ _ _ hv
  cases hR : ((𝒯).at z).kids.drop (((𝒯).at z).kids.filter (gsel c z i)).length with
  | nil =>
    exfalso
    rw [hR, List.append_nil] at hKFR
    have hcov := n3 v hvS hvC
    have hq := RT.self_pos _ (I.a c.root) hnd hs
    rw [hl] at hq
    rw [hKFR] at hq
    unfold wgp at hle
    unfold RT.tp RT.pos at hle
    unfold RT.tp RT.tq RT.pos at hq; omega
  | cons k R' =>
    rw [hR] at hKFR hRf
    have hkK : k ∈ ((𝒯).at z).kids := by rw [hKFR]; simp
    have hkF : gsel c z i k = false := hRf k List.mem_cons_self
    obtain ⟨hp1, hq1⟩ := RT.kid_pos _ (I.a c.root) hnd hs _ R' k hKFR
    rw [hl] at hp1 hq1
    have hpk : (𝒯).tp (I.a c.root) k.lab = wgp c I n nb z i := by unfold wgp; rw [hp1]
    have hvk : v = k.lab := by
      refine Classical.byContradiction (fun hne => ?_)
      have hki : k.lab ∉ (c.gsucc z).take i := by simpa [gsel] using hkF
      have hkS : k.lab ∈ c.gsucc z := (n1 k hkK).1
      have hsplit : c.gsucc z = (c.gsucc z).take i ++ v :: (c.gsucc z).drop (i + 1) := by
        conv => lhs; rw [← List.take_append_drop (i + 1) (c.gsucc z), List.take_add_one, hv]
        simp
      have hkd : k.lab ∈ (c.gsucc z).drop (i + 1) := by
        rw [hsplit] at hkS
        rcases List.mem_append.mp hkS with h | h
        · exact absurd h hki
        · rcases List.mem_cons.mp h with h | h
          · exact absurd h.symm hne
          · exact h
      obtain ⟨m1, m2, hm, hn⟩ := first_split k.lab _ hkd
      have hg2 : c.gsucc z = ((c.gsucc z).take i ++ v :: m1) ++ k.lab :: m2 := by
        conv => lhs; rw [hsplit, hm]
        simp
      have hnot : k.lab ∉ (c.gsucc z).take i ++ v :: m1 := by
        intro m
        rcases List.mem_append.mp m with h | h
        · exact hki h
        · rcases List.mem_cons.mp h with h | h
          · exact hne h.symm
          · exact hn h
      have := n2 _ k R' hKFR _ _ hg2 hnot v (List.mem_append_right _ List.mem_cons_self) hvC
      unfold RT.tp RT.pos at hle hpk; omega
    subst hvk
    refine ⟨hpk, by unfold RT.kidsAt; exact List.mem_map_of_mem hkK, ?_⟩
    have hFok : ∀ a ∈ ((𝒯).at z).kids.filter (gsel c z i), gsel c z (i + 1) a = true := by
      intro a ha
      rw [gsel_succ c z i _ hv a, (List.mem_filter.mp ha).2]; rfl
    have hR'ok : ∀ a ∈ R', ¬ gsel c z (i + 1) a = true := by
      intro a ha
      rw [gsel_succ c z i _ hv a, hRf a (List.mem_cons_of_mem _ ha)]
      have hord := RT.kid_order _ (I.a c.root) hnd hs _ R' k a hKFR ha
      have htp := RT.tp_lt _ (I.a c.root) hnd hsp k.lab
      simp only [Bool.false_or, decide_eq_true_eq]
      intro e; rw [e] at hord; omega
    have hk1 : gsel c z (i + 1) k = true := by
      rw [gsel_succ c z i _ hv k]; simp
    have hF1 : ((𝒯).at z).kids.filter (gsel c z (i + 1)) = ((𝒯).at z).kids.filter (gsel c z i) ++ [k] := by
      conv => lhs; rw [hKFR]
      rw [List.filter_append, List.filter_cons_of_pos hk1, List.filter_eq_self.mpr hFok,
        List.filter_eq_nil_iff.mpr hR'ok]
    unfold wgp; rw [hF1, RT.eulerL_append, RT.eulerL_cons, RT.eulerL_nil]
    simp only [List.append_nil, List.length_append]
    omega

include H hd hN hnb in
/-- a frame step that does not enter its successor -/
theorem w_gp_skip (z : W) (i : Nat) (v : W) (hz : inCW I z = true) (hv : (c.gsucc z)[i]? = some v)
    (hno : ¬ (inCW I v = true ∧ wgp c I n nb z i ≤ (𝒯).tp (I.a c.root) v)) :
    wgp c I n nb z (i + 1) = wgp c I n nb z i := by
  have hnd := walkTree_nodup c I n nb H hd hN
  obtain ⟨hs, hl⟩ := at_ok c I H hd n nb hN hnb z
  have hg := good_sub c I H hd n nb hN hnb _ hs
  have hz' : inCW I ((𝒯).at z).lab = true := by rw [hl]; exact hz
  obtain ⟨n1, _, _⟩ := hg.1 hz'
  obtain ⟨hKFR, _⟩ := filter_split _ _ (gp_pre c I H hd n nb hN hnb z hz i)
  have : ((𝒯).at z).kids.filter (gsel c z (i + 1)) = ((𝒯).at z).kids.filter (gsel c z i) := by
    apply List.filter_congr
    intro k hk
    rw [gsel_succ c z i v hv k]
    cases hki : gsel c z i k with
    | true => rfl
    | false =>
      simp only [Bool.false_or, decide_eq_false_iff_not]
      intro hkv
      apply hno
      refine ⟨hkv ▸ (n1 k hk).2, ?_⟩
      have hkR : k ∈ ((𝒯).at z).kids.drop (((𝒯).at z).kids.filter (gsel c z i)).length := by
        have hk2 := hk
        rw [hKFR] at hk2
        rcases List.mem_append.mp hk2 with h | h
        · have := (List.mem_filter.mp h).2; rw [hki] at this; cases this
        · exact h
      obtain ⟨R1, R2, hR12⟩ := List.append_of_mem hkR
      have hKd : ((𝒯).at z).kids = (((𝒯).at z).kids.filter (gsel c z i) ++ R1) ++ k :: R2 := by
        rw [List.append_assoc, ← hR12]; exact hKFR
      obtain ⟨hp1, _⟩ := RT.kid_pos _ (I.a c.root) hnd hs _ R2 k hKd
      rw [hl, RT.eulerL_append] at hp1
      simp only [List.length_append] at hp1
      unfold wgp; rw [← hkv, hp1]; omega
  unfold wgp; rw [this]

end

end LNF.Reducible.DfsDel
