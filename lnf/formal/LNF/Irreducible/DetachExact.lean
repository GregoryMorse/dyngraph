module

public import LNF.Irreducible.Candint

public section

/-! R3: detach exactness (`irred:thm:r3`).

Phase 2 processes the candidates in `J'`-preorder; for a candidate `w` it climbs the current
header map from `H[w]` while the vertex is not an ancestor of `λ = nca(w, H[w])`, then makes one
unguarded skip when the stop is a candidate, and writes the result.  With the map in the state
reached when `w`'s turn comes (earlier candidates rewritten to their static targets), the result
is again the static target `σ(w)`, in the form `SigmaIs`: the first element of the pre-state chain
that is outside `All` and an ancestor of `λ`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- A chain element is *good* when it cannot be the static target. -/
@[expose] def Good (J : NJungle Nat) (All : Nat → Prop) (lam : Option Nat) (z : Nat) : Prop :=
  ¬ (AncO J (some z) lam ∧ ¬ All z)

/-- Position `s` is reached with every earlier chain element good. -/
@[expose] def Inv (K : CState) (J : NJungle Nat) (All : Nat → Prop) (lam : Option Nat) (h1 : Nat) :
    Option Nat → Prop
  | none => ∀ z, Chain K h1 z → Good J All lam z
  | some a => Chain K h1 a ∧
      ∀ z, Chain K h1 z → Chain K z a → z ≠ a → Good J All lam z

/-- `s` is the static target of the chain starting at `h1`. -/
@[expose] def SigmaIs (K : CState) (J : NJungle Nat) (All : Nat → Prop) (lam : Option Nat) (h1 : Nat)
    (s : Option Nat) : Prop :=
  Inv K J All lam h1 s ∧ ∀ a, s = some a → AncO J (some a) lam ∧ ¬ All a

/-- The climb of Phase 2 over the current map `M`. -/
inductive Climb (M : Nat → Option Nat) (J : NJungle Nat) (lam : Option Nat) :
    Option Nat → Option Nat → Prop
  | done : Climb M J lam none none
  | stop {a : Nat} : AncO J (some a) lam → Climb M J lam (some a) (some a)
  | up {a : Nat} {r : Option Nat} : ¬ AncO J (some a) lam → Climb M J lam (M a) r →
      Climb M J lam (some a) r

/-- **The climb always terminates with some result.** Given that `M` only ever climbs to a
proper ancestor (the standard header-map invariant), well-founded induction on the jungle
preorder of the current position proves a result always exists -- the genuine prerequisite the
`DetachRun` existence construction needs, which had no existence proof anywhere before this. -/
theorem climb_exists {M : Nat → Option Nat} (J : NJungle Nat) (lam : Option Nat)
    (hM : ∀ v p, M v = some p → J.Anc p v ∧ p ≠ v) :
    ∀ a, ∃ r, Climb M J lam a r := by
  intro a
  cases a with
  | none => exact ⟨none, Climb.done⟩
  | some a0 =>
    have main : ∀ n, ∀ a, J.pre (some a) ≤ n → ∃ r, Climb M J lam (some a) r := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        intro a han
        by_cases hstop : AncO J (some a) lam
        · exact ⟨some a, Climb.stop hstop⟩
        · cases hMa : M a with
          | none =>
            refine ⟨none, Climb.up hstop ?_⟩
            rw [hMa]; exact Climb.done
          | some p =>
            obtain ⟨apv, pne⟩ := hM a p hMa
            have hle := anc_pre_le J apv
            have hne : J.pre (some p) ≠ J.pre (some a) :=
              fun e => pne (Option.some.inj (J.pre_injective _ _ e))
            have hp : J.pre (some p) < n := by omega
            obtain ⟨r, hr⟩ := ih (J.pre (some p)) hp p (by omega)
            refine ⟨r, Climb.up hstop ?_⟩
            rw [hMa]; exact hr
    exact main (J.pre (some a0)) a0 (by omega)

open Classical in
/-- The one unguarded skip after the climb. -/
@[expose] noncomputable def skipTo (M : Nat → Option Nat) (All : Nat → Prop) : Option Nat → Option Nat
  | none => none
  | some a => if All a then M a else some a

section
variable {K : CState}

theorem chain_lin {h z a : Nat} (cz : Chain K h z) (ca : Chain K h a) :
    Chain K z a ∨ Chain K a z := by
  induction cz generalizing a with
  | refl _ => exact Or.inl ca
  | @step v p z e rest ih =>
    cases ca with
    | refl _ => exact Or.inr (Chain.step e rest)
    | @step _ q _ e' rest' =>
      rw [e] at e'
      cases e'
      exact ih rest'

theorem chain_antisymm (acyc : ∀ v p, K.hdr v = some p → ¬ Chain K p v) {a b : Nat}
    (ab : Chain K a b) (ba : Chain K b a) : a = b := by
  cases ab with
  | refl _ => rfl
  | @step _ p _ e rest => exact absurd (rest.trans ba) (acyc a p e)

theorem chain_between (acyc : ∀ v p, K.hdr v = some p → ¬ Chain K p v) {h z a p : Nat}
    (ca : Chain K h a) (e : K.hdr a = some p) (cz : Chain K h z) (zp : Chain K z p) :
    Chain K z a ∨ z = p := by
  rcases chain_lin cz ca with c | c
  · exact Or.inl c
  · cases c with
    | refl _ => exact Or.inl (Chain.refl _)
    | @step _ q _ e' rest =>
      rw [e] at e'
      cases e'
      exact Or.inr (chain_antisymm acyc rest zp).symm

theorem chain_end {h z a : Nat} (ca : Chain K h a) (e : K.hdr a = none) (cz : Chain K h z) :
    Chain K z a := by
  rcases chain_lin cz ca with c | c
  · exact c
  · cases c with
    | refl _ => exact Chain.refl _
    | step e' _ => rw [e] at e'; cases e'

variable {J : NJungle Nat} {All : Nat → Prop} {lam : Option Nat}

/-- Reaching a chain end: everything before is good, so the end position is good. -/
theorem inv_end {h1 a : Nat} (ca : Chain K h1 a) (e : K.hdr a = none) (ga : Good J All lam a)
    (pa : ∀ z, Chain K h1 z → Chain K z a → z ≠ a → Good J All lam z) :
    Inv K J All lam h1 none := by
  intro z cz
  have c := chain_end ca e cz
  by_cases eq : z = a
  · subst eq; exact ga
  · exact pa z cz c eq

/-- Jumping from a good position `a` to its own static target `r`. -/
theorem sigma_jump
    (hB : ∀ k p, K.hdr k = some p → ¬ J.Anc p k →
      All p ∧ ∀ c, NcaO J c k p → ∀ q, (J.Anc q k ∨ J.Anc q p) → AncO J c (some q) →
        c ≠ some q → All q)
    (acyc : ∀ v p, K.hdr v = some p → ¬ Chain K p v)
    {h1 a h1a : Nat} {lama : Option Nat}
    (ca : Chain K h1 a) (ea : K.hdr a = some h1a) (nla : NcaO J lama a h1a)
    (ga : Good J All lam a)
    (pa : ∀ z, Chain K h1 z → Chain K z a → z ≠ a → Good J All lam z)
    (r : Option Nat) (hr : SigmaIs K J All lama h1a r) :
    Inv K J All lam h1 r := by
  have all_after : ∀ z, Chain K h1a z →
      (∀ w', Chain K h1a w' → Chain K w' z → Good J All lama w') → All z :=
    fun z cz hyp => candint hB ea nla z cz (fun w' c1 c2 => hyp w' c1 c2)
  have mid : ∀ z, Chain K h1 z → (Chain K z a → z ≠ a → Good J All lam z) →
      (z ≠ a → Chain K a z → Chain K h1a z) := by
    intro z _ _ ne c
    cases c with
    | refl _ => exact absurd rfl ne
    | step e' rest => rw [ea] at e'; cases e'; exact rest
  cases r with
  | none =>
    intro z cz
    rcases chain_lin cz ca with c | c
    · by_cases eq : z = a
      · subst eq; exact ga
      · exact pa z cz c eq
    · by_cases eq : z = a
      · subst eq; exact ga
      · have rest := mid z cz (fun c' ne' => pa z cz c' ne') eq c
        have al := all_after z rest (fun w' c1 _ => hr.1 w' c1)
        exact fun h => h.2 al
  | some t =>
    obtain ⟨⟨ct, hz⟩, _⟩ := hr
    refine ⟨ca.trans (Chain.step ea ct), fun z cz zt hne => ?_⟩
    rcases chain_lin cz ca with c | c
    · by_cases eq : z = a
      · subst eq; exact ga
      · exact pa z cz c eq
    · by_cases eq : z = a
      · subst eq; exact ga
      · have rest := mid z cz (fun c' ne' => pa z cz c' ne') eq c
        have al := all_after z rest (fun w' c1 c2 => hz w' c1 (c2.trans zt)
          (fun eq' => hne (by subst eq'; exact (chain_antisymm acyc c2 zt).symm)))
        exact fun h => h.2 al

/-- The climb keeps the invariant and stops at an ancestor of `λ`. -/
theorem climb_out
    (hB : ∀ k p, K.hdr k = some p → ¬ J.Anc p k →
      All p ∧ ∀ c, NcaO J c k p → ∀ q, (J.Anc q k ∨ J.Anc q p) → AncO J c (some q) →
        c ≠ some q → All q)
    (acyc : ∀ v p, K.hdr v = some p → ¬ Chain K p v)
    {w h1 : Nat} (M : Nat → Option Nat)
    (hMun : ∀ v, ¬ (All v ∧ J.pre (some v) < J.pre (some w)) → M v = K.hdr v)
    (hMpr : ∀ v, All v → J.pre (some v) < J.pre (some w) →
      (K.hdr v = none → M v = none) ∧ ∀ h1v lamv, K.hdr v = some h1v → NcaO J lamv v h1v →
        SigmaIs K J All lamv h1v (M v)) :
    ∀ s r, Climb M J lam s r → Inv K J All lam h1 s →
      Inv K J All lam h1 r ∧ ∀ a, r = some a → AncO J (some a) lam := by
  intro s r cl
  induction cl with
  | done => exact fun h => ⟨h, fun a h => by cases h⟩
  | @stop a ha => exact fun h => ⟨h, fun b hb => by cases hb; exact ha⟩
  | @up a r ha rest ih =>
    intro hinv
    obtain ⟨ca, pa⟩ := hinv
    have ga : Good J All lam a := fun h => ha h.1
    apply ih
    by_cases pr : All a ∧ J.pre (some a) < J.pre (some w)
    · obtain ⟨hn, hs⟩ := hMpr a pr.1 pr.2
      cases hk : K.hdr a with
      | none => rw [hn hk]; exact inv_end ca hk ga pa
      | some h1a =>
        obtain ⟨lama, nla⟩ := nca_existsO J a h1a
        exact sigma_jump hB acyc ca hk nla ga pa (M a) (hs h1a lama hk nla)
    · rw [hMun a pr]
      cases hk : K.hdr a with
      | none => exact inv_end ca hk ga pa
      | some p =>
        refine ⟨ca.trans (Chain.step hk (Chain.refl p)), fun z cz zp zne => ?_⟩
        rcases chain_between acyc ca hk cz zp with c | c
        · by_cases eq : z = a
          · subst eq; exact ga
          · exact pa z cz c eq
        · exact absurd c zne

/-- **R3, detach exactness.**  When `w`'s turn comes, the climb from `H[w]` over the current map
followed by the unguarded skip yields the static target `σ(w)`. -/
theorem detach_exact
    (hB : ∀ k p, K.hdr k = some p → ¬ J.Anc p k →
      All p ∧ ∀ c, NcaO J c k p → ∀ q, (J.Anc q k ∨ J.Anc q p) → AncO J c (some q) →
        c ≠ some q → All q)
    (acyc : ∀ v p, K.hdr v = some p → ¬ Chain K p v)
    {w h1 : Nat} (e0 : K.hdr w = some h1) (nl : NcaO J lam w h1) (M : Nat → Option Nat)
    (hMun : ∀ v, ¬ (All v ∧ J.pre (some v) < J.pre (some w)) → M v = K.hdr v)
    (hMpr : ∀ v, All v → J.pre (some v) < J.pre (some w) →
      (K.hdr v = none → M v = none) ∧ ∀ h1v lamv, K.hdr v = some h1v → NcaO J lamv v h1v →
        SigmaIs K J All lamv h1v (M v))
    {s : Option Nat} (cl : Climb M J lam (some h1) s) :
    SigmaIs K J All lam h1 (skipTo M All s) := by
  have start : Inv K J All lam h1 (some h1) :=
    ⟨Chain.refl h1, fun z c1 c2 ne => absurd (chain_antisymm acyc c2 c1) ne⟩
  obtain ⟨hinv, hA⟩ := climb_out hB acyc M hMun hMpr (some h1) s cl start
  cases s with
  | none => exact ⟨hinv, fun a h => by cases h⟩
  | some a =>
    by_cases al : All a
    · have e : skipTo M All (some a) = M a := by unfold skipTo; simp [al]
      rw [e]
      have ne : a ≠ w := by
        intro eq; subst eq
        exact acyc a h1 e0 hinv.1
      have anc : J.Anc a w := ancO_some.mp (ancO_trans (hA a rfl) nl.1)
      obtain ⟨hn, hs⟩ := hMpr a al (proper_ancestor_pre_lt' anc ne)
      have ga : Good J All lam a := fun h => h.2 al
      cases hk : K.hdr a with
      | none =>
        rw [hn hk]
        exact ⟨inv_end hinv.1 hk ga hinv.2, fun b hb => by cases hb⟩
      | some h1a =>
        obtain ⟨lama, nla⟩ := nca_existsO J a h1a
        have hsg := hs h1a lama hk nla
        refine ⟨sigma_jump hB acyc hinv.1 hk nla ga hinv.2 (M a) hsg, fun t ht => ?_⟩
        obtain ⟨at_, nt⟩ := hsg.2 t ht
        exact ⟨ancO_trans (ancO_trans at_ nla.1) (hA a rfl), nt⟩
    · have e : skipTo M All (some a) = some a := by unfold skipTo; simp [al]
      rw [e]
      exact ⟨hinv, fun b hb => by cases hb; exact ⟨hA _ rfl, al⟩⟩

end

/-- Phase 2 as a run over the candidates in preorder: each candidate (all earlier candidates
already processed) climbs over the current map, skips once and writes its entry. -/
inductive DetachRun (K : CState) (J : NJungle Nat) (All : Nat → Prop) :
    List Nat → (Nat → Option Nat) → Prop
  | nil : DetachRun K J All [] K.hdr
  | snocN {l : List Nat} {M : Nat → Option Nat} {w : Nat} :
      DetachRun K J All l M → (∀ v ∈ l, J.pre (some v) < J.pre (some w) ∧ All v) →
      (∀ v, All v → J.pre (some v) < J.pre (some w) → v ∈ l) → All w →
      K.hdr w = none → DetachRun K J All (l ++ [w]) (fun v => if v = w then none else M v)
  | snocS {l : List Nat} {M : Nat → Option Nat} {w h1 : Nat} {lam : Option Nat}
      {s : Option Nat} :
      DetachRun K J All l M → (∀ v ∈ l, J.pre (some v) < J.pre (some w) ∧ All v) →
      (∀ v, All v → J.pre (some v) < J.pre (some w) → v ∈ l) → All w →
      K.hdr w = some h1 → NcaO J lam w h1 → Climb M J lam (some h1) s →
      DetachRun K J All (l ++ [w]) (fun v => if v = w then skipTo M All s else M v)

variable {K : CState} {J : NJungle Nat} {All : Nat → Prop}

/-- **R3 for the whole phase**: every processed candidate holds its static target; entries of
non-candidates are untouched. -/
theorem detach_run
    (hB : ∀ k p, K.hdr k = some p → ¬ J.Anc p k →
      All p ∧ ∀ c, NcaO J c k p → ∀ q, (J.Anc q k ∨ J.Anc q p) → AncO J c (some q) →
        c ≠ some q → All q)
    (acyc : ∀ v p, K.hdr v = some p → ¬ Chain K p v)
    {l : List Nat} {M : Nat → Option Nat} (run : DetachRun K J All l M) :
    (∀ v, v ∉ l → M v = K.hdr v) ∧
    ∀ v ∈ l, (K.hdr v = none → M v = none) ∧ ∀ h1v lamv, K.hdr v = some h1v →
      NcaO J lamv v h1v → SigmaIs K J All lamv h1v (M v) := by
  induction run with
  | nil => exact ⟨fun _ _ => rfl, fun v hv => by simp at hv⟩
  | @snocN l M w run' pre cov aw hw ih =>
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have : v ≠ w := fun e => hv (by simp [e])
      have nl : v ∉ l := fun m => hv (by simp [m])
      simp only [if_neg this]; exact ih.1 v nl
    · by_cases e : v = w
      · subst e
        refine ⟨fun _ => by simp, fun h1v lamv hk _ => ?_⟩
        rw [hw] at hk; cases hk
      · have mem : v ∈ l := by simpa [e] using hv
        simp only [if_neg e]; exact ih.2 v mem
  | @snocS l M w h1 lam s run' pre cov aw hw nl cl ih =>
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have : v ≠ w := fun e => hv (by simp [e])
      have nl' : v ∉ l := fun m => hv (by simp [m])
      simp only [if_neg this]; exact ih.1 v nl'
    · by_cases e : v = w
      · subst e
        refine ⟨fun h => (by rw [hw] at h; cases h), fun h1v lamv hk nlv => ?_⟩
        rw [hw] at hk; cases hk
        have := nca_unique J nlv nl
        subst this
        simp only [if_pos rfl]
        refine detach_exact hB acyc hw nl M ?_ ?_ cl
        · intro v hv
          have : v ∉ l := fun m => hv ⟨(pre v m).2, (pre v m).1⟩
          exact ih.1 v this
        · intro v hv1 hv2
          exact ih.2 v (cov v hv1 hv2)
      · have mem : v ∈ l := by simpa [e] using hv
        simp only [if_neg e]; exact ih.2 v mem

theorem chain_up {K : CState} {J : NJungle Nat} (hl : ∀ v p, K.hdr v = some p → J.Anc p v)
    {u h : Nat} (ch : Chain K u h) : J.Anc h u := by
  induction ch with
  | refl _ => exact ancestor_refl' _ _
  | @step v p z e rest ih => exact ancestor_trans' ih (hl v p e)

/-- **`DetachRun`'s evolving map keeps the header invariant.** Whatever `M` a run has reached,
every entry it holds still points to a proper ancestor -- the loop invariant `DetachRun`'s own
existence construction needs to keep calling `climb_exists` at each further step. Proved by
unpacking `detach_run`'s own characterization of `M` (outside the processed list it is literally
`K.hdr`; inside, `SigmaIs`'s `Inv` clause gives a `K`-chain from the candidate's original header,
which `chain_up` lifts to an ancestor fact). -/
theorem m_anc_of_run
    (hB : ∀ k p, K.hdr k = some p → ¬ J.Anc p k →
      All p ∧ ∀ c, NcaO J c k p → ∀ q, (J.Anc q k ∨ J.Anc q p) → AncO J c (some q) →
        c ≠ some q → All q)
    (acyc : ∀ v p, K.hdr v = some p → ¬ Chain K p v)
    (hK : ∀ v p, K.hdr v = some p → J.Anc p v ∧ p ≠ v)
    {l : List Nat} {M : Nat → Option Nat} (run : DetachRun K J All l M)
    (v p : Nat) (hv : M v = some p) : J.Anc p v ∧ p ≠ v := by
  obtain ⟨hout, hin⟩ := detach_run hB acyc run
  by_cases hl : v ∈ l
  · obtain ⟨hnone, hsome⟩ := hin v hl
    cases hk : K.hdr v with
    | none => rw [hnone hk] at hv; cases hv
    | some h1v =>
      obtain ⟨lamv, hlamv⟩ := nca_existsO J v h1v
      have hsig := hsome h1v lamv hk hlamv
      rw [hv] at hsig
      have hchain : Chain K h1v p := hsig.1.1
      have hancp : J.Anc p h1v := chain_up (fun a b e => (hK a b e).1) hchain
      have hancw : J.Anc h1v v := (hK v h1v hk).1
      refine ⟨ancestor_trans' hancp hancw, ?_⟩
      intro he
      exact (hK v h1v hk).2 (ancestor_antisymm' (he ▸ hancp) hancw).symm
  · rw [hout v hl] at hv
    exact hK v p hv

/-- **`DetachRun` exists.** Phase 2's run over a candidate list `vs`, sorted increasing in
jungle preorder, can always be built: process `vs` one vertex at a time, extending the run via
`snocN`/`snocS` depending on whether the candidate has a header, discharging each of `snocS`'s
own existence obligations by `nca_existsO` and `climb_exists` (the latter fed `m_anc_of_run`'s
invariant for the evolving map built so far). This is `irred:alg:inc-driver`/`dec-driver`'s
shared blocker, closed. -/
theorem detachRun_exists
    (hB : ∀ k p, K.hdr k = some p → ¬ J.Anc p k →
      All p ∧ ∀ c, NcaO J c k p → ∀ q, (J.Anc q k ∨ J.Anc q p) → AncO J c (some q) →
        c ≠ some q → All q)
    (acyc : ∀ v p, K.hdr v = some p → ¬ Chain K p v)
    (hK : ∀ v p, K.hdr v = some p → J.Anc p v ∧ p ≠ v)
    (vs : List Nat) (hsort : vs.Pairwise (fun a b => J.pre (some a) < J.pre (some b)))
    (hmem : ∀ v, All v ↔ v ∈ vs) :
    ∃ M, DetachRun K J All vs M := by
  have main : ∀ k, k ≤ vs.length → ∃ M, DetachRun K J All (vs.take k) M := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨K.hdr, by simpa using DetachRun.nil⟩
    | succ k ih =>
      intro hk
      obtain ⟨M, run⟩ := ih (by omega)
      have hlt : k < vs.length := by omega
      have eq : vs = vs.take k ++ vs[k] :: vs.drop (k + 1) := by
        rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
      have tk : vs.take (k + 1) = vs.take k ++ [vs[k]] := by
        rw [List.take_succ, List.getElem?_eq_getElem hlt]; simp
      have sort' := hsort
      rw [eq, List.pairwise_append, List.pairwise_cons] at sort'
      obtain ⟨sortTake, ⟨crossTail, sortTail⟩, crossAll⟩ := sort'
      have hvk : vs[k] ∈ vs := List.getElem_mem hlt
      have hpre : ∀ v ∈ vs.take k, J.pre (some v) < J.pre (some vs[k]) ∧ All v := fun v hv =>
        ⟨crossAll v hv vs[k] List.mem_cons_self, (hmem v).mpr (by rw [eq]; exact List.mem_append_left _ hv)⟩
      have hcov : ∀ v, All v → J.pre (some v) < J.pre (some vs[k]) → v ∈ vs.take k := by
        intro v hAv hvlt
        have hvvs : v ∈ vs := (hmem v).mp hAv
        rw [eq, List.mem_append, List.mem_cons] at hvvs
        rcases hvvs with hin | rfl | hin
        · exact hin
        · omega
        · exact absurd (crossTail v hin) (by omega)
      have haw : All vs[k] := (hmem vs[k]).mpr hvk
      rw [tk]
      cases hkw : K.hdr vs[k] with
      | none => exact ⟨_, DetachRun.snocN run hpre hcov haw hkw⟩
      | some h1 =>
        obtain ⟨lam, hlam⟩ := nca_existsO J vs[k] h1
        obtain ⟨s, hs⟩ := climb_exists J lam (m_anc_of_run hB acyc hK run) (some h1)
        exact ⟨_, DetachRun.snocS run hpre hcov haw hkw hlam hs⟩
  obtain ⟨M, run⟩ := main vs.length (Nat.le_refl _)
  rw [List.take_length] at run
  exact ⟨M, run⟩

/-- Chain links climb the tree, so the pre-state chain of a collapse is acyclic. -/
theorem collapse_acyclic (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) :
    ∀ v p, (collapse (Flow.ofConfiguration C verts) O).hdr v = some p →
      ¬ Chain (collapse (Flow.ofConfiguration C verts) O) p v := by
  obtain ⟨lam1, _, _, _⟩ := laminarity C verts edgeIn parentIn memO sort
  intro v p e ch
  have a1 := chain_up (K := collapse (Flow.ofConfiguration C verts) O) (fun v p e => (lam1 v p e).1) ch
  obtain ⟨a2, ne, _⟩ := lam1 v p e
  exact ne (ancestor_antisymm' a2 a1)

/-- **R3, identification (target exists).**  The static target `t` is the first non-candidate
element of the pre-state chain: every chain element strictly before it is a candidate, and `t`
itself is not. -/
theorem sigma_first_some
    (hB : ∀ k p, K.hdr k = some p → ¬ J.Anc p k →
      All p ∧ ∀ c, NcaO J c k p → ∀ q, (J.Anc q k ∨ J.Anc q p) → AncO J c (some q) →
        c ≠ some q → All q)
    (acyc : ∀ v p, K.hdr v = some p → ¬ Chain K p v)
    {w h1 : Nat} {lam : Option Nat} (e0 : K.hdr w = some h1) (nl : NcaO J lam w h1)
    {t : Nat} (hs : SigmaIs K J All lam h1 (some t)) :
    (∀ z, Chain K h1 z → Chain K z t → z ≠ t → All z) ∧ ¬ All t := by
  obtain ⟨⟨_, hg⟩, ht⟩ := hs
  refine ⟨fun z cz zt zne => ?_, (ht t rfl).2⟩
  refine candint hB e0 nl z cz (fun w' c1 c2 bad => ?_)
  have wt : Chain K w' t := c2.trans zt
  by_cases eq : w' = t
  · subst eq
    exact zne (chain_antisymm acyc c2 zt).symm
  · exact hg w' c1 wt eq bad

/-- **R3, identification (no target).**  Every element of the chain is a candidate. -/
theorem sigma_first_none
    (hB : ∀ k p, K.hdr k = some p → ¬ J.Anc p k →
      All p ∧ ∀ c, NcaO J c k p → ∀ q, (J.Anc q k ∨ J.Anc q p) → AncO J c (some q) →
        c ≠ some q → All q)
    {w h1 : Nat} {lam : Option Nat} (e0 : K.hdr w = some h1) (nl : NcaO J lam w h1)
    (hs : SigmaIs K J All lam h1 none) : ∀ z, Chain K h1 z → All z :=
  fun z cz => candint hB e0 nl z cz (fun w' c1 _ => hs.1 w' c1)

end LNF.Irreducible
