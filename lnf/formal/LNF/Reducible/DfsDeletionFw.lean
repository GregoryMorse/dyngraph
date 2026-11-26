module

public import LNF.Reducible.DfsDeletionInit

public section

/-! The per-vertex framework facts of the deletion run (all `FrameworkFacts` fields except
    `inside`), derived from the final-state facts `DelFinal` (stamp iff-statements, ranges,
    coverage, window).  `DelFinal` is what the run-level invariants must establish; it is stated
    here as an explicit target, not assumed anywhere in the backend. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

/-- old window predicate (old stamps against the window `[c0, c1]`) -/
def WinO (c0 c1 : Nat) (a b : W → Nat) (z : W) : Prop :=
  (c0 ≤ a z ∧ a z ≤ c1) ∨ (c0 ≤ b z ∧ b z ≤ c1)

/-- new window predicate (new stamps) -/
def WinN (c0 c1 : Nat) (f : DS W) (z : W) : Prop :=
  (c0 ≤ f.pre z ∧ f.pre z ≤ c1) ∨ (c0 ≤ f.post z ∧ f.post z ≤ c1)

structure DelFinal (c0 c1 : Nat) (a b : W → Nat) (y : W) (f : DS W) : Prop where
  pre_iff : ∀ z, (z, false) ∈ f.lg ↔ (z ∈ f.vis ∧ c0 ≤ a z)
  post_iff : ∀ z, (z, true) ∈ f.lg ↔ (z ∈ f.vis ∧ b z ≤ c1)
  pre_rng : ∀ z, (z, false) ∈ f.lg → c0 ≤ f.pre z ∧ f.pre z ≤ c1
  post_rng : ∀ z, (z, true) ∈ f.lg → c0 ≤ f.post z ∧ f.post z ≤ c1
  pre_fr : ∀ z, (z, false) ∉ f.lg → f.pre z = a z
  post_fr : ∀ z, (z, true) ∉ f.lg → f.post z = b z
  cov1 : ∀ v, c0 ≤ a v → a v ≤ c1 → v ∈ f.vis
  cov2 : ∀ v, c0 ≤ b v → b v ≤ c1 → v ∈ f.vis
  win : ∀ z ∈ f.vis, a z ≤ c1 ∧ c0 ≤ b z
  c0c1 : c0 ≤ c1
  c1y : b y ≤ c1

structure FwGenD (c0 c1 : Nat) (a b : W → Nat) (f : DS W) : Prop where
  outside_pre : ∀ z, ¬ WinO c0 c1 a b z → f.pre z = a z
  outside_post : ∀ z, ¬ WinO c0 c1 a b z → f.post z = b z
  same_window : ∀ z, WinN c0 c1 f z ↔ WinO c0 c1 a b z
  early_pre : ∀ z, a z < c0 → f.pre z = a z
  late_target : ∀ (E : W → W → Prop) u v, E u v → (∀ u v, E u v → ¬ b u < a v) →
    c1 < f.pre v → ¬ f.post u < f.pre v

theorem fw_gen_del (c0 c1 : Nat) (a b : W → Nat) (y : W) (f : DS W) (F : DelFinal c0 c1 a b y f) :
    FwGenD c0 c1 a b f := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply F.pre_fr
    intro hl
    obtain ⟨hv, h1⟩ := (F.pre_iff z).mp hl
    exact hz (Or.inl ⟨h1, (F.win z hv).1⟩)
  · intro z hz
    apply F.post_fr
    intro hl
    obtain ⟨hv, h1⟩ := (F.post_iff z).mp hl
    exact hz (Or.inr ⟨(F.win z hv).2, h1⟩)
  · intro z
    constructor
    · rintro (h | h)
      · by_cases hl : (z, false) ∈ f.lg
        · obtain ⟨hv, h1⟩ := (F.pre_iff z).mp hl
          exact Or.inl ⟨h1, (F.win z hv).1⟩
        · rw [F.pre_fr z hl] at h; exact Or.inl h
      · by_cases hl : (z, true) ∈ f.lg
        · obtain ⟨hv, h1⟩ := (F.post_iff z).mp hl
          exact Or.inr ⟨(F.win z hv).2, h1⟩
        · rw [F.post_fr z hl] at h; exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (F.pre_rng z ((F.pre_iff z).mpr ⟨F.cov1 z h.1 h.2, h.1⟩))
      · exact Or.inr (F.post_rng z ((F.post_iff z).mpr ⟨F.cov2 z h.1 h.2, h.2⟩))
  · intro z hz
    apply F.pre_fr
    intro hl
    have := ((F.pre_iff z).mp hl).2
    omega
  · intro E u v hE hold hlt
    have vf : (v, false) ∉ f.lg := fun m => by have := (F.pre_rng v m).2; omega
    rw [F.pre_fr v vf] at hlt ⊢
    intro hp
    by_cases ul : (u, true) ∈ f.lg
    · have := ((F.post_iff u).mp ul).2
      exact hold u v hE (by omega)
    · rw [F.post_fr u ul] at hp
      exact hold u v hE hp

end LNF.Reducible.DfsDel
