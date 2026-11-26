module
public import FlatMarkedShellFactorCounting

@[expose] public section

/-! Actual full-shell fiber over a fixed marked core and its exact pool code. -/
namespace ReducibleFlow.Formal
universe u
variable {C L P : Type u}

abbrev FlatMarkedCorePool {entry : P} (core : FlatStrongGraph P entry) (focus : P) :=
  {p : P // p = entry ∨ ¬ Reach (deleteVertex core.val entry) focus p}

abbrev FlatMarkedFixedCoreShell (C L P : Type u) (portal : C) (entry focus : P)
    (core : FlatStrongGraph P entry) :=
  {shell : FlatMarkedShellData C L P portal entry focus // shell.core = core}

def flatMarkedFactorToFixedShell {portal : C} {entry focus : P}
    (core : FlatStrongGraph P entry) (valid : T1T2Collapse core.val focus)
    (code : FlatMarkedShellFactorCode C L (FlatMarkedCorePool core focus) portal) :
    FlatMarkedFixedCoreShell C L P portal entry focus core := by
  let limbo : FlatMarkedLimboData L P := ⟨code.2.1.fst, code.2.1.snd.fst,
    ⟨fun p l => ∃ w : FlatMarkedCorePool core focus, w.val = p ∧ code.2.1.snd.snd.val w l, by
      intro l source
      obtain ⟨w, edge⟩ := code.2.1.snd.snd.property l source
      exact ⟨w.val, w, rfl, edge⟩⟩⟩
  refine ⟨{ cone := code.1
            limbo := limbo
            core := core
            nextValid := valid
            portalHits := fun p => ∃ w : FlatMarkedCorePool core focus, w.val = p ∧ code.2.2.val w
            portalSupported := ?_
            limboSupported := ?_
            portalCovered := ?_ }, rfl⟩
  · rintro p ⟨w, rfl, _⟩; exact w.property
  · rintro p l ⟨w, rfl, _⟩; exact w.property
  · intro empty
    obtain ⟨w, hit⟩ := code.2.2.property empty
    exact ⟨w.val, w, rfl, hit⟩

def flatMarkedFixedShellToFactor {portal : C} {entry focus : P}
    (core : FlatStrongGraph P entry)
    (shell : FlatMarkedFixedCoreShell C L P portal entry focus core) :
    FlatMarkedShellFactorCode C L (FlatMarkedCorePool core focus) portal := by
  have portalSupport : ∀ p, shell.val.portalHits p →
      p = entry ∨ ¬ Reach (deleteVertex core.val entry) focus p := by
    intro p hit
    have support := shell.val.portalSupported p hit
    rw [shell.property] at support
    exact support
  have limboSupport : ∀ p l, shell.val.limbo.snd.snd.val p l →
      p = entry ∨ ¬ Reach (deleteVertex core.val entry) focus p := by
    intro p l hit
    have support := shell.val.limboSupported p l hit
    rw [shell.property] at support
    exact support
  refine ⟨shell.val.cone, ⟨⟨shell.val.limbo.fst, shell.val.limbo.snd.fst, ?_⟩, ?_⟩⟩
  · refine ⟨fun w l => shell.val.limbo.snd.snd.val w.val l, ?_⟩
    intro l source
    obtain ⟨p, edge⟩ := shell.val.limbo.snd.snd.property l source
    exact ⟨⟨p, limboSupport p l edge⟩, edge⟩
  · refine ⟨fun w => shell.val.portalHits w.val, ?_⟩
    intro empty
    obtain ⟨p, hit⟩ := shell.val.portalCovered empty
    exact ⟨⟨p, portalSupport p hit⟩, hit⟩

theorem flat_marked_factor_fixed_shell_factor {portal : C} {entry focus : P}
    (core : FlatStrongGraph P entry) (valid : T1T2Collapse core.val focus)
    (code : FlatMarkedShellFactorCode C L (FlatMarkedCorePool core focus) portal) :
    flatMarkedFixedShellToFactor core (flatMarkedFactorToFixedShell core valid code) = code := by
  rcases code with ⟨cone, ⟨⟨dag, shots, matrix⟩, hits⟩⟩
  have matrixEq : (fun w : FlatMarkedCorePool core focus => fun l =>
      ∃ q : FlatMarkedCorePool core focus, q.val = w.val ∧ matrix.val q l) = matrix.val := by
    funext w l
    apply propext
    constructor
    · rintro ⟨q, same, edge⟩
      exact (Subtype.ext same : q = w) ▸ edge
    · intro edge; exact ⟨w, rfl, edge⟩
  have hitsEq : (fun w : FlatMarkedCorePool core focus =>
      ∃ q : FlatMarkedCorePool core focus, q.val = w.val ∧ hits.val q) = hits.val := by
    funext w
    apply propext
    constructor
    · rintro ⟨q, same, edge⟩
      exact (Subtype.ext same : q = w) ▸ edge
    · intro edge; exact ⟨w, rfl, edge⟩
  unfold flatMarkedFixedShellToFactor flatMarkedFactorToFixedShell
  dsimp only
  simp only [matrixEq, hitsEq]
  rfl

theorem flat_marked_fixed_shell_factor_fixed_shell {portal : C} {entry focus : P}
    (core : FlatStrongGraph P entry) (valid : T1T2Collapse core.val focus)
    (shell : FlatMarkedFixedCoreShell C L P portal entry focus core) :
    flatMarkedFactorToFixedShell core valid (flatMarkedFixedShellToFactor core shell) = shell := by
  have hitsEq : (fun p : P => ∃ w : FlatMarkedCorePool core focus,
      w.val = p ∧ shell.val.portalHits w.val) = shell.val.portalHits := by
    funext p
    apply propext
    constructor
    · rintro ⟨w, rfl, hit⟩; exact hit
    · intro hit
      have support := shell.val.portalSupported p hit
      rw [shell.property] at support
      exact ⟨⟨p, support⟩, rfl, hit⟩
  have matrixEq : (fun p : P => fun l : L => ∃ w : FlatMarkedCorePool core focus,
      w.val = p ∧ shell.val.limbo.snd.snd.val w.val l) = shell.val.limbo.snd.snd.val := by
    funext p l
    apply propext
    constructor
    · rintro ⟨w, rfl, edge⟩; exact edge
    · intro edge
      have support := shell.val.limboSupported p l edge
      rw [shell.property] at support
      exact ⟨⟨p, support⟩, rfl, edge⟩
  apply Subtype.ext
  apply flat_marked_shell_assembly_injective
  funext a b
  rcases a with a | (a | a) <;> rcases b with b | (b | b)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change (b = portal ∧ ∃ w : FlatMarkedCorePool core focus, w.val = a ∧ shell.val.portalHits w.val) =
      (b = portal ∧ shell.val.portalHits a)
    exact congrArg (fun bits => b = portal ∧ bits a) hitsEq
  · change (∃ w : FlatMarkedCorePool core focus, w.val = a ∧ shell.val.limbo.snd.snd.val w.val b) =
      shell.val.limbo.snd.snd.val a b
    exact congrArg (fun edges => edges a b) matrixEq
  · exact congrArg (fun graph : FlatStrongGraph P entry => graph.val a b) shell.property.symm

noncomputable def flatMarkedFixedCoreShellListing (cones : FiniteListing C)
    (limbos : FiniteListing L) (cores : FiniteListing P) {portal : C} {entry focus : P}
    (core : FlatStrongGraph P entry) (valid : T1T2Collapse core.val focus) :
    FiniteListing (FlatMarkedFixedCoreShell C L P portal entry focus core) :=
  let factors := flatMarkedShellFactorListing cones limbos
    (subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex core.val entry) focus p)) portal
  listingFromCover (factors.elements.map (flatMarkedFactorToFixedShell core valid)) (fun shell =>
    List.mem_map.mpr ⟨flatMarkedFixedShellToFactor core shell, factors.complete _,
      flat_marked_fixed_shell_factor_fixed_shell core valid shell⟩)

theorem flat_marked_fixed_core_shell_whole_count (cones : FiniteListing C)
    (limbos : FiniteListing L) (cores : FiniteListing P) {portal : C} {entry focus : P}
    (core : FlatStrongGraph P entry) (valid : T1T2Collapse core.val focus) :
    finiteCardinality ⟨flatMarkedFixedCoreShellListing cones limbos cores (portal := portal) core valid⟩ =
    finiteCardinality ⟨flatMarkedConeListing cones portal⟩ *
      finiteCardinality ⟨flatMarkedLimboListing limbos
        (subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex core.val entry) focus p))⟩ *
      (2 ^ (subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex core.val entry) focus p)).elements.length -
        (if limbos.elements.length = 0 then 1 else 0)) := by
  classical
  let pool := subtypeListing cores (fun p => p = entry ∨ ¬ Reach (deleteVertex core.val entry) focus p)
  rw [cardinality_bijection _ ⟨flatMarkedShellFactorListing cones limbos pool portal⟩
    (flatMarkedFixedShellToFactor core) (flatMarkedFactorToFixedShell core valid)
    (flat_marked_fixed_shell_factor_fixed_shell core valid) (flat_marked_factor_fixed_shell_factor core valid)]
  rw [cardinality_product ⟨flatMarkedConeListing cones portal⟩
    ⟨productListing (flatMarkedLimboListing limbos pool) (flatMarkedPortalBitsListing pool)⟩,
    cardinality_product ⟨flatMarkedLimboListing limbos pool⟩ ⟨flatMarkedPortalBitsListing pool⟩,
    flat_marked_portal_bits_size_count limbos pool, Nat.mul_assoc]

end ReducibleFlow.Formal

