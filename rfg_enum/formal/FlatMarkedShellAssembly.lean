module
public import FlatMarkedEligiblePool

@[expose] public section

/-! Independent full physical one-shell data and assembly. Only local
DAG/coverage/core conditions are fields; assembled graph correctness is proved. -/
namespace ReducibleFlow.Formal
universe u
variable {C L P : Type u}

structure FlatMarkedShellData (C L P : Type u) (portal : C) (entry focus : P) where
  cone : FlatMarkedConeData C portal
  limbo : FlatMarkedLimboData L P
  core : FlatStrongGraph P entry
  nextValid : T1T2Collapse core.val focus
  portalHits : P → Prop
  portalSupported : ∀ p, portalHits p → p = entry ∨ ¬ Reach (deleteVertex core.val entry) focus p
  limboSupported : ∀ p l, limbo.snd.snd.val p l → p = entry ∨ ¬ Reach (deleteVertex core.val entry) focus p
  portalCovered : (∀ _l : L, False) → ∃ p, portalHits p

def flatMarkedShellRelation {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) : Sum C (Sum L P) → Sum C (Sum L P) → Prop
  | .inl a, .inl b => data.cone.fst.val.val a b
  | .inl _a, .inr (.inl _) => False
  | .inl a, .inr (.inr b) => b = focus ∧ data.cone.snd.val a
  | .inr (.inl a), .inl b => b = portal ∧ data.limbo.snd.fst.val a
  | .inr (.inl a), .inr (.inl b) => data.limbo.fst.val a b
  | .inr (.inl _), .inr (.inr _) => False
  | .inr (.inr a), .inl b => b = portal ∧ data.portalHits a
  | .inr (.inr a), .inr (.inl b) => data.limbo.snd.snd.val a b
  | .inr (.inr a), .inr (.inr b) => data.core.val a b

/-- Strongness of the WHOLE assembled graph is derived from independent
single-source cone, limbo source/sink coverage and conditional portal hits. -/
theorem flat_marked_shell_assembly_strong (cones : FiniteListing C) (limbos : FiniteListing L)
    {portal : C} {entry focus : P} (data : FlatMarkedShellData C L P portal entry focus) :
    Strong (flatMarkedShellRelation data) := by
  let E := flatMarkedShellRelation data
  let coneVertex : C → Sum C (Sum L P) := Sum.inl
  let limboVertex : L → Sum C (Sum L P) := fun l => Sum.inr (Sum.inl l)
  let coreVertex : P → Sum C (Sum L P) := fun p => Sum.inr (Sum.inr p)
  have conePath : ∀ a b, Reach data.cone.fst.val.val a b → Reach E (coneVertex a) (coneVertex b) :=
    fun _ _ path => reach_map coneVertex (fun _ _ edge => edge) path
  have limboPath : ∀ a b, Reach data.limbo.fst.val a b → Reach E (limboVertex a) (limboVertex b) :=
    fun _ _ path => reach_map limboVertex (fun _ _ edge => edge) path
  have corePath : ∀ a b, Reach E (coreVertex a) (coreVertex b) :=
    fun a b => reach_map coreVertex (fun _ _ edge => edge) (data.core.property.1 a b)
  have coneDrain : ∀ c, Reach E (coneVertex c) (coreVertex focus) := by
    intro c
    obtain ⟨s, sink, path⟩ := dag_reaches_sink cones data.cone.fst.val.property c
    exact .tail (conePath c s path) ⟨rfl, data.cone.snd.property s sink⟩
  have limboDrain : ∀ l, Reach E (limboVertex l) (coneVertex portal) := by
    intro l
    obtain ⟨s, sink, path⟩ := dag_reaches_sink limbos data.limbo.fst.property l
    exact .tail (limboPath l s path) ⟨rfl, data.limbo.snd.fst.property s sink⟩
  have coreFeedsLimbo : ∀ p l, Reach E (coreVertex p) (limboVertex l) := by
    intro p l
    obtain ⟨s, source, path⟩ := dag_source_reaches limbos data.limbo.fst.property l
    obtain ⟨q, edge⟩ := data.limbo.snd.snd.property s source
    have fed : Reach E (coreVertex p) (limboVertex s) := .tail (corePath p q) edge
    exact reach_trans fed (limboPath s l path)
  have coreFeedsPortal : ∀ p, Reach E (coreVertex p) (coneVertex portal) := by
    intro p
    classical
    by_cases occupied : ∃ l : L, True
    · obtain ⟨l, _⟩ := occupied
      exact reach_trans (coreFeedsLimbo p l) (limboDrain l)
    · have empty : ∀ l : L, False := fun l => occupied ⟨l, trivial⟩
      obtain ⟨q, hit⟩ := data.portalCovered empty
      exact .tail (corePath p q) ⟨rfl, hit⟩
  have portalFeedsCone : ∀ c, Reach E (coneVertex portal) (coneVertex c) := by
    intro c
    obtain ⟨s, source, path⟩ := dag_source_reaches cones data.cone.fst.val.property c
    have same := (data.cone.fst.property s).mp source
    exact conePath portal c (same ▸ path)
  have toEntry : ∀ a, Reach E a (coreVertex entry) := by
    intro a
    cases a with
    | inl c => exact reach_trans (coneDrain c) (corePath focus entry)
    | inr a =>
      cases a with
      | inl l => exact reach_trans (limboDrain l) (reach_trans (coneDrain portal) (corePath focus entry))
      | inr p => exact corePath p entry
  have fromEntry : ∀ b, Reach E (coreVertex entry) b := by
    intro b
    cases b with
    | inl c => exact reach_trans (coreFeedsPortal entry) (portalFeedsCone c)
    | inr b =>
      cases b with
      | inl l => exact coreFeedsLimbo entry l
      | inr p => exact corePath entry p
  exact fun a b => reach_trans (toEntry a) (fromEntry b)

theorem flat_marked_shell_assembly_loopless {portal : C} {entry focus : P}
    (data : FlatMarkedShellData C L P portal entry focus) : Loopless (flatMarkedShellRelation data) := by
  intro a edge
  cases a with
  | inl c => exact data.cone.fst.val.property c c edge .refl
  | inr a =>
    cases a with
    | inl l => exact data.limbo.fst.property l l edge .refl
    | inr p => exact data.core.property.2.2 p edge

end ReducibleFlow.Formal

