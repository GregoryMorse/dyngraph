module
public import LevelRecursiveAssemblyReturnConstraints
public import LevelAssemblyPhysicalLabelTransport

@[expose] public section

/-! Both complete assembly-family maps with forced exits. Every original
assembly clause, including the optional physical return, is retained. -/
namespace ReducibleFlow.Formal

universe u v w z
variable {C : Type u} {D : Type v} {F : Type w} {G : Type z}

abbrev LevelForcedExitAssembly (C : Type u) (F : Type w) (allowed : C → Prop) (ret : Option F) (forced : C → Prop) :=
  {assembly : LevelAssembly C F allowed ret // ∀ c, forced c → assembly.val.focus c = none}

noncomputable def levelForcedExitAssemblyListing (cones : FiniteListing C) (frees : FiniteListing F)
    (allowed : C → Prop) (ret : Option F) (forced : C → Prop) :
    FiniteListing (LevelForcedExitAssembly C F allowed ret forced) :=
  subtypeListing (levelAssemblyListing cones frees allowed ret) _

theorem level_all_transport_exit (cones : LabelIso C D) (frees : LabelIso F G)
    (data : LevelAssemblyData C F) (c : C) :
    (transportAllLevelAssemblyData cones frees data).focus (cones.forward c) = none ↔ data.focus c = none := by
  change Option.map cones.forward (data.focus (cones.backward (cones.forward c))) = none ↔ _
  rw [cones.left_inverse]
  cases data.focus c <;> simp

theorem level_all_transport_spec_iff (cones : LabelIso C D) (frees : LabelIso F G)
    (data : LevelAssemblyData C F) (sourceAllowed : C → Prop) (targetAllowed : D → Prop) (ret : Option F)
    (allowed : ∀ c, targetAllowed (cones.forward c) ↔ sourceAllowed c) :
    LevelAssemblySpec data sourceAllowed ret ↔
      LevelAssemblySpec (transportAllLevelAssemblyData cones frees data) targetAllowed (ret.map frees.forward) := by
  constructor
  · intro valid
    exact level_all_transport_spec cones frees data sourceAllowed targetAllowed ret valid allowed
  · intro valid
    have compatible : ∀ d, sourceAllowed (cones.backward d) ↔ targetAllowed d := by
      intro d
      have carried := allowed (cones.backward d)
      rw [cones.right_inverse] at carried
      exact carried.symm
    have original := level_all_transport_spec cones.symm frees.symm
      (transportAllLevelAssemblyData cones frees data) targetAllowed sourceAllowed (ret.map frees.forward) valid compatible
    change LevelAssemblySpec
      (transportAllLevelAssemblyData cones.symm frees.symm (transportAllLevelAssemblyData cones frees data))
      sourceAllowed ((ret.map frees.forward).map frees.backward) at original
    rw [level_all_transport_roundtrip, label_iso_option_roundtrip] at original
    exact original

def levelAllAssemblyDataLabels (cones : LabelIso C D) (frees : LabelIso F G) :
    LabelIso (LevelAssemblyData C F) (LevelAssemblyData D G) where
  forward := transportAllLevelAssemblyData cones frees
  backward := transportAllLevelAssemblyData cones.symm frees.symm
  left_inverse := level_all_transport_roundtrip cones frees
  right_inverse := level_all_transport_roundtrip cones.symm frees.symm

def levelAllAssemblyLabels (cones : LabelIso C D) (frees : LabelIso F G)
    (sourceAllowed : C → Prop) (targetAllowed : D → Prop) (ret : Option F)
    (allowed : ∀ c, targetAllowed (cones.forward c) ↔ sourceAllowed c) :
    LabelIso (LevelAssembly C F sourceAllowed ret) (LevelAssembly D G targetAllowed (ret.map frees.forward)) :=
  restrictedLabelIso (levelAllAssemblyDataLabels cones frees) _ _
    (fun data => level_all_transport_spec_iff cones frees data sourceAllowed targetAllowed ret allowed)

def levelForcedExitAssemblyLabels (cones : LabelIso C D) (frees : LabelIso F G)
    (sourceAllowed : C → Prop) (targetAllowed : D → Prop) (ret : Option F)
    (sourceForced : C → Prop) (targetForced : D → Prop)
    (allowed : ∀ c, targetAllowed (cones.forward c) ↔ sourceAllowed c)
    (forced : ∀ c, targetForced (cones.forward c) ↔ sourceForced c) :
    LabelIso (LevelForcedExitAssembly C F sourceAllowed ret sourceForced)
      (LevelForcedExitAssembly D G targetAllowed (ret.map frees.forward) targetForced) :=
  restrictedLabelIso (levelAllAssemblyLabels cones frees sourceAllowed targetAllowed ret allowed) _ _ (fun assembly => by
    constructor
    · intro exits d selected
      have originalForced : sourceForced (cones.backward d) := by
        apply (forced (cones.backward d)).mp
        rw [cones.right_inverse]
        exact selected
      have carried := (level_all_transport_exit cones frees assembly.val (cones.backward d)).mpr
        (exits (cones.backward d) originalForced)
      rw [cones.right_inverse] at carried
      exact carried
    · intro exits c selected
      exact (level_all_transport_exit cones frees assembly.val c).mp (exits (cones.forward c) ((forced c).mpr selected)))

end ReducibleFlow.Formal

