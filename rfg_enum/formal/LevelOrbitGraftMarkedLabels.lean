module
public import LevelOrbitCanonicalGraftReturnData

@[expose] public section

/-! The full reconstruction labels preserve literal seeds and every
mark/child color supported on those seeds. Frees carry none of these colors. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem level_orbit_graft_seed_decode_iff (vertices : List V) (complete : ∀ v, v ∈ vertices)
    {E : V → V → Prop} {h : V} {seeds : V → Prop} (flow : Flow E h)
    (seedNonroot : ∀ s, seeds s → s ≠ h) (a : LevelOrbitGraftVertex E h seeds) :
    levelGraftSeeds (fun _ v => seeds v.val) a ↔ seeds (levelOrbitGraftDecode a) := by
  cases a with
  | none =>
      constructor
      · exact False.elim
      · intro seed
        exact False.elim (seedNonroot h seed rfl)
  | some a =>
      cases a with
      | inl pair => exact Iff.rfl
      | inr f =>
          constructor
          · exact False.elim
          · intro seed
            exact False.elim
              (level_orbit_free_has_no_seed vertices complete flow seedNonroot f.property seed)

theorem level_orbit_graft_seed_encode_iff (vertices : List V) (complete : ∀ v, v ∈ vertices)
    {E : V → V → Prop} {h : V} {seeds : V → Prop} (flow : Flow E h)
    (seedNonroot : ∀ s, seeds s → s ≠ h) (a : V) :
    levelGraftSeeds (fun _ v => seeds v.val) (levelOrbitGraftEncode E h seeds a) ↔ seeds a := by
  have result := level_orbit_graft_seed_decode_iff vertices complete flow seedNonroot
    (levelOrbitGraftEncode E h seeds a)
  simpa only [level_orbit_graft_decode_encode] using result

theorem level_orbit_graft_color_decode_iff (vertices : List V) (complete : ∀ v, v ∈ vertices)
    {E : V → V → Prop} {h : V} {seeds : V → Prop} (flow : Flow E h)
    (seedNonroot : ∀ s, seeds s → s ≠ h) (color : V → Prop)
    (colorIsSeed : ∀ v, color v → seeds v) (a : LevelOrbitGraftVertex E h seeds) :
    levelGraftSeeds (fun _ v => color v.val) a ↔ color (levelOrbitGraftDecode a) := by
  cases a with
  | none =>
      constructor
      · exact False.elim
      · intro colored
        exact False.elim (seedNonroot h (colorIsSeed h colored) rfl)
  | some a =>
      cases a with
      | inl pair => exact Iff.rfl
      | inr f =>
          constructor
          · exact False.elim
          · intro colored
            exact False.elim (level_orbit_free_has_no_seed vertices complete flow seedNonroot
              f.property (colorIsSeed f.val colored))

theorem level_orbit_graft_color_encode_iff (vertices : List V) (complete : ∀ v, v ∈ vertices)
    {E : V → V → Prop} {h : V} {seeds : V → Prop} (flow : Flow E h)
    (seedNonroot : ∀ s, seeds s → s ≠ h) (color : V → Prop)
    (colorIsSeed : ∀ v, color v → seeds v) (a : V) :
    levelGraftSeeds (fun _ v => color v.val) (levelOrbitGraftEncode E h seeds a) ↔ color a := by
  have result := level_orbit_graft_color_decode_iff vertices complete flow seedNonroot color colorIsSeed
    (levelOrbitGraftEncode E h seeds a)
  simpa only [level_orbit_graft_decode_encode] using result

end ReducibleFlow.Formal

