module
public import LevelOrbitGraftLabels

@[expose] public section

/-! Canonical extraction supplies independent graft data: actual assembly,
normalized recursive contents and the literal separate escape bits. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}
variable (vertices : List V) (complete : ∀ v, v ∈ vertices)
  {E : V → V → Prop} {h : V} {seeds : V → Prop}
  (strong : Strong E) (flat : Acyclic (deleteVertex E h))
  (seedValid : ∀ s, seeds s → T1T2Collapse E s)

noncomputable def levelOrbitCanonicalGraftData :
    LevelConeGraftData (LevelOrbitConeRoot E h seeds) (LevelOrbitFreeLabel E h seeds)
      (fun x => LevelConeContentVertex E h x.val) where
  assembly := levelOrbitAssemblyData vertices complete strong flat seedValid
  root := fun x => levelConeContentRoot E h x.val
  content := levelOrbitConeContentRelation vertices complete strong flat seedValid
  ownEscape := fun x => by
    classical
    exact decide (E x.val (levelOrbitFocusTarget
      (levelOrbitSelectedFocus vertices complete strong flat seedValid x)))
  freeEscape := fun f => by
    classical
    exact decide (E f.val h)

local notation "data" => levelOrbitCanonicalGraftData vertices complete strong flat seedValid

theorem level_orbit_canonical_graft_own_escape_iff (x : LevelOrbitConeRoot E h seeds) :
    (data).ownEscape x = true ↔ E x.val (levelOrbitFocusTarget
      (levelOrbitSelectedFocus vertices complete strong flat seedValid x)) := by
  classical
  change decide (E x.val (levelOrbitFocusTarget
    (levelOrbitSelectedFocus vertices complete strong flat seedValid x))) = true ↔ _
  simp only [decide_eq_true_eq]

theorem level_orbit_canonical_graft_free_escape_iff (f : LevelOrbitFreeLabel E h seeds) :
    (data).freeEscape f = true ↔ E f.val h := by
  classical
  change decide (E f.val h) = true ↔ _
  simp only [decide_eq_true_eq]

theorem level_orbit_canonical_graft_content_spec : LevelGraftContentSpec data := by
  intro x
  refine ⟨level_orbit_cone_content_strong vertices complete strong flat seedValid x,
    level_orbit_cone_content_flat vertices complete strong flat seedValid x,
    level_orbit_cone_content_loopless vertices complete strong flat seedValid x, ?_⟩
  intro zero
  apply (level_orbit_canonical_graft_own_escape_iff vertices complete strong flat seedValid x).mpr
  exact level_cone_content_zero_degree_root_escape strong flat
    (level_orbit_selected_focus_spec vertices complete strong flat seedValid x) zero

theorem level_orbit_canonical_graft_seed_valid (listing : FiniteListing V)
    (x : LevelOrbitConeRoot E h seeds) (a : LevelConeContentVertex E h x.val) (seed : seeds a.val) :
    T1T2Collapse ((data).content x) a :=
  level_orbit_cone_content_seed_valid vertices complete strong flat seedValid listing x a seed

theorem level_orbit_canonical_graft_assembly_spec (ret : Option V)
    (returnOnlyRoot : ∀ r, ret = some r → ∀ v, v ≠ h → ¬ E r v) :
    LevelAssemblySpec (data).assembly
      (levelGraftAllowedRoots data (fun _ a => seeds a.val))
      (levelOrbitAssemblyFreeReturn E h seeds ret) :=
  level_orbit_assembly_optional_return_spec vertices complete strong flat seedValid ret returnOnlyRoot

theorem level_orbit_canonical_graft_decode_representative
    (node : LevelOrbitAssemblyNode E h seeds) :
    levelOrbitGraftDecode (levelGraftRepresentative data node) = levelOrbitAssemblyRepresentative node := by
  cases node with
  | none => rfl
  | some node => cases node <;> rfl

theorem level_orbit_canonical_graft_decode_focus (x : LevelOrbitConeRoot E h seeds) :
    levelOrbitGraftDecode (levelGraftFocusTarget data x) = levelOrbitFocusTarget
      (levelOrbitSelectedFocus vertices complete strong flat seedValid x) := by
  change levelOrbitGraftDecode
    (levelGraftRepresentative data
      ((levelOrbitSelectedFocus vertices complete strong flat seedValid x).map Sum.inl)) = _
  rw [level_orbit_canonical_graft_decode_representative vertices complete strong flat seedValid]
  cases levelOrbitSelectedFocus vertices complete strong flat seedValid x <;> rfl

end ReducibleFlow.Formal

