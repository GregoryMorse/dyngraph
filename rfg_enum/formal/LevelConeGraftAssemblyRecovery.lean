module
public import LevelConeGraftValidity
public import LevelAssemblyRelabeling

@[expose] public section

/-! The actual extracted assembly of the independent graft, moved back
through the proved canonical labels, is the original assembly data. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

theorem level_graft_direct_representative_iff (data : LevelConeGraftData C F B)
    (node : Sum C F) :
    levelGraftRelation data none (levelGraftRepresentative data (some node)) ↔
      data.assembly.direct node := by
  constructor
  · rintro ⟨target, direct, same⟩
    have projected := congrArg levelGraftProjection same
    rw [level_graft_projection_representative, level_graft_projection_representative] at projected
    have equal := Option.some.inj projected
    exact equal.symm ▸ direct
  · intro direct
    exact ⟨node, direct, rfl⟩

theorem level_graft_free_representative_iff (data : LevelConeGraftData C F B)
    (f : F) (node : Sum C F) :
    levelGraftRelation data (levelGraftFreeVertex f) (levelGraftRepresentative data (some node)) ↔
      data.assembly.freeEdges f node := by
  constructor
  · rintro (⟨target, edge, same⟩ | ⟨_, same⟩)
    · have projected := congrArg levelGraftProjection same
      rw [level_graft_projection_representative, level_graft_projection_representative] at projected
      have equal := Option.some.inj projected
      exact equal.symm ▸ edge
    · have projected := congrArg levelGraftProjection same
      rw [level_graft_projection_representative] at projected
      cases projected
  · intro edge
    exact Or.inl ⟨node, edge, rfl⟩

variable (cones : FiniteListing C) (frees : FiniteListing F)
  (fibers : ∀ c, FiniteListing (B c)) (data : LevelConeGraftData C F B)
  (contents : LevelGraftContentSpec data) (marks : ∀ c, B c → Prop) (ret : Option F)
  (assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data marks) ret)
  (escapeRule : LevelFreeEscapeRule cones frees data.assembly ret data.freeEscape)
  (markedValid : ∀ c a, marks c a → T1T2Collapse (data.content c) a)

local notation "roots" => levelGraftCanonicalRootLabels cones data contents marks ret assembly
local notation "freeLabels" => levelGraftCanonicalFreeLabels cones data contents marks ret assembly

noncomputable def levelGraftExtractedAssemblyData :
    LevelAssemblyData (LevelOrbitConeRoot (levelGraftRelation data) none (levelGraftSeeds marks))
      (LevelOrbitFreeLabel (levelGraftRelation data) none (levelGraftSeeds marks)) :=
  let listing := levelGraftVertexListing cones frees fibers
  levelOrbitAssemblyData listing.elements listing.complete
    (level_graft_strong cones frees data (levelGraftAllowedRoots data marks) ret assembly contents escapeRule)
    (level_graft_flat data assembly.1 assembly.2.1 (fun c => (contents c).2.1))
    (level_graft_seed_valid cones frees fibers data contents marks ret assembly escapeRule markedValid)

local notation "extracted" => levelGraftExtractedAssemblyData cones frees fibers data contents marks ret
  assembly escapeRule markedValid

theorem level_graft_extracted_focus (c : C) :
    (extracted).focus ((roots).forward c) = Option.map (roots).forward (data.assembly.focus c) := by
  let listing := levelGraftVertexListing cones frees fibers
  have strong := level_graft_strong cones frees data (levelGraftAllowedRoots data marks)
    ret assembly contents escapeRule
  have flat := level_graft_flat data assembly.1 assembly.2.1 (fun c => (contents c).2.1)
  have valid := level_graft_seed_valid cones frees fibers data contents marks ret assembly escapeRule markedValid
  have actual := level_graft_cone_focus data contents assembly.1 assembly.2.2.2.2 c
  cases target : data.assembly.focus c with
  | none =>
      change levelOrbitSelectedFocus listing.elements listing.complete strong flat valid
        ((roots).forward c) = none
      apply (level_orbit_selected_focus_none_iff listing.elements listing.complete strong flat valid _).mpr
      change ConeFocus (levelGraftRelation data) none (levelGraftConeVertex c (data.root c)) none
      simpa only [levelGraftFocusTarget, target, Option.map_none, levelGraftRepresentative] using actual
  | some d =>
      change levelOrbitSelectedFocus listing.elements listing.complete strong flat valid
        ((roots).forward c) = some ((roots).forward d)
      apply (level_orbit_selected_focus_some_iff listing.elements listing.complete strong flat valid _ _).mpr
      change ConeFocus (levelGraftRelation data) none (levelGraftConeVertex c (data.root c))
        (levelGraftConeVertex d (data.root d))
      simpa only [levelGraftFocusTarget, target, Option.map_some, levelGraftRepresentative] using actual

theorem level_graft_canonical_representative (node : Sum C F) :
    levelOrbitAssemblyRepresentative
      (some (Sum.map (roots).forward (freeLabels).forward node)) =
      levelGraftRepresentative data (some node) := by
  cases node <;> rfl

theorem level_graft_extracted_free_edge (f : F) (node : Sum C F) :
    (extracted).freeEdges ((freeLabels).forward f)
      (Sum.map (roots).forward (freeLabels).forward node) ↔ data.assembly.freeEdges f node := by
  change levelGraftRelation data (levelGraftFreeVertex f)
    (levelOrbitAssemblyRepresentative (some (Sum.map (roots).forward (freeLabels).forward node))) ↔ _
  rw [level_graft_canonical_representative cones data contents marks ret assembly node]
  exact level_graft_free_representative_iff data f node

theorem level_graft_extracted_direct (node : Sum C F) :
    (extracted).direct (Sum.map (roots).forward (freeLabels).forward node) ↔ data.assembly.direct node := by
  change levelGraftRelation data none
    (levelOrbitAssemblyRepresentative (some (Sum.map (roots).forward (freeLabels).forward node))) ↔ _
  rw [level_graft_canonical_representative cones data contents marks ret assembly node]
  exact level_graft_direct_representative_iff data node

noncomputable def levelGraftRecoveredAssemblyData : LevelAssemblyData C F where
  focus := fun c => Option.map (roots).backward ((extracted).focus ((roots).forward c))
  freeEdges := fun f node => (extracted).freeEdges ((freeLabels).forward f)
    (Sum.map (roots).forward (freeLabels).forward node)
  direct := fun node => (extracted).direct (Sum.map (roots).forward (freeLabels).forward node)

theorem level_graft_assembly_data_recovered :
    levelGraftRecoveredAssemblyData cones frees fibers data contents marks ret assembly escapeRule markedValid =
      data.assembly := by
  apply level_assembly_data_ext
  · funext c
    change Option.map (roots).backward ((extracted).focus ((roots).forward c)) = data.assembly.focus c
    rw [level_graft_extracted_focus cones frees fibers data contents marks ret assembly escapeRule markedValid c]
    exact label_iso_option_roundtrip (roots) (data.assembly.focus c)
  · funext f node
    exact propext (level_graft_extracted_free_edge cones frees fibers data contents marks ret assembly
      escapeRule markedValid f node)
  · funext node
    exact propext (level_graft_extracted_direct cones frees fibers data contents marks ret assembly
      escapeRule markedValid node)

end ReducibleFlow.Formal

