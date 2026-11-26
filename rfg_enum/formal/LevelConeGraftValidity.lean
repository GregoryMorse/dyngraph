module
public import LevelConeContentReverseValidity
public import LevelConeGraftContentIso
public import LevelConeGraftStrongness
public import SigmaCounting
public import SumCounting

@[expose] public section

/-! Independent recursive mark validity implies actual graft validity.
Cone-root validity is derived from the original finite focus DAG. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

noncomputable def levelGraftVertexListing (cones : FiniteListing C) (frees : FiniteListing F)
    (fibers : ∀ c, FiniteListing (B c)) : FiniteListing (LevelConeGraftVertex C F B) :=
  optionVertexListing (sumListing (sigmaListing cones fibers) frees)

theorem level_graft_cone_root_focus_path (cones : FiniteListing C)
    (data : LevelConeGraftData C F B) (contents : LevelGraftContentSpec data)
    (focus : Acyclic (levelFocusRelation data.assembly))
    (coverage : ConeAvoidCoverage (levelFedRelation data.assembly) none LevelConeNode) :
    ∀ c, Reach (ConeFocus (levelGraftRelation data) none)
      (levelGraftConeVertex c (data.root c)) none := by
  let wf := finite_acyclic_wellFounded cones.elements cones.complete (acyclic_reverse focus)
  intro c
  apply wf.induction c
  intro d ih
  have actual := level_graft_cone_focus data contents focus coverage d
  cases target : data.assembly.focus d with
  | none =>
      have last : ConeFocus (levelGraftRelation data) none
          (levelGraftConeVertex d (data.root d)) none := by
        simpa only [levelGraftFocusTarget, target, Option.map_none, levelGraftRepresentative] using actual
      exact reach_edge last
  | some e =>
      have next : ConeFocus (levelGraftRelation data) none
          (levelGraftConeVertex d (data.root d)) (levelGraftConeVertex e (data.root e)) := by
        simpa only [levelGraftFocusTarget, target, Option.map_some, levelGraftRepresentative] using actual
      exact reach_trans (reach_edge next) (ih e target)

theorem level_graft_cone_root_valid (cones : FiniteListing C) (frees : FiniteListing F)
    (fibers : ∀ c, FiniteListing (B c)) (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) (marks : ∀ c, B c → Prop) (ret : Option F)
    (assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data marks) ret)
    (escapeRule : LevelFreeEscapeRule cones frees data.assembly ret data.freeEscape) (c : C) :
    T1T2Collapse (levelGraftRelation data) (levelGraftConeVertex c (data.root c)) := by
  let listing := levelGraftVertexListing cones frees fibers
  have strong := level_graft_strong cones frees data (levelGraftAllowedRoots data marks)
    ret assembly contents escapeRule
  have flat := level_graft_flat data assembly.1 assembly.2.1 (fun c => (contents c).2.1)
  exact (flat_focus_orbit_iff listing.elements listing.complete strong flat).mpr
    (level_graft_cone_root_focus_path cones data contents assembly.1 assembly.2.2.2.2 c)

theorem level_graft_marked_vertex_valid (cones : FiniteListing C) (frees : FiniteListing F)
    (fibers : ∀ c, FiniteListing (B c)) (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) (marks : ∀ c, B c → Prop) (ret : Option F)
    (assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data marks) ret)
    (escapeRule : LevelFreeEscapeRule cones frees data.assembly ret data.freeEscape)
    (markedValid : ∀ c a, marks c a → T1T2Collapse (data.content c) a)
    (c : C) (a : B c) (marked : marks c a) :
    T1T2Collapse (levelGraftRelation data) (levelGraftConeVertex c a) := by
  let listing := levelGraftVertexListing cones frees fibers
  have strong := level_graft_strong cones frees data (levelGraftAllowedRoots data marks)
    ret assembly contents escapeRule
  have flat := level_graft_flat data assembly.1 assembly.2.1 (fun c => (contents c).2.1)
  have focus := level_graft_cone_focus data contents assembly.1 assembly.2.2.2.2 c
  let iso := levelGraftNormalizedContentIso data contents marks ret assembly c
  let target := levelConeContentListing listing (levelGraftRelation data) none
    (levelGraftConeVertex c (data.root c))
  have normalizedStrong := level_cone_content_strong strong flat focus
  have normalizedValid : T1T2Collapse
      (levelConeContentRelation (levelGraftRelation data) none
        (levelGraftConeVertex c (data.root c)) (levelGraftFocusTarget data c)) (iso.forward a) :=
    (finite_collapse_iff_hu target.elements target.complete (normalizedStrong (iso.forward a))).mpr
      (iso_hu iso (collapse_hu (markedValid c a marked)))
  exact level_cone_content_valid_backward listing strong flat focus
    (level_graft_cone_root_valid cones frees fibers data contents marks ret assembly escapeRule c)
    (iso.forward a) normalizedValid

theorem level_graft_seed_valid (cones : FiniteListing C) (frees : FiniteListing F)
    (fibers : ∀ c, FiniteListing (B c)) (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) (marks : ∀ c, B c → Prop) (ret : Option F)
    (assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data marks) ret)
    (escapeRule : LevelFreeEscapeRule cones frees data.assembly ret data.freeEscape)
    (markedValid : ∀ c a, marks c a → T1T2Collapse (data.content c) a) :
    ∀ a, levelGraftSeeds marks a → T1T2Collapse (levelGraftRelation data) a := by
  intro a seed
  cases a with
  | none => exact False.elim seed
  | some a =>
      cases a with
      | inr f => exact False.elim seed
      | inl a =>
          exact level_graft_marked_vertex_valid cones frees fibers data contents marks ret
            assembly escapeRule markedValid a.fst a.snd seed

end ReducibleFlow.Formal

