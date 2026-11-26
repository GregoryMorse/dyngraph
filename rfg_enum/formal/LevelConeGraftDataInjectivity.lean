module
public import LevelOrbitFixedGraftConstraints
public import LevelConeGraftAssemblyRecovery

@[expose] public section

/-! The independent data are determined by their complete graft graph
when their distinguished content roots agree. No canonical flag is assumed. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

theorem level_graft_data_ext {first second : LevelConeGraftData C F B}
    (assembly : first.assembly = second.assembly) (roots : first.root = second.root)
    (contents : first.content = second.content) (own : first.ownEscape = second.ownEscape)
    (free : first.freeEscape = second.freeEscape) : first = second := by
  cases first
  cases second
  cases assembly
  cases roots
  cases contents
  cases own
  cases free
  rfl

theorem level_graft_content_edge_recovered (data : LevelConeGraftData C F B)
    (contents : LevelGraftContentSpec data) (marks : ∀ c, B c → Prop) (ret : Option F)
    (assembly : LevelAssemblySpec data.assembly (levelGraftAllowedRoots data marks) ret)
    (c : C) (a b : B c) :
    data.content c a b ↔
      (b ≠ data.root c ∧ levelGraftRelation data (levelGraftConeVertex c a) (levelGraftConeVertex c b)) ∨
      (b = data.root c ∧ a ≠ data.root c ∧
        levelGraftRelation data (levelGraftConeVertex c a) (levelGraftFocusTarget data c)) := by
  have checked := (levelGraftNormalizedContentIso data contents marks ret assembly c).edge_iff a b
  change data.content c a b ↔
    (levelGraftConeVertex c b ≠ levelGraftConeVertex c (data.root c) ∧
      levelGraftRelation data (levelGraftConeVertex c a) (levelGraftConeVertex c b)) ∨
    (levelGraftConeVertex c b = levelGraftConeVertex c (data.root c) ∧
      levelGraftConeVertex c a ≠ levelGraftConeVertex c (data.root c) ∧
      levelGraftRelation data (levelGraftConeVertex c a) (levelGraftFocusTarget data c)) at checked
  have equal : ∀ x y : B c,
      (levelGraftConeVertex c x : LevelConeGraftVertex C F B) = levelGraftConeVertex c y ↔ x = y :=
    fun x y => ⟨level_graft_cone_vertex_injective c x y, congrArg (levelGraftConeVertex c)⟩
  simpa only [ne_eq, equal] using checked

theorem level_graft_data_injective (first second : LevelConeGraftData C F B)
    (firstContents : LevelGraftContentSpec first) (secondContents : LevelGraftContentSpec second)
    (marks : ∀ c, B c → Prop) (ret : Option F)
    (firstAssembly : LevelAssemblySpec first.assembly (levelGraftAllowedRoots first marks) ret)
    (secondAssembly : LevelAssemblySpec second.assembly (levelGraftAllowedRoots second marks) ret)
    (roots : first.root = second.root) (graphs : levelGraftRelation first = levelGraftRelation second) : first = second := by
  have rootAt : ∀ c, first.root c = second.root c := fun c => congrFun roots c
  have focuses : ∀ c, levelGraftFocusTarget first c = levelGraftFocusTarget second c := by
    intro c
    have left := level_graft_cone_focus first firstContents firstAssembly.1 firstAssembly.2.2.2.2 c
    rw [graphs, rootAt c] at left
    exact cone_focus_unique left
      (level_graft_cone_focus second secondContents secondAssembly.1 secondAssembly.2.2.2.2 c)
  have focusFields : first.assembly.focus = second.assembly.focus := by
    funext c
    have projected := congrArg levelGraftProjection (focuses c)
    rw [level_graft_projection_focus, level_graft_projection_focus] at projected
    cases left : first.assembly.focus c <;> cases right : second.assembly.focus c
    all_goals simp only [left, right, Option.map_none, Option.map_some, Option.some.injEq,
      Sum.inl.injEq, reduceCtorEq] at projected ⊢
    all_goals exact projected
  have representatives : ∀ node, levelGraftRepresentative first node = levelGraftRepresentative second node := by
    intro node
    cases node with
    | none => rfl
    | some node =>
        cases node with
        | inl c => exact congrArg (levelGraftConeVertex c) (rootAt c)
        | inr f => rfl
  have assemblyFields : first.assembly = second.assembly := by
    apply level_assembly_data_ext focusFields
    · funext f node
      apply propext
      rw [← level_graft_free_representative_iff first f node,
        ← level_graft_free_representative_iff second f node, graphs, representatives]
    · funext node
      apply propext
      rw [← level_graft_direct_representative_iff first node,
        ← level_graft_direct_representative_iff second node, graphs, representatives]
  have contentFields : first.content = second.content := by
    funext c a b
    apply propext
    rw [level_graft_content_edge_recovered first firstContents marks ret firstAssembly c a b,
      level_graft_content_edge_recovered second secondContents marks ret secondAssembly c a b,
      rootAt c, graphs, focuses c]
  have ownFields : first.ownEscape = second.ownEscape := by
    funext c
    have equal : first.ownEscape c = true ↔ second.ownEscape c = true := by
      rw [← level_graft_root_escape_bit_iff first firstAssembly.1 c,
        ← level_graft_root_escape_bit_iff second secondAssembly.1 c, rootAt c, graphs, focuses c]
    cases left : first.ownEscape c <;> cases right : second.ownEscape c <;> simp [left, right] at equal ⊢
  have freeFields : first.freeEscape = second.freeEscape := by
    funext f
    have equal : first.freeEscape f = true ↔ second.freeEscape f = true := by
      rw [← level_graft_free_escape_bit_iff first f, ← level_graft_free_escape_bit_iff second f, graphs]
    cases left : first.freeEscape f <;> cases right : second.freeEscape f <;> simp [left, right] at equal ⊢
  exact level_graft_data_ext assemblyFields roots contentFields ownFields freeFields

theorem level_partial_graft_data_injective {V : Type u} {h : V} (partition : LevelPartialPartition V h)
    (first second : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (firstContents : LevelGraftContentSpec first) (secondContents : LevelGraftContentSpec second)
    (marks : ∀ c, LevelPartialFiber partition c → Prop) (ret : Option (LevelPartialFree partition))
    (firstAssembly : LevelAssemblySpec first.assembly (levelGraftAllowedRoots first marks) ret)
    (secondAssembly : LevelAssemblySpec second.assembly (levelGraftAllowedRoots second marks) ret)
    (firstRoots : ∀ c, first.root c = levelPartialFiberRoot partition c)
    (secondRoots : ∀ c, second.root c = levelPartialFiberRoot partition c)
    (graphs : levelPartialGraftRelation partition first = levelPartialGraftRelation partition second) : first = second := by
  apply level_graft_data_injective first second firstContents secondContents marks ret firstAssembly secondAssembly
  · funext c
    exact (firstRoots c).trans (secondRoots c).symm
  · funext a b
    have checked := congrFun (congrFun graphs (levelPartialGraftDecode partition a)) (levelPartialGraftDecode partition b)
    change levelGraftRelation first (levelPartialGraftEncode partition (levelPartialGraftDecode partition a))
      (levelPartialGraftEncode partition (levelPartialGraftDecode partition b)) =
      levelGraftRelation second (levelPartialGraftEncode partition (levelPartialGraftDecode partition a))
        (levelPartialGraftEncode partition (levelPartialGraftDecode partition b)) at checked
    simpa only [level_partial_graft_encode_decode] using checked

end ReducibleFlow.Formal

