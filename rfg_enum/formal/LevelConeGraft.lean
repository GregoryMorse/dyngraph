module
public import LevelConeContentRecovery
public import LevelAssemblyDegreeKeys

@[expose] public section

/-! Independent data for the converse marked-level graft. Cone labels
are a disjoint sigma of arbitrary recursive content carriers. -/
namespace ReducibleFlow.Formal

universe u v w
variable {C : Type u} {F : Type w} {B : C → Type v}

abbrev LevelConeGraftVertex (C : Type u) (F : Type w) (B : C → Type v) :=
  Option (Sum (Sigma B) F)

structure LevelConeGraftData (C : Type u) (F : Type w) (B : C → Type v) where
  assembly : LevelAssemblyData C F
  root : ∀ c, B c
  content : ∀ c, B c → B c → Prop
  ownEscape : C → Bool
  freeEscape : F → Bool

def levelGraftConeVertex (c : C) (a : B c) : LevelConeGraftVertex C F B := some (.inl ⟨c, a⟩)

def levelGraftFreeVertex (f : F) : LevelConeGraftVertex C F B := some (.inr f)

def levelGraftProjection : LevelConeGraftVertex C F B → Option (Sum C F)
  | none => none
  | some (.inl a) => some (.inl a.fst)
  | some (.inr f) => some (.inr f)

def levelGraftRepresentative (data : LevelConeGraftData C F B) :
    Option (Sum C F) → LevelConeGraftVertex C F B
  | none => none
  | some (.inl c) => levelGraftConeVertex c (data.root c)
  | some (.inr f) => levelGraftFreeVertex f

def levelGraftFocusTarget (data : LevelConeGraftData C F B) (c : C) : LevelConeGraftVertex C F B :=
  levelGraftRepresentative data ((data.assembly.focus c).map Sum.inl)

def LevelGraftEscapeSource (data : LevelConeGraftData C F B) (c : C) (a : B c) : Prop :=
  (a = data.root c ∧ data.ownEscape c = true) ∨
    (a ≠ data.root c ∧ data.content c a (data.root c))

def LevelGraftFiber (c : C) (a : LevelConeGraftVertex C F B) : Prop :=
  levelGraftProjection a = some (.inl c)

def levelGraftRelation (data : LevelConeGraftData C F B) :
    LevelConeGraftVertex C F B → LevelConeGraftVertex C F B → Prop
  | none, b => ∃ node, data.assembly.direct node ∧ b = levelGraftRepresentative data (some node)
  | some (.inl a), b =>
      (∃ target : B a.fst, target ≠ data.root a.fst ∧ data.content a.fst a.snd target ∧
        b = levelGraftConeVertex a.fst target) ∨
      (LevelGraftEscapeSource data a.fst a.snd ∧ b = levelGraftFocusTarget data a.fst)
  | some (.inr f), b =>
      (∃ node, data.assembly.freeEdges f node ∧ b = levelGraftRepresentative data (some node)) ∨
      (data.freeEscape f = true ∧ b = none)

/-- The recursive content hypotheses and the necessary own-escape rule.
These concern the independent input graphs; no graft property is assumed. -/
def LevelGraftContentSpec (data : LevelConeGraftData C F B) : Prop :=
  ∀ c, Strong (data.content c) ∧
    Acyclic (deleteVertex (data.content c) (data.root c)) ∧
    (∀ a, ¬ data.content c a a) ∧
    ((∀ b, ¬ data.content c (data.root c) b) → data.ownEscape c = true)

theorem level_graft_cone_vertex_injective (c : C) (a b : B c)
    (same : (levelGraftConeVertex c a : LevelConeGraftVertex C F B) = levelGraftConeVertex c b) :
    a = b := by
  change (some (Sum.inl (Sigma.mk c a)) : LevelConeGraftVertex C F B) =
    some (Sum.inl (Sigma.mk c b)) at same
  have pair := Sum.inl.inj (Option.some.inj same)
  exact eq_of_heq (Sigma.mk.inj pair).2

theorem level_graft_projection_representative (data : LevelConeGraftData C F B)
    (node : Option (Sum C F)) : levelGraftProjection (levelGraftRepresentative data node) = node := by
  cases node with
  | none => rfl
  | some node => cases node <;> rfl

theorem level_graft_projection_focus (data : LevelConeGraftData C F B) (c : C) :
    levelGraftProjection (levelGraftFocusTarget data c) = (data.assembly.focus c).map Sum.inl :=
  level_graft_projection_representative data _

end ReducibleFlow.Formal

