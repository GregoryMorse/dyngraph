module
public import CliqueSum

@[expose] public section

namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {Q : Type v}

/-- A minor model in a connected-fiber quotient lifts to the full preimages
of its branch sets. This is genuine minor lifting, not graph reducibility. -/
noncomputable def K4MinorModel.liftQuotient {H : V → V → Prop} (f : V → Q)
    (onto : ∀ q, ∃ x, f x = q) (fibers : StrongFibers H f)
    (model : K4MinorModel (quotientRelation H f)) : K4MinorModel H where
  branch := fun i x => model.branch i (f x)
  nonempty := by
    intro i
    obtain ⟨q, member⟩ := model.nonempty i
    obtain ⟨x, same⟩ := onto q
    exact ⟨x, same ▸ member⟩
  connected := fun i a b first second =>
    quotient_reach_lift_inside fibers first (model.connected i (f a) (f b) first second)
  disjoint := fun i j different x first second => model.disjoint i j different (f x) first second
  adjacent := by
    intro i j different
    obtain ⟨a, b, first, second, _, x, y, fx, fy, edge⟩ := model.adjacent i j different
    exact ⟨x, y, fx ▸ first, fy ▸ second, edge⟩

theorem no_k4_minor_quotient {H : V → V → Prop} (f : V → Q)
    (onto : ∀ q, ∃ x, f x = q) (fibers : StrongFibers H f)
    (free : NoK4Minor H) : NoK4Minor (quotientRelation H f) :=
  fun ⟨model⟩ => free ⟨model.liftQuotient f onto fibers⟩

/-- A model on a subgraph embedded injectively in another graph remains
a model after taking the images of all four connected branch sets. -/
def K4MinorModel.mapEmbedding {H : V → V → Prop} {F : Q → Q → Prop}
    (model : K4MinorModel H) (f : V → Q)
    (injective : ∀ a b, f a = f b → a = b)
    (edges : ∀ a b, H a b → F (f a) (f b)) : K4MinorModel F where
  branch := fun i q => ∃ x, model.branch i x ∧ f x = q
  nonempty := by
    intro i
    obtain ⟨x, member⟩ := model.nonempty i
    exact ⟨f x, x, member, rfl⟩
  connected := by
    intro i a b ⟨x, first, fx⟩ ⟨y, second, fy⟩
    rw [← fx, ← fy]
    exact reach_map f (fun p q edge =>
      ⟨⟨p, edge.1, rfl⟩, ⟨q, edge.2.1, rfl⟩, edges p q edge.2.2⟩)
      (model.connected i x y first second)
  disjoint := by
    intro i j different q ⟨x, first, fx⟩ ⟨y, second, fy⟩
    have same := injective x y (fx.trans fy.symm)
    exact model.disjoint i j different x first (same.symm ▸ second)
  adjacent := by
    intro i j different
    obtain ⟨x, y, first, second, edge⟩ := model.adjacent i j different
    exact ⟨f x, f y, ⟨x, first, rfl⟩, ⟨y, second, rfl⟩, edges x y edge⟩

theorem no_k4_minor_embedding {H : V → V → Prop} {F : Q → Q → Prop}
    (f : V → Q) (injective : ∀ a b, f a = f b → a = b)
    (edges : ∀ a b, H a b → F (f a) (f b)) (free : NoK4Minor F) : NoK4Minor H :=
  fun ⟨model⟩ => free ⟨model.mapEmbedding f injective edges⟩

end ReducibleFlow.Formal

