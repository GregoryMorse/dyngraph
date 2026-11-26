module
public import FocusStructure

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

/-- The loopless undirected support of a directed relation. -/
def UndirectedSupport (E : V → V → Prop) (a b : V) : Prop :=
  a ≠ b ∧ (E a b ∨ E b a)

theorem support_symmetric {E : V → V → Prop} {a b : V}
    (edge : UndirectedSupport E a b) : UndirectedSupport E b a :=
  ⟨Ne.symm edge.1, edge.2.symm⟩

theorem support_reach_symmetric {E : V → V → Prop} {a b : V}
    (path : Reach (UndirectedSupport E) a b) : Reach (UndirectedSupport E) b a :=
  reach_mono (fun _ _ edge => support_symmetric edge) (reach_reverse path)

theorem deleted_support_reach_symmetric {E : V → V → Prop} {x a b : V}
    (path : Reach (deleteVertex (UndirectedSupport E) x) a b) :
    Reach (deleteVertex (UndirectedSupport E) x) b a :=
  reach_mono (fun _ _ edge => ⟨edge.2.1, edge.1, support_symmetric edge.2.2⟩)
    (reach_reverse path)

theorem directed_path_support {E : V → V → Prop} {a b : V} {xs : List V}
    (path : Path E a xs b) : Path (UndirectedSupport E) a xs b := by
  induction path with
  | nil => exact .nil
  | @cons a d b xs edge tail fresh ih =>
      have different : a ≠ d := fun same => fresh (same.symm ▸ path_start_mem tail)
      exact .cons ⟨different, Or.inl edge⟩ ih fresh

/-- Two vertices are inseparable if no third vertex disconnects them
in the undirected support. Adjacent pairs include bridge blocks. -/
def SupportInseparable (E : V → V → Prop) (a b : V) : Prop :=
  ∀ x, x ≠ a → x ≠ b → Reach (deleteVertex (UndirectedSupport E) x) a b

theorem support_inseparable_refl (E : V → V → Prop) (a : V) :
    SupportInseparable E a a := fun _ _ _ => .refl

theorem support_inseparable_symm {E : V → V → Prop} {a b : V}
    (pair : SupportInseparable E a b) : SupportInseparable E b a :=
  fun x xa xb => deleted_support_reach_symmetric (pair x xb xa)

def SupportClique (E : V → V → Prop) (S : V → Prop) : Prop :=
  ∀ a b, S a → S b → SupportInseparable E a b

/-- A support block is a maximal nonempty pairwise-inseparable vertex
set. The definition includes two-vertex bridges and isolated singletons. -/
def SupportBlock (E : V → V → Prop) (B : V → Prop) : Prop :=
  (∃ a, B a) ∧ SupportClique E B ∧
    ∀ w, (∀ b, B b → SupportInseparable E w b) → B w

theorem support_path_vertex_compatible {E : V → V → Prop} {S : V → Prop}
    {a b w : V} {xs : List V} (clique : SupportClique E S)
    (left : S a) (right : S b) (path : Path (UndirectedSupport E) a xs b)
    (visited : w ∈ xs ++ [b]) : ∀ t, S t → SupportInseparable E w t := by
  intro t member x notW notT
  obtain ⟨ps, qs, prePath, postPath, split, _⟩ := path_split path visited
  by_cases hit : x ∈ ps ++ [w]
  · have absent := path_split_disjoint path split notW hit
    have xb : x ≠ b := fun same => absent (by simp [same])
    have branch := walk_to_reach (walk_avoiding_vertex (path_to_walk postPath) absent)
    exact reach_trans branch (clique b t right member x xb notT)
  · have xa : x ≠ a := fun same => hit (same ▸ path_start_mem prePath)
    have branch := deleted_support_reach_symmetric
      (walk_to_reach (walk_avoiding_vertex (path_to_walk prePath) hit))
    exact reach_trans branch (clique a t left member x xa notT)

/-- This derives excursion erasure from maximal inseparability rather
than postulating a block-cut tree or a path-confinement certificate. -/
theorem support_block_path_confined {E : V → V → Prop} {B : V → Prop}
    {a b : V} {xs : List V} (block : SupportBlock E B)
    (left : B a) (right : B b) (path : Path (UndirectedSupport E) a xs b) :
    ∀ w, w ∈ xs ++ [b] → B w := by
  intro w visited
  exact block.2.2 w (support_path_vertex_compatible block.2.1 left right path visited)

theorem directed_block_path_confined {E : V → V → Prop} {B : V → Prop}
    {a b : V} {xs : List V} (block : SupportBlock E B)
    (left : B a) (right : B b) (path : Path E a xs b) :
    ∀ w, w ∈ xs ++ [b] → B w :=
  support_block_path_confined block left right (directed_path_support path)

theorem support_block_directed_strong {E : V → V → Prop} {B : V → Prop}
    (strong : Strong E) (block : SupportBlock E B) : Strong (inducedRelation E B) := by
  intro a b
  obtain ⟨xs, path⟩ := reach_has_path (strong a.val b.val)
  have confined := walk_inside_of_vertices (path_to_walk path)
    (directed_block_path_confined block a.property b.property path)
  exact (reach_induced_iff a b).mpr (walk_to_reach confined)

noncomputable def growSupportClique (E : V → V → Prop) (S : V → Prop)
    (vertices : List V) : V → Prop := by
  classical
  exact match vertices with
  | [] => S
  | a :: tail => growSupportClique E
      (if ∀ b, S b → SupportInseparable E a b then (fun v => v = a ∨ S v) else S) tail

theorem grow_support_clique_spec (E : V → V → Prop) (vertices : List V)
    (S : V → Prop) (clique : SupportClique E S) :
    SupportClique E (growSupportClique E S vertices) ∧
      (∀ v, S v → growSupportClique E S vertices v) ∧
      ∀ v, v ∈ vertices →
        (∀ b, growSupportClique E S vertices b → SupportInseparable E v b) →
        growSupportClique E S vertices v := by
  classical
  induction vertices generalizing S with
  | nil =>
      refine ⟨clique, fun _ member => member, ?_⟩
      intro _ absent
      simp at absent
  | cons a tail ih =>
      by_cases compatible : ∀ b, S b → SupportInseparable E a b
      · have augmented : SupportClique E (fun v => v = a ∨ S v) := by
          intro x y hx hy
          rcases hx with same | hx <;> rcases hy with sameY | hy
          · subst x; subst y; exact support_inseparable_refl E a
          · subst x; exact compatible y hy
          · subst y; exact support_inseparable_symm (compatible x hx)
          · exact clique x y hx hy
        have result := ih (fun v => v = a ∨ S v) augmented
        simp only [growSupportClique, if_pos compatible]
        refine ⟨result.1, fun v member => result.2.1 v (Or.inr member), ?_⟩
        intro v inList allPairs
        rcases List.mem_cons.mp inList with same | inTail
        · exact result.2.1 v (Or.inl same)
        · exact result.2.2 v inTail allPairs
      · have result := ih S clique
        simp only [growSupportClique, if_neg compatible]
        refine ⟨result.1, result.2.1, ?_⟩
        intro v inList allPairs
        rcases List.mem_cons.mp inList with same | inTail
        · subst v
          exact False.elim (compatible (fun b member => allPairs b (result.2.1 b member)))
        · exact result.2.2 v inTail allPairs

theorem support_block_containing_clique {E : V → V → Prop} {S : V → Prop}
    (vertices : List V) (complete : ∀ v, v ∈ vertices)
    (nonempty : ∃ v, S v) (clique : SupportClique E S) :
    ∃ B, SupportBlock E B ∧ ∀ v, S v → B v := by
  have result := grow_support_clique_spec E vertices S clique
  obtain ⟨a, member⟩ := nonempty
  exact ⟨growSupportClique E S vertices,
    ⟨⟨a, result.2.1 a member⟩, result.1, fun v allPairs => result.2.2 v (complete v) allPairs⟩,
    result.2.1⟩

end ReducibleFlow.Formal

