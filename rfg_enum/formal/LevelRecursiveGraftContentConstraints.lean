module
public import LevelRefinedSourceSignatureFactors

@[expose] public section

/-! Genuine independent recursive input graphs imply the original
content and marked-root clauses. No valid graft certificate is assumed. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V}

def LevelRecursiveGraftContentSpec (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) : Prop :=
  ∀ root, LevelMarkedFlatSpec (data.content root) (data.root root)
    (levelPartialContentSeeds partition data seeds root) (levelPartialContentReturn partition ret root)

theorem level_recursive_graft_contents (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (recursive : LevelRecursiveGraftContentSpec partition data seeds ret)
    (own : ∀ root, ¬ LevelConeNonReturnOut partition data ret root → data.ownEscape root = true) :
    LevelGraftContentSpec data := by
  intro root
  refine ⟨(recursive root).strong, (recursive root).flat, (recursive root).loopless, ?_⟩
  intro absent
  apply own root
  rintro ⟨vertex, _, edge⟩
  exact absent vertex edge

theorem level_recursive_graft_marked (listing : FiniteListing V) (partition : LevelPartialPartition V h)
    (data : LevelConeGraftData (LevelPartialRoot partition) (LevelPartialFree partition) (LevelPartialFiber partition))
    (seeds : V → Prop) (ret : Option V) (recursive : LevelRecursiveGraftContentSpec partition data seeds ret) :
    ∀ root vertex, seeds vertex.val → T1T2Collapse (data.content root) vertex := by
  intro root vertex seed
  by_cases canonical : vertex = data.root root
  · rw [canonical]
    exact flat_root_reducible (levelPartialFiberListing listing partition root).elements
      (levelPartialFiberListing listing partition root).complete ((recursive root).strong (data.root root))
      (recursive root).flat
  · exact (recursive root).marked vertex ⟨seed, canonical⟩

end ReducibleFlow.Formal

