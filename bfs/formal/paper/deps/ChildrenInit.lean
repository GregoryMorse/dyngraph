module
public import ChildrenRun

@[expose] public section

/-! Explicitly initialize the registered parent-list sentinels before
attaching children. The default self-links cover unused addresses. -/
namespace DynamicLexBFS.ChildrenInit
open ChildrenLists
variable {α : Type} [DecidableEq α]

theorem initialize_model (heap : Store α) (parents : α → Option α) (p : α)
    (hm : Model heap parents []) :
    Model (IndexedLinks.run (IndexedLinks.initList (sentinel p)) heap).2.1 parents [] := by
  refine ⟨by simp,?_⟩
  intro q
  by_cases hq : q = p
  · subst q
    simpa only [cells,List.filter_nil,List.map_nil] using (IndexedLinks.initialize_correct_cost heap (sentinel p)).1
  · have hrep : IndexedLinks.Rep heap (sentinel q) [] := by simpa [cells] using hm.2 q
    have hi := IndexedLinks.initialize_frame heap (sentinel p) (sentinel q) [] hrep
      (by simp [sentinel,Ne.symm hq])
    simpa only [cells,List.filter_nil,List.map_nil] using hi

def seed : Store α → List α → Store α × Nat
  | heap, [] => (heap,0)
  | heap, p :: ps =>
    let first := IndexedLinks.run (IndexedLinks.initList (sentinel p)) heap
    let rest := seed first.2.1 ps
    (rest.1,first.2.2+rest.2+1)

theorem seed_correct_cost (heap : Store α) (parents : α → Option α) (V : List α)
    (hm : Model heap parents []) :
    Model (seed heap V).1 parents [] ∧ (seed heap V).2 = 3*V.length := by
  induction V generalizing heap with
  | nil => exact ⟨hm,rfl⟩
  | cons p ps ih =>
    have hi := IndexedLinks.initialize_correct_cost heap (sentinel p)
    have ht := ih _ (initialize_model heap parents p hm)
    refine ⟨ht.1,?_⟩
    simp only [seed,hi.2,ht.2,List.length_cons]
    omega

def create (V : List α) : Store α × Nat :=
  let built := seed empty V
  (built.1,built.2+2)

theorem create_correct_cost (parents : α → Option α) (V : List α) :
    Model (create V).1 parents [] ∧ (create V).2 = 3*V.length+2 := by
  have hs := seed_correct_cost empty parents V (empty_model parents)
  exact ⟨hs.1,by simp only [create,hs.2]⟩

end DynamicLexBFS.ChildrenInit
