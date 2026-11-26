module
public import BoundaryLocal

@[expose] public section

/-! Lift the computed local boundary edit to the whole stored history.
The surrounding context is a proof object; the program does not traverse it.
Identification of the boundary fragment is a separate obligation. -/
namespace DynamicLexBFS.BoundaryContext
open History CertificateHeap CertificateContext
variable {α : Type} [DecidableEq α]

def Separated (pivot : α) (time : Nat) : Context α → Prop
  | .hole => True
  | .left _ k t inner _ | .right _ k t _ inner =>
      ¬ (k = .hit pivot ∧ t = time) ∧ Separated pivot time inner

theorem amend_absent (ins : Bool) (pivot y : α) (time : Nat) (tree : Tree α)
    (hy : y ∉ vertices tree) : Dynamic.amend ins pivot y time tree = tree := by
  induction tree with
  | cell C =>
    change y ∉ C at hy
    simp only [Dynamic.amend,ite_eq_right hy]
  | done v t => rfl
  | branch k t cache left right ihl ihr =>
    have hl : y ∉ vertices left := fun h => hy (List.mem_append_left _ h)
    have hr : y ∉ vertices right := fun h => hy (List.mem_append_right _ h)
    by_cases he : k = .hit pivot ∧ t = time
    · simp only [Dynamic.amend,ite_eq_left he]
      cases left <;> cases right <;> try rfl
      simp only [vertices] at hy
      exact ite_eq_right hy
    · simp only [Dynamic.amend,ite_eq_right he,ihl hl,ihr hr]

theorem amend_fill (ins : Bool) (pivot y : α) (time : Nat)
    (cells : Nat → List α) (ctx : Context α) (tree : Tree α)
    (hs : Separated pivot time ctx) (hy : y ∉ outsideVertices cells ctx) :
    Dynamic.amend ins pivot y time (fill cells ctx tree) =
      fill cells ctx (Dynamic.amend ins pivot y time tree) := by
  induction ctx with
  | hole => rfl
  | left i k t inner right ih =>
    have hi : y ∉ outsideVertices cells inner := fun h => hy (List.mem_append_left _ h)
    have hr : y ∉ vertices (interpret cells right) := fun h => hy (List.mem_append_right _ h)
    simp only [fill,Dynamic.amend,ite_eq_right hs.1,ih hs.2 hi,
      amend_absent ins pivot y time (interpret cells right) hr]
  | right i k t left inner ih =>
    have hl : y ∉ vertices (interpret cells left) := fun h => hy (List.mem_append_left _ h)
    have hi : y ∉ outsideVertices cells inner := fun h => hy (List.mem_append_right _ h)
    simp only [fill,Dynamic.amend,ite_eq_right hs.1,ih hs.2 hi,
      amend_absent ins pivot y time (interpret cells left) hl]

omit [DecidableEq α] in
theorem outside_absent (cells : Nat → List α) (ctx : Context α) (shape : Shape α) (y : α)
    (hn : (vertices (interpret cells (plug ctx shape))).Nodup)
    (hy : y ∈ vertices (interpret cells shape)) : y ∉ outsideVertices cells ctx := by
  rw [interpret_plug] at hn
  have hd := (List.nodup_append.mp ((vertices_fill cells ctx (interpret cells shape)).nodup hn)).2.2
  intro ho
  exact hd y ho y hy rfl

theorem surgery_history (state : CollapseView.State α) (cells : Nat → List α)
    (ctx : Context α) (shape : Shape α) (ins : Bool) (pivot y : α) (time : Nat)
    (event : MemberLists.CellEvent α) (hm : CollapseView.Model state cells (plug ctx shape))
    (he : interpret cells shape = embed pivot time event)
    (hs : BoundaryLocal.Side ins y event) (hy : y ∈ MemberLists.contents event)
    (ha : Separated pivot time ctx) :
    ∃ newCells newShape,
      BoundaryLocal.Result state cells ctx shape ins pivot y time event
        (BoundaryLocal.surgery state (root shape) ins pivot y time event) newCells newShape ∧
      interpret newCells (plug ctx newShape) =
        Dynamic.amend ins pivot y time (interpret cells (plug ctx shape)) := by
  obtain ⟨newCells,newShape,hout⟩ :=
    BoundaryLocal.surgery_correct_cost state cells ctx shape ins pivot y time event hm he hs
  refine ⟨newCells,newShape,hout,?_⟩
  have hlocal : y ∈ vertices (interpret cells shape) := by
    simpa only [he,embed_vertices] using hy
  have houtside := outside_absent cells ctx shape y hm.verticesUnique hlocal
  rw [interpret_plug,interpret_plug,amend_fill ins pivot y time cells ctx _ ha houtside,
    he,Dynamic.amend_embed,ite_eq_left hy,hout.history]
  exact fill_frame cells newCells ctx _ hout.frame

end DynamicLexBFS.BoundaryContext
