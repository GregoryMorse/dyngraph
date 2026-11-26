module
public import CollapseView

@[expose] public section

/-! Ghost context composition and cell-list views support a proof by tree
structure while the executable boundary procedure visits only its supplied
cut groups. No context or recursive view is constructed by that procedure. -/
namespace DynamicLexBFS.CutContext
open History CertificateHeap CertificateContext
variable {α : Type}

def compose : Context α → Context α → Context α
  | .hole, inner => inner
  | .left i k t outer right, inner => .left i k t (compose outer inner) right
  | .right i k t left outer, inner => .right i k t left (compose outer inner)

theorem plug_compose (outer inner : Context α) (shape : Shape α) :
    plug (compose outer inner) shape = plug outer (plug inner shape) := by
  induction outer with
  | hole => rfl
  | left _ _ _ _ _ ih => simp only [compose,plug,ih]
  | right _ _ _ _ _ ih => simp only [compose,plug,ih]

theorem outside_outer (outer inner : Context α) (c : Nat) (hc : c ∈ outsideSlots outer) :
    c ∈ outsideSlots (compose outer inner) := by
  induction outer with
  | hole => contradiction
  | left _ _ _ _ _ ih =>
    rcases List.mem_append.mp hc with ho | hr
    · exact List.mem_append.mpr (Or.inl (ih ho))
    · exact List.mem_append.mpr (Or.inr hr)
  | right _ _ _ _ _ ih =>
    rcases List.mem_append.mp hc with hl | ho
    · exact List.mem_append.mpr (Or.inl hl)
    · exact List.mem_append.mpr (Or.inr (ih ho))

theorem outside_inner (outer inner : Context α) (c : Nat) (hc : c ∈ outsideSlots inner) :
    c ∈ outsideSlots (compose outer inner) := by
  induction outer with
  | hole => exact hc
  | left _ _ _ _ _ ih => exact List.mem_append.mpr (Or.inl ih)
  | right _ _ _ _ _ ih => exact List.mem_append.mpr (Or.inr ih)

theorem cut_cells_frame (old new : Nat → List α) (T : Nat) (shape : Shape α)
    (he : ∀ c ∈ slots shape, new c = old c) : StoredCut.cutCells new T shape = StoredCut.cutCells old T shape := by
  induction shape with
  | cell _ c => simp only [StoredCut.cutCells,he c (by simp [slots])]
  | done _ _ _ => rfl
  | branch _ _ _ left right ihl ihr =>
    have hl : ∀ c ∈ slots left, new c = old c := fun c hc => he c (by simp [slots,hc])
    have hr : ∀ c ∈ slots right, new c = old c := fun c hc => he c (by simp [slots,hc])
    simp only [StoredCut.cutCells,interpret_frame old new left hl,interpret_frame old new right hr,ihl hl,ihr hr]

def liveCells (cells : Nat → List α) : Shape α → List (Nat × List α)
  | .cell _ c => if cells c = [] then [] else [(c,cells c)]
  | .done _ _ _ => []
  | .branch _ _ _ left right => liveCells cells left ++ liveCells cells right

theorem live_cells_frame (old new : Nat → List α) (shape : Shape α)
    (he : ∀ c ∈ slots shape, new c = old c) : liveCells new shape = liveCells old shape := by
  induction shape with
  | cell _ c => simp only [liveCells,he c (by simp [slots])]
  | done _ _ _ => rfl
  | branch _ _ _ left right ihl ihr =>
    simp only [liveCells,ihl (fun c hc => he c (by simp [slots,hc])),
      ihr (fun c hc => he c (by simp [slots,hc]))]

theorem live_cells_fringe (cells : Nat → List α) (shape : Shape α) :
    (liveCells cells shape).map Prod.snd = fringe (interpret cells shape) := by
  induction shape with
  | cell _ _ => simp only [liveCells,interpret,fringe]; split <;> rfl
  | done _ _ _ => rfl
  | branch _ _ _ _ _ ihl ihr => simp only [liveCells,List.map_append,interpret,fringe,ihl,ihr]

theorem live_keys_sublist (cells : Nat → List α) (shape : Shape α) :
    ((liveCells cells shape).map Prod.fst).Sublist (slots shape) := by
  induction shape with
  | cell _ _ => simp only [liveCells]; split <;> simp [slots]
  | done _ _ _ => exact .refl _
  | branch _ _ _ _ _ ihl ihr => simpa only [liveCells,List.map_append,slots] using ihl.append ihr

theorem live_cell_member (cells : Nat → List α) (shape : Shape α) (c : Nat)
    (hc : c ∈ slots shape) (hne : cells c ≠ []) : (c,cells c) ∈ liveCells cells shape := by
  induction shape with
  | cell i d =>
    have he : c = d := List.mem_singleton.mp hc
    simp [liveCells,← he,hne]
  | done _ _ _ => contradiction
  | branch _ _ _ _ _ ihl ihr =>
    rcases List.mem_append.mp hc with hl | hr
    · exact List.mem_append.mpr (Or.inl (ihl hl))
    · exact List.mem_append.mpr (Or.inr (ihr hr))

theorem live_cell_contents (cells : Nat → List α) (shape : Shape α) (entry : Nat × List α)
    (he : entry ∈ liveCells cells shape) : entry.2 = cells entry.1 ∧ entry.2 ≠ [] := by
  induction shape with
  | cell _ c =>
    simp only [liveCells] at he
    split at he
    · contradiction
    · have heq := List.mem_singleton.mp he
      subst entry
      exact ⟨rfl,by assumption⟩
  | done _ _ _ => contradiction
  | branch _ _ _ _ _ ihl ihr =>
    rcases List.mem_append.mp he with hl | hr
    · exact ihl hl
    · exact ihr hr

def assign : List (List α) → Nat → List (Nat × List α)
  | [], _ => []
  | C :: Q, next => (next,C) :: assign Q (next+1)

theorem assign_append (Q R : List (List α)) (next : Nat) :
    assign (Q ++ R) next = assign Q next ++ assign R (next+Q.length) := by
  induction Q generalizing next with
  | nil => simp [assign]
  | cons C Q ih =>
    simp only [List.cons_append,assign,ih,List.length_cons]
    rw [show next+1+Q.length = next+(Q.length+1) by omega]

theorem assign_values (Q : List (List α)) (next : Nat) : (assign Q next).map Prod.snd = Q := by
  induction Q generalizing next with
  | nil => rfl
  | cons _ _ ih => simp only [assign,List.map_cons,ih]

end DynamicLexBFS.CutContext
