module
public import BoundaryProgram

@[expose] public section

/-! Ordered fringe context witnesses for a local boundary replacement.
They are proof objects and are not computed by the row-splicing program. -/
namespace DynamicLexBFS.BoundaryRowContext
open CertificateHeap CertificateContext
variable {α : Type}

def beforeRows (cells : Nat → List α) : Context α → List (Nat × List α)
  | .hole => []
  | .left _ _ _ inner _ => beforeRows cells inner
  | .right _ _ _ left inner => CutContext.liveCells cells left ++ beforeRows cells inner

def afterRows (cells : Nat → List α) : Context α → List (Nat × List α)
  | .hole => []
  | .left _ _ _ inner right => afterRows cells inner ++ CutContext.liveCells cells right
  | .right _ _ _ _ inner => afterRows cells inner

theorem decompose (cells : Nat → List α) (ctx : Context α) (shape : Shape α) :
    CutContext.liveCells cells (plug ctx shape) =
      beforeRows cells ctx ++ CutContext.liveCells cells shape ++ afterRows cells ctx := by
  induction ctx with
  | hole => simp [plug,beforeRows,afterRows]
  | left i k t inner right ih => simp only [plug,CutContext.liveCells,beforeRows,afterRows,ih,List.append_assoc]
  | right i k t left inner ih => simp only [plug,CutContext.liveCells,beforeRows,afterRows,ih,List.append_assoc]

theorem live_slot (cells : Nat → List α) (shape : Shape α) (row : Nat × List α)
    (hr : row ∈ CutContext.liveCells cells shape) : row.1 ∈ slots shape :=
  (CutContext.live_keys_sublist cells shape).subset (List.mem_map.mpr ⟨row,hr,rfl⟩)

theorem before_slot (cells : Nat → List α) (ctx : Context α) (row : Nat × List α)
    (hr : row ∈ beforeRows cells ctx) : row.1 ∈ outsideSlots ctx := by
  induction ctx with
  | hole => contradiction
  | left i k t inner right ih => exact List.mem_append_left _ (ih hr)
  | right i k t left inner ih =>
    rcases List.mem_append.mp hr with hl | hi
    · exact List.mem_append_left _ (live_slot cells left row hl)
    · exact List.mem_append_right _ (ih hi)

theorem after_slot (cells : Nat → List α) (ctx : Context α) (row : Nat × List α)
    (hr : row ∈ afterRows cells ctx) : row.1 ∈ outsideSlots ctx := by
  induction ctx with
  | hole => contradiction
  | left i k t inner right ih =>
    rcases List.mem_append.mp hr with hi | hr
    · exact List.mem_append_left _ (ih hi)
    · exact List.mem_append_right _ (live_slot cells right row hr)
  | right i k t left inner ih => exact List.mem_append_right _ (ih hr)

theorem before_frame (old new : Nat → List α) (ctx : Context α)
    (he : ∀ c ∈ outsideSlots ctx, new c = old c) : beforeRows new ctx = beforeRows old ctx := by
  induction ctx with
  | hole => rfl
  | left i k t inner right ih => exact ih (fun c hc => he c (List.mem_append_left _ hc))
  | right i k t left inner ih =>
    simp only [beforeRows,CutContext.live_cells_frame old new left
      (fun c hc => he c (List.mem_append_left _ hc)),ih (fun c hc => he c (List.mem_append_right _ hc))]

theorem after_frame (old new : Nat → List α) (ctx : Context α)
    (he : ∀ c ∈ outsideSlots ctx, new c = old c) : afterRows new ctx = afterRows old ctx := by
  induction ctx with
  | hole => rfl
  | left i k t inner right ih =>
    simp only [afterRows,CutContext.live_cells_frame old new right
      (fun c hc => he c (List.mem_append_right _ hc)),ih (fun c hc => he c (List.mem_append_left _ hc))]
  | right i k t left inner ih => exact ih (fun c hc => he c (List.mem_append_right _ hc))

theorem before_member (cells : Nat → List α) (ctx : Context α) (shape : Shape α) (row : Nat × List α)
    (hr : row ∈ beforeRows cells ctx) : row ∈ CutContext.liveCells cells (plug ctx shape) := by
  rw [decompose]
  exact List.mem_append_left _ (List.mem_append_left _ hr)

theorem after_member (cells : Nat → List α) (ctx : Context α) (shape : Shape α) (row : Nat × List α)
    (hr : row ∈ afterRows cells ctx) : row ∈ CutContext.liveCells cells (plug ctx shape) := by
  rw [decompose]
  exact List.mem_append_right _ hr

end DynamicLexBFS.BoundaryRowContext
