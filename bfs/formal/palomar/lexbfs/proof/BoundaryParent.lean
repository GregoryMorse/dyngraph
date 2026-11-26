module
public import BoundaryRows

@[expose] public section

/-! Constant-size parent inspection identifies the outer boundary event.
The lemmas derive the relevant parent fields from the maintained store. -/
namespace DynamicLexBFS.BoundaryParent
open History CertificateHeap CertificateContext
variable {α : Type}

def isBoundary [DecidableEq α] (heap : Heap α) (pivot : α) (time target : Nat) : Bool :=
  match heap target with
  | some ⟨_,_,.branch kind t _ _⟩ => decide (kind = .hit pivot ∧ t = time)
  | _ => false

theorem zero_empty (state : CollapseView.State α) (cells : Nat → List α) (shape : Shape α)
    (hm : CollapseView.Model state cells shape) : state.stores.heap 0 = none := by
  cases he : state.stores.heap 0 with
  | none => rfl
  | some node =>
    have h := CertificateFootprint.stored_parent_before (CollapseView.certificate state) shape
      hm.stored hm.footprint 0 node he
    omega

theorem separated_parent [DecidableEq α] (heap : Heap α) (pivot : α) (time parent born : Nat)
    (ctx : Context α) (shape : Shape α) (hr : Rep heap parent born (plug ctx shape))
    (hp : isBoundary heap pivot time parent = false) (hs : BoundaryContext.Separated pivot time ctx) :
    isBoundary heap pivot time (boundary ctx parent born).1 = false := by
  induction ctx generalizing parent born with
  | hole => exact hp
  | left i k t inner right ih =>
    exact ih i t hr.2.1 (by simp [isBoundary,hr.1,hs.1]) hs.2
  | right i k t left inner ih =>
    exact ih i t hr.2.2 (by simp [isBoundary,hr.1,hs.1]) hs.2

theorem stored_separated_parent [DecidableEq α] (state : CollapseView.State α)
    (cells : Nat → List α) (ctx : Context α) (shape : Shape α) (pivot : α) (time : Nat)
    (hm : CollapseView.Model state cells (plug ctx shape))
    (hs : BoundaryContext.Separated pivot time ctx) :
    isBoundary state.stores.heap pivot time (boundary ctx 0 0).1 = false :=
  separated_parent state.stores.heap pivot time 0 0 ctx shape hm.stored.stored
    (by simp [isBoundary,zero_empty state cells (plug ctx shape) hm]) hs

theorem slot_vertices (cells : Nat → List α) (shape : Shape α) (c : Nat) (y : α)
    (hc : c ∈ slots shape) (hy : y ∈ cells c) : y ∈ vertices (interpret cells shape) := by
  induction shape with
  | cell i d =>
    have he : c = d := List.mem_singleton.mp hc
    simpa only [he,interpret,vertices] using hy
  | done i v t => contradiction
  | branch i k t left right ihl ihr =>
    rcases List.mem_append.mp hc with hl | hr
    · exact List.mem_append_left _ (ihl hl)
    · exact List.mem_append_right _ (ihr hr)

theorem outside_slot_vertices (cells : Nat → List α) (ctx : Context α) (c : Nat) (y : α)
    (hc : c ∈ outsideSlots ctx) (hy : y ∈ cells c) : y ∈ outsideVertices cells ctx := by
  induction ctx with
  | hole => contradiction
  | left i k t inner right ih =>
    rcases List.mem_append.mp hc with hi | hr
    · exact List.mem_append_left _ (ih hi)
    · exact List.mem_append_right _ (slot_vertices cells right c y hr hy)
  | right i k t left inner ih =>
    rcases List.mem_append.mp hc with hl | hi
    · exact List.mem_append_left _ (slot_vertices cells left c y hl hy)
    · exact List.mem_append_right _ (ih hi)

theorem fragment_slot (cells : Nat → List α) (ctx : Context α) (shape : Shape α) (c : Nat) (y : α)
    (hn : (vertices (interpret cells (plug ctx shape))).Nodup)
    (hc : c ∈ slots (plug ctx shape)) (hy : y ∈ cells c)
    (hs : y ∈ vertices (interpret cells shape)) : c ∈ slots shape := by
  rcases (mem_slots_plug ctx shape c).mp hc with ho | hi
  · exact False.elim ((BoundaryContext.outside_absent cells ctx shape y hn hs)
      (outside_slot_vertices cells ctx c y ho hy))
  · exact hi

theorem cell_shape (cells : Nat → List α) (shape : Shape α) (C : List α)
    (he : interpret cells shape = .cell C) :
    ∃ i c, shape = .cell i c ∧ cells c = C := by
  cases shape with
  | cell i c => exact ⟨i,c,rfl,Tree.cell.inj he⟩
  | done i v t => cases he
  | branch i k t left right => cases he

theorem split_shape (cells : Nat → List α) (shape : Shape α) (pivot : α) (time : Nat) (H M : List α)
    (he : interpret cells shape = embed pivot time (.split H M)) :
    ∃ i l lc r rc, shape = .branch i (.hit pivot) time (.cell l lc) (.cell r rc) ∧
      cells lc = H ∧ cells rc = M := by
  cases shape with
  | cell i c => cases he
  | done i v t => cases he
  | branch i kind t left right =>
    have h := Tree.branch.inj he
    obtain ⟨l,lc,hl,hH⟩ := cell_shape cells left H h.2.2.2.1
    obtain ⟨r,rc,hr,hM⟩ := cell_shape cells right M h.2.2.2.2
    exact ⟨i,l,lc,r,rc,by rw [hl,hr,h.1,h.2.1],hH,hM⟩

end DynamicLexBFS.BoundaryParent
