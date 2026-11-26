module
public import CertificateHeap

@[expose] public section


/-! Ghost tree contexts lift edits at an existing leaf handle to the whole
stored certificate. Local programs do not search or evaluate these contexts.
Frame hypotheses mention old untouched addresses, not desired new outputs. -/
namespace DynamicLexBFS.CertificateContext
open History CertificateHeap
variable {α : Type}

inductive Context (α : Type) where
  | hole
  | left (id : Nat) (kind : Kind α) (time : Nat) (inner : Context α) (right : Shape α)
  | right (id : Nat) (kind : Kind α) (time : Nat) (left : Shape α) (inner : Context α)

def plug : Context α → Shape α → Shape α
  | .hole, shape => shape
  | .left i k t inner right, shape => .branch i k t (plug inner shape) right
  | .right i k t left inner, shape => .branch i k t left (plug inner shape)

def outside : Context α → List Nat
  | .hole => []
  | .left i _ _ inner right => i :: (outside inner ++ handles right)
  | .right i _ _ left inner => i :: (handles left ++ outside inner)

def outsideSlots : Context α → List Nat
  | .hole => []
  | .left _ _ _ inner right => outsideSlots inner ++ slots right
  | .right _ _ _ left inner => slots left ++ outsideSlots inner

def boundary : Context α → Nat → Nat → Nat × Nat
  | .hole, parent, born => (parent,born)
  | .left i _ t inner _, _, _ | .right i _ t _ inner, _, _ => boundary inner i t

def fill (cells : Nat → List α) : Context α → Tree α → Tree α
  | .hole, tree => tree
  | .left _ k t inner right, tree => .branch k t [] (fill cells inner tree) (interpret cells right)
  | .right _ k t left inner, tree => .branch k t [] (interpret cells left) (fill cells inner tree)

def outsideVertices (cells : Nat → List α) : Context α → List α
  | .hole => []
  | .left _ _ _ inner right => outsideVertices cells inner ++ vertices (interpret cells right)
  | .right _ _ _ left inner => vertices (interpret cells left) ++ outsideVertices cells inner

theorem interpret_plug (cells : Nat → List α) (ctx : Context α) (shape : Shape α) :
    interpret cells (plug ctx shape) = fill cells ctx (interpret cells shape) := by
  induction ctx with
  | hole => rfl
  | left _ _ _ _ _ ih => simp only [interpret,plug,fill,ih]
  | right _ _ _ _ _ ih => simp only [interpret,plug,fill,ih]

theorem fill_equiv (cells : Nat → List α) (ctx : Context α) (old new : Tree α)
    (he : Equiv new old) : Equiv (fill cells ctx new) (fill cells ctx old) := by
  induction ctx with
  | hole => exact he
  | left _ _ _ _ _ ih => exact .branch ih (Equiv.refl _)
  | right _ _ _ _ _ ih => exact .branch (Equiv.refl _) ih

theorem fill_frame (old new : Nat → List α) (ctx : Context α) (tree : Tree α)
    (he : ∀ c ∈ outsideSlots ctx, new c = old c) : fill new ctx tree = fill old ctx tree := by
  induction ctx with
  | hole => rfl
  | left _ _ _ _ right ih =>
    simp only [fill,ih (fun c hc => he c (by simp [outsideSlots,hc])),
      interpret_frame old new right (fun c hc => he c (by simp [outsideSlots,hc]))]
  | right _ _ _ left _ ih =>
    simp only [fill,ih (fun c hc => he c (by simp [outsideSlots,hc])),
      interpret_frame old new left (fun c hc => he c (by simp [outsideSlots,hc]))]

theorem vertices_fill (cells : Nat → List α) (ctx : Context α) (tree : Tree α) :
    (vertices (fill cells ctx tree)).Perm (outsideVertices cells ctx ++ vertices tree) := by
  induction ctx with
  | hole => simp [fill,outsideVertices]
  | left _ _ _ inner right ih =>
    have first := ih.append_right (vertices (interpret cells right))
    have second := (List.Perm.refl (outsideVertices cells inner)).append
      (List.perm_append_comm : (vertices tree ++ vertices (interpret cells right)).Perm
        (vertices (interpret cells right) ++ vertices tree))
    have hs : ((outsideVertices cells inner ++ vertices tree) ++ vertices (interpret cells right)).Perm
        ((outsideVertices cells inner ++ vertices (interpret cells right)) ++ vertices tree) := by
      simpa only [List.append_assoc] using second
    exact first.trans hs
  | right _ _ _ left _ ih =>
    simpa only [fill,vertices,outsideVertices,List.append_assoc] using
      ih.append_left (vertices (interpret cells left))

theorem slots_plug (ctx : Context α) (shape : Shape α) :
    (slots (plug ctx shape)).Perm (outsideSlots ctx ++ slots shape) := by
  induction ctx with
  | hole => simp [plug,outsideSlots]
  | left _ _ _ inner right ih =>
    have first := ih.append_right (slots right)
    have second := (List.Perm.refl (outsideSlots inner)).append
      (List.perm_append_comm : (slots shape ++ slots right).Perm (slots right ++ slots shape))
    have hs : ((outsideSlots inner ++ slots shape) ++ slots right).Perm
        ((outsideSlots inner ++ slots right) ++ slots shape) := by
      simpa only [List.append_assoc] using second
    exact first.trans hs
  | right _ _ _ left _ ih =>
    simpa only [plug,slots,outsideSlots,List.append_assoc] using ih.append_left (slots left)

theorem slots_nodup_replace (ctx : Context α) (old new : Shape α)
    (hold : (slots (plug ctx old)).Nodup) (hn : (slots new).Nodup)
    (hd : ∀ c ∈ slots new, c ∉ outsideSlots ctx) : (slots (plug ctx new)).Nodup := by
  have hout := (List.nodup_append.mp ((slots_plug ctx old).nodup hold)).1
  apply (slots_plug ctx new).symm.nodup
  exact List.nodup_append.mpr ⟨hout,hn,fun i hi j hj he => hd j hj (he ▸ hi)⟩

theorem root_plug (ctx : Context α) (old new : Shape α) (hr : root new = root old) :
    root (plug ctx new) = root (plug ctx old) := by
  cases ctx with
  | hole => exact hr
  | left _ _ _ _ _ => rfl
  | right _ _ _ _ _ => rfl

theorem handles_plug (ctx : Context α) (shape : Shape α) :
    (handles (plug ctx shape)).Perm (outside ctx ++ handles shape) := by
  induction ctx with
  | hole => simp [plug,outside]
  | left i k t inner right ih =>
    have hfirst := ih.append_right (handles right)
    have hsecond := (List.Perm.refl (outside inner)).append
      (List.perm_append_comm : (handles shape ++ handles right).Perm (handles right ++ handles shape))
    have hs : ((outside inner ++ handles shape) ++ handles right).Perm
        ((outside inner ++ handles right) ++ handles shape) := by
      simpa only [List.append_assoc] using hsecond
    exact List.Perm.cons i (hfirst.trans hs)
  | right i k t left inner ih =>
    simpa only [plug,handles,outside,List.cons_append,List.append_assoc] using
      List.Perm.cons i (ih.append_left (handles left))

theorem mem_handles_plug (ctx : Context α) (shape : Shape α) (i : Nat) :
    i ∈ handles (plug ctx shape) ↔ i ∈ outside ctx ∨ i ∈ handles shape := by
  rw [(handles_plug ctx shape).mem_iff]
  exact List.mem_append

theorem mem_slots_plug (ctx : Context α) (shape : Shape α) (c : Nat) :
    c ∈ slots (plug ctx shape) ↔ c ∈ outsideSlots ctx ∨ c ∈ slots shape := by
  induction ctx with
  | hole => simp [plug,outsideSlots]
  | left _ _ _ _ _ ih =>
    simp only [plug,slots,List.mem_append,ih,outsideSlots,List.mem_append]
    grind
  | right _ _ _ _ _ ih =>
    simp only [plug,slots,List.mem_append,ih,outsideSlots,List.mem_append]
    grind

theorem rep_at (heap : Heap α) (parent born : Nat) (ctx : Context α) (shape : Shape α)
    (hr : Rep heap parent born (plug ctx shape)) :
    Rep heap (boundary ctx parent born).1 (boundary ctx parent born).2 shape := by
  induction ctx generalizing parent born with
  | hole => exact hr
  | left _ _ _ _ _ ih => exact ih _ _ hr.2.1
  | right _ _ _ _ _ ih => exact ih _ _ hr.2.2

theorem rep_replace (heap other : Heap α) (parent born : Nat) (ctx : Context α)
    (old new : Shape α) (hr : Rep heap parent born (plug ctx old))
    (hroot : root new = root old)
    (he : ∀ i ∈ outside ctx, other i = heap i)
    (hn : Rep other (boundary ctx parent born).1 (boundary ctx parent born).2 new) :
    Rep other parent born (plug ctx new) := by
  induction ctx generalizing parent born with
  | hole => exact hn
  | left i k t inner right ih =>
    refine ⟨?_,?_,?_⟩
    · change other i = some ⟨parent,born,.branch k t (root (plug inner new)) (root right)⟩
      rw [root_plug inner old new hroot]
      exact (he i (by simp [outside])).trans hr.1
    · exact ih i t hr.2.1 (fun j hj => he j (by simp [outside,hj])) hn
    · exact rep_frame heap other i t right hr.2.2 (fun j hj => he j (by simp [outside,hj]))
  | right i k t left inner ih =>
    refine ⟨?_,?_,?_⟩
    · change other i = some ⟨parent,born,.branch k t (root left) (root (plug inner new))⟩
      rw [root_plug inner old new hroot]
      exact (he i (by simp [outside])).trans hr.1
    · exact rep_frame heap other i t left hr.2.1 (fun j hj => he j (by simp [outside,hj]))
    · exact ih i t hr.2.2 (fun j hj => he j (by simp [outside,hj])) hn

theorem nodup_replace (ctx : Context α) (old new : Shape α)
    (hold : (handles (plug ctx old)).Nodup) (hn : (handles new).Nodup)
    (hd : ∀ i ∈ handles new, i ∉ outside ctx) : (handles (plug ctx new)).Nodup := by
  have hout : (outside ctx).Nodup := (List.nodup_append.mp ((handles_plug ctx old).nodup hold)).1
  apply (handles_plug ctx new).symm.nodup
  apply List.nodup_append.mpr
  refine ⟨hout,hn,?_⟩
  intro i hi j hj he
  exact hd j hj (he ▸ hi)

theorem ordered_replace (ctx : Context α) (old new : Shape α)
    (hold : Ordered (plug ctx old)) (hn : Ordered new) (hr : root new = root old) :
    Ordered (plug ctx new) := by
  induction ctx with
  | hole => exact hn
  | left _ _ _ inner _ ih =>
    refine ⟨?_,hold.2.1,ih hold.2.2.1,hold.2.2.2⟩
    simpa only [root_plug inner old new hr] using hold.1
  | right _ _ _ _ inner ih =>
    refine ⟨hold.1,?_,hold.2.2.1,ih hold.2.2.2⟩
    simpa only [root_plug inner old new hr] using hold.2.1

theorem bound_replace (ctx : Context α) (old new : Shape α) (limit : Nat)
    (ho : ∀ i ∈ handles (plug ctx old), i < limit)
    (hn : ∀ i ∈ handles new, i < limit) :
    ∀ i ∈ handles (plug ctx new), i < limit := by
  intro i hi
  rcases (mem_handles_plug ctx new i).mp hi with hc | hs
  · exact ho i ((mem_handles_plug ctx old i).mpr (Or.inl hc))
  · exact hn i hs

theorem interpret_replace (oldCells newCells : Nat → List α) (ctx : Context α)
    (old new : Shape α)
    (he : ∀ c ∈ outsideSlots ctx, newCells c = oldCells c)
    (hp : Equiv (interpret newCells new) (interpret oldCells old)) :
    Equiv (interpret newCells (plug ctx new)) (interpret oldCells (plug ctx old)) := by
  induction ctx with
  | hole => exact hp
  | left _ _ _ _ right ih =>
    refine .branch (ih (fun c hc => he c (by simp [outsideSlots,hc]))) ?_
    rw [interpret_frame oldCells newCells right (fun c hc => he c (by simp [outsideSlots,hc]))]
    exact Equiv.refl _
  | right _ _ _ left _ ih =>
    refine .branch ?_ (ih (fun c hc => he c (by simp [outsideSlots,hc])))
    rw [interpret_frame oldCells newCells left (fun c hc => he c (by simp [outsideSlots,hc]))]
    exact Equiv.refl _

end DynamicLexBFS.CertificateContext
