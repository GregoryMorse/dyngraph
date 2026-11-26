module
public import NamedVerifier
public import SliceMarkProgram

@[expose] public section

/-! Recover the supplied order from a positively checked event tree.
The traversal and vertex mapping avoid growing-list concatenations.
Counts combine structural visits, emitted marks and charged list mapping. -/
namespace DynamicLexBFS.VerifierOrder
open History SliceMarks
variable {α : Type}

def vertexMap : List (Mark α) → List α × Nat
  | [] => ([],1)
  | m :: ms =>
      let tail := vertexMap ms
      (m.vertex :: tail.1,tail.2+3)

theorem vertex_map_correct_cost (ms : List (Mark α)) :
    (vertexMap ms).1=ms.map Mark.vertex ∧ (vertexMap ms).2=3*ms.length+1 := by
  induction ms with
  | nil => exact ⟨rfl,rfl⟩
  | cons m ms ih =>
    refine ⟨?_,?_⟩
    · simp only [vertexMap,ih.1,List.map_cons]
    · simp only [vertexMap,ih.2,List.length_cons]
      omega

def recover (h : Tree α) : List α × Nat :=
  let collected := SliceMarkProgram.collect h []
  let mapped := vertexMap collected.items
  (mapped.1,collected.visits+collected.emitted+mapped.2+1)

theorem recover_items (h : Tree α) :
    (recover h).1 = (marks h).map Mark.vertex := by
  have hm := (vertex_map_correct_cost (SliceMarkProgram.collect h []).items).1
  change (vertexMap (SliceMarkProgram.collect h []).items).1 = _
  rw [hm,SliceMarkProgram.collect_items,List.append_nil]

theorem recover_charge (h : Tree α) : (recover h).2 ≤ 5*Size.nodes h+2 := by
  have hm := (vertex_map_correct_cost (SliceMarkProgram.collect h []).items).2
  have hl := congrArg List.length (SliceMarkProgram.collect_items h [])
  simp only [List.append_nil] at hl
  have he := SliceMarkProgram.collect_emitted h []
  have hlen : (SliceMarkProgram.collect h []).items.length=(SliceMarkProgram.collect h []).emitted :=
    hl.trans he.symm
  rw [hlen] at hm
  have hc := SliceMarkProgram.collect_counts h []
  change (SliceMarkProgram.collect h []).visits+(SliceMarkProgram.collect h []).emitted+
    (vertexMap (SliceMarkProgram.collect h []).items).2+1 ≤ _
  omega

variable [DecidableEq α]

theorem stored_recovery (E : α → α → Bool) (r : α)
    (V order : List α) (candidate : Tree α) (hr : r ∈ V) (hn : V.Nodup)
    (ho : Completion.RootedOrder E r V order)
    (he : Equiv candidate (run E 1 order (Size.initial r V))) :
    (recover candidate).1=order ∧ (recover candidate).2 ≤ 5*Size.nodes candidate+2 := by
  rw [recover_items]
  exact ⟨SliceMarks.stored_mark_order E r V order candidate hr hn ho.2.2.2 he,
    recover_charge candidate⟩

theorem checked_recovery (E : α → α → Bool) (succ : α → List α)
    (r : α) (V order : List α) (candidate : Tree α)
    (hr : r ∈ V) (hn : V.Nodup) (hc : Completion.Closed E V)
    (ho : Completion.RootedOrder E r V order)
    (ha : ∀ v w, w ∈ succ v ↔ E v w = true) (hs : ∀ v, (succ v).Nodup)
    (hcheck : (NamedVerifier.check succ r V order candidate).1=true) :
    (recover candidate).1=order ∧ (recover candidate).2 ≤ 5*Size.nodes candidate+2 := by
  exact stored_recovery E r V order candidate hr hn ho
    ((NamedVerifier.check_correct_cost E succ r V order candidate hr hn hc ho ha hs).1.mp hcheck)

end DynamicLexBFS.VerifierOrder
