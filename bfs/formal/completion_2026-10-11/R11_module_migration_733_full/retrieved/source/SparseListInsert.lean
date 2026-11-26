module
public import SparseListRemove

@[expose] public section


set_option autoImplicit false

/-! A fresh address can occupy any represented list gap. Distinctness
is proved from the surviving list and does not require runtime scans. -/
namespace DynamicLexBFS.SparseListInsert
variable {α : Type}

theorem nodup (pre post : List α) (fresh : α) (hn : (pre++post).Nodup) (hf : fresh∉pre++post) :
    (pre++fresh::post).Nodup := by
  simp only [List.nodup_append] at hn
  have hp : fresh∉pre := fun h => hf (List.mem_append_left post h)
  have ht : fresh∉post := fun h => hf (List.mem_append_right pre h)
  refine List.nodup_append.mpr ⟨hn.1,List.nodup_cons.mpr ⟨ht,hn.2.1⟩,?_⟩
  intro left hl right hr he
  rcases List.mem_cons.mp hr with hr | hr
  · exact hp ((he.trans hr) ▸ hl)
  · exact hn.2.2 left hl right hr he

theorem replace_nodup (pre post : List α) (old fresh : α) (hn : (pre++old::post).Nodup)
    (hf : fresh∉pre++post) : (pre++fresh::post).Nodup :=
  nodup pre post fresh (SparseListRemove.nodup pre post old hn) hf

end DynamicLexBFS.SparseListInsert
