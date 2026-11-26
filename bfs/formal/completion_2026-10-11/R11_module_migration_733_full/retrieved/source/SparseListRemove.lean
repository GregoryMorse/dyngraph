module
public import SparseGeometry

@[expose] public section


set_option autoImplicit false

/-! Removing a known list position preserves distinctness and identifies
exactly the surviving members. Lists here describe state, not execution. -/
namespace DynamicLexBFS.SparseListRemove
variable {α : Type}

theorem nodup (pre post : List α) (key : α) (hn : (pre++key::post).Nodup) :
    (pre++post).Nodup := by
  simp only [List.nodup_append,List.nodup_cons] at hn
  exact List.nodup_append.mpr ⟨hn.1,hn.2.1.2,
    fun a ha b hb => hn.2.2 a ha b (List.mem_cons_of_mem key hb)⟩

theorem missing (pre post : List α) (key : α) (hn : (pre++key::post).Nodup) :
    key∉pre++post := by
  simp only [List.nodup_append,List.nodup_cons] at hn
  intro hk
  rcases List.mem_append.mp hk with hp | ht
  · exact hn.2.2 key hp key List.mem_cons_self rfl
  · exact hn.2.1.1 ht

theorem member (pre post : List α) (key query : α) (hn : (pre++key::post).Nodup) :
    query∈pre++post ↔ query∈pre++key::post ∧ query≠key := by
  constructor
  · intro hq
    have hnot : query≠key := fun he => missing pre post key hn (he ▸ hq)
    refine ⟨?_,hnot⟩
    simpa only [List.mem_append,List.mem_cons,hnot,false_or] using hq
  · rintro ⟨hq,hnot⟩
    simpa only [List.mem_append,List.mem_cons,hnot,false_or] using hq

end DynamicLexBFS.SparseListRemove
