module
public import AuxRun

@[expose] public section

/-! Charge a computed suffix's incoming-list scans to the registered
affected set. No adjacency uniqueness is needed for the list-length charge. -/
namespace DynamicLexBFS.AuxMass
open Completion IndexedCost
variable {α : Type} [DecidableEq α]

theorem mass_subset (weight : α → Nat) (xs ys : List α) (hn : xs.Nodup) (hs : xs ⊆ ys) :
    mass weight xs ≤ mass weight ys := by
  induction xs generalizing ys with
  | nil => simp [mass]
  | cons v vs ih =>
    have htail := (List.nodup_cons.mp hn).2
    have hnot := (List.nodup_cons.mp hn).1
    have hv : v ∈ ys := hs (by simp)
    have hsub : vs ⊆ ys.filter (fun w => w != v) := by
      intro w hw
      refine List.mem_filter.mpr ⟨hs (List.mem_cons_of_mem _ hw),?_⟩
      have hne : w ≠ v := by intro he; subst w; exact hnot hw
      simpa using hne
    have ht := ih (ys.filter (fun w => w != v)) htail hsub
    have hc := remove_mass weight ys v hv
    simp only [mass]
    omega

theorem suffix_subset (E : α → α → Bool) (r : α) (V pre tail : List α)
    (hr : r ∈ V) (hc : Closed E V) (ho : RootedOrder E r V (pre ++ tail)) :
    tail ⊆ remaining V pre := by
  intro v hv
  apply (mem_remaining V pre v).mpr
  refine ⟨reachable_in E r V hc hr v ((ho.2.2.1 v).mpr (List.mem_append_right _ hv)),?_⟩
  intro hp
  exact (List.nodup_append.mp ho.2.1).2.2 v hp v hv rfl

end DynamicLexBFS.AuxMass
