module
public import LevelStore

@[expose] public section

/-! Fill indexed endpoints by reading each computed suffix vertex's actual
level and updating that level's last position. No retained prefix is scanned. -/
namespace DynamicLexBFS.LevelRun
open Completion
variable {α : Type} [DecidableEq α]

def fill (levels : α → Nat) : LevelStore.State → Nat → List α → LevelStore.State × Nat
  | state, _, [] => (state,0)
  | state, position, v :: vs =>
    let changed := LevelStore.append state (levels v) position
    let rest := fill levels changed (position+1) vs
    (rest.1,rest.2+4)

theorem fill_correct_cost (E : α → α → Bool) (r : α) (V pre suffix : List α)
    (aux : AuxCore.State α) (state : LevelStore.State)
    (hm : AuxCore.Model E r V (pre ++ suffix) aux) (hr : r ∈ V) (hn : V.Nodup)
    (hb : LevelStore.Model state (pre.map (LevelValues.level aux))) :
    LevelStore.Model (fill (LevelValues.level aux) state (pre.length+1) suffix).1
      ((pre ++ suffix).map (LevelValues.level aux)) ∧
      (fill (LevelValues.level aux) state (pre.length+1) suffix).2 = 4*suffix.length := by
  induction suffix generalizing pre state with
  | nil => simpa only [fill,List.append_nil,List.length_nil,Nat.mul_zero,and_true] using hb
  | cons v vs ih =>
    have hmax : ∀ k ∈ pre.map (LevelValues.level aux), k ≤ LevelValues.level aux v := by
      intro k hk
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hk
      exact LevelValues.prefix_le_pivot E r v V pre vs aux hm hr hn w hw
    have ha := LevelStore.append_model state (pre.map (LevelValues.level aux)) (LevelValues.level aux v) hb hmax
    have hm' : AuxCore.Model E r V ((pre ++ [v]) ++ vs) aux := by
      simpa only [List.append_assoc,List.singleton_append] using hm
    have hb' : LevelStore.Model (LevelStore.append state (LevelValues.level aux v) (pre.length+1))
        ((pre ++ [v]).map (LevelValues.level aux)) := by
      simpa only [List.length_map,List.map_append,List.map_cons,List.map_nil] using ha
    have ht := ih (pre ++ [v]) (LevelStore.append state (LevelValues.level aux v) (pre.length+1)) hm' hb'
    constructor
    · simpa only [fill,List.append_assoc,List.singleton_append,List.length_append,List.length_singleton] using ht.1
    · have hh := ht.2
      simp only [List.length_append,List.length_singleton] at hh
      simp only [fill,List.length_cons]
      omega

end DynamicLexBFS.LevelRun
