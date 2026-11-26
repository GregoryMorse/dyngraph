module
public import FiniteWeightedTableBind

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v
variable {K : Type u} {J : Type v}

theorem weighted_table_insert_preserves_key_property [DecidableEq K]
    (added : K × Int) (table : FiniteWeightedTable K) (property : K → Prop)
    (newKey : property added.fst) (oldKeys : ∀ entry, entry ∈ table → property entry.fst) :
    ∀ entry, entry ∈ weightedTableInsert added table → property entry.fst := by
  induction table with
  | nil =>
    intro entry member
    have same : entry = added := (List.mem_singleton.mp member)
    exact same ▸ newKey
  | cons head tail ih =>
    have previous := oldKeys head List.mem_cons_self
    have remaining := ih (fun entry member => oldKeys entry (List.mem_cons.mpr (Or.inr member)))
    intro entry member
    by_cases same : head.fst = added.fst
    · rw [weightedTableInsert, ite_eq_left same] at member
      rcases List.mem_cons.mp member with equal | before
      · exact (congrArg Prod.fst equal).symm ▸ previous
      · exact oldKeys entry (List.mem_cons.mpr (Or.inr before))
    · rw [weightedTableInsert, ite_eq_right same] at member
      rcases List.mem_cons.mp member with equal | later
      · exact equal ▸ previous
      · exact remaining entry later

theorem weighted_table_coalesce_preserves_key_property [DecidableEq K]
    (table : FiniteWeightedTable K) (property : K → Prop)
    (keys : ∀ entry, entry ∈ table → property entry.fst) :
    ∀ entry, entry ∈ weightedTableCoalesce table → property entry.fst := by
  induction table with
  | nil => intro entry member; cases member
  | cons head tail ih =>
    exact weighted_table_insert_preserves_key_property head (weightedTableCoalesce tail) property
      (keys head List.mem_cons_self) (ih (fun entry member => keys entry (List.mem_cons.mpr (Or.inr member))))

theorem weighted_table_remove_zeros_preserves_key_property (table : FiniteWeightedTable K) (property : K → Prop)
    (keys : ∀ entry, entry ∈ table → property entry.fst) :
    ∀ entry, entry ∈ weightedTableRemoveZeros table → property entry.fst := by
  induction table with
  | nil => intro entry member; cases member
  | cons head tail ih =>
    have remaining := ih (fun entry member => keys entry (List.mem_cons.mpr (Or.inr member)))
    intro entry member
    by_cases zero : head.snd = 0
    · rw [weightedTableRemoveZeros, ite_eq_left zero] at member
      exact remaining entry member
    · rw [weightedTableRemoveZeros, ite_eq_right zero] at member
      rcases List.mem_cons.mp member with same | before
      · exact same ▸ keys head List.mem_cons_self
      · exact remaining entry before

theorem weighted_table_compact_preserves_key_property [DecidableEq K]
    (table : FiniteWeightedTable K) (property : K → Prop)
    (keys : ∀ entry, entry ∈ table → property entry.fst) :
    ∀ entry, entry ∈ weightedTableCompact table → property entry.fst :=
  weighted_table_remove_zeros_preserves_key_property (weightedTableCoalesce table) property
    (weighted_table_coalesce_preserves_key_property table property keys)

theorem weighted_table_scale_preserves_key_property (coefficient : Int) (table : FiniteWeightedTable K)
    (property : K → Prop) (keys : ∀ entry, entry ∈ table → property entry.fst) :
    ∀ entry, entry ∈ weightedTableScale coefficient table → property entry.fst := by
  intro entry member
  obtain ⟨source, present, rfl⟩ := List.mem_map.mp member
  exact keys source present

theorem weighted_table_bind_preserves_key_property (table : FiniteWeightedTable K)
    (branch : K → FiniteWeightedTable J) (property : J → Prop)
    (keys : ∀ key entry, entry ∈ branch key → property entry.fst) :
    ∀ entry, entry ∈ weightedTableBind table branch → property entry.fst := by
  intro entry member
  obtain ⟨source, _, present⟩ := List.mem_flatMap.mp member
  exact weighted_table_scale_preserves_key_property source.snd (branch source.fst) property
    (keys source.fst) entry present

end ReducibleFlow.Formal

