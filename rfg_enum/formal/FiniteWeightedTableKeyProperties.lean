module
public import FiniteWeightedTableBind

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {K : Type u} {J : Type w}

def WeightedTableKeyProperty (allowed : K → Prop) (table : FiniteWeightedTable K) : Prop :=
  ∀ entry, entry ∈ table → allowed entry.fst

theorem weighted_table_insert_key_property [DecidableEq K] (allowed : K → Prop)
    (added : K × Int) (table : FiniteWeightedTable K)
    (newAllowed : allowed added.fst) (valid : WeightedTableKeyProperty allowed table) :
    WeightedTableKeyProperty allowed (weightedTableInsert added table) := by
  induction table with
  | nil =>
    intro entry member
    exact List.mem_singleton.mp member ▸ newAllowed
  | cons head tail ih =>
    have headAllowed := valid head List.mem_cons_self
    have tailAllowed : WeightedTableKeyProperty allowed tail := fun entry member =>
      valid entry (List.mem_cons.mpr (Or.inr member))
    by_cases same : head.fst = added.fst
    · rw [weightedTableInsert, if_pos same]
      intro entry member
      rcases List.mem_cons.mp member with equal | inside
      · exact equal ▸ headAllowed
      · exact tailAllowed entry inside
    · rw [weightedTableInsert, if_neg same]
      intro entry member
      rcases List.mem_cons.mp member with equal | inside
      · exact equal ▸ headAllowed
      · exact ih tailAllowed entry inside

theorem weighted_table_coalesce_key_property [DecidableEq K]
    (allowed : K → Prop) (table : FiniteWeightedTable K)
    (valid : WeightedTableKeyProperty allowed table) :
    WeightedTableKeyProperty allowed (weightedTableCoalesce table) := by
  induction table with
  | nil => exact valid
  | cons entry rest ih =>
    exact weighted_table_insert_key_property allowed entry (weightedTableCoalesce rest)
      (valid entry List.mem_cons_self)
      (ih (fun member inside => valid member (List.mem_cons.mpr (Or.inr inside))))

theorem weighted_table_remove_zeros_key_property (allowed : K → Prop)
    (table : FiniteWeightedTable K) (valid : WeightedTableKeyProperty allowed table) :
    WeightedTableKeyProperty allowed (weightedTableRemoveZeros table) := by
  induction table with
  | nil => exact valid
  | cons head tail ih =>
    have tailAllowed : WeightedTableKeyProperty allowed tail := fun entry member =>
      valid entry (List.mem_cons.mpr (Or.inr member))
    by_cases zero : head.snd = 0
    · rw [weightedTableRemoveZeros, if_pos zero]
      exact ih tailAllowed
    · rw [weightedTableRemoveZeros, if_neg zero]
      intro entry member
      rcases List.mem_cons.mp member with equal | inside
      · exact equal ▸ valid head List.mem_cons_self
      · exact ih tailAllowed entry inside

theorem weighted_table_compact_key_property [DecidableEq K] (allowed : K → Prop)
    (table : FiniteWeightedTable K) (valid : WeightedTableKeyProperty allowed table) :
    WeightedTableKeyProperty allowed (weightedTableCompact table) :=
  weighted_table_remove_zeros_key_property allowed (weightedTableCoalesce table)
    (weighted_table_coalesce_key_property allowed table valid)

theorem weighted_table_pushforward_key_property (mapping : K → J) (allowed : J → Prop)
    (table : FiniteWeightedTable K)
    (valid : WeightedTableKeyProperty (fun key => allowed (mapping key)) table) :
    WeightedTableKeyProperty allowed (weightedTablePushforward mapping table) := by
  intro entry member
  obtain ⟨original, inside, equal⟩ := List.mem_map.mp member
  exact equal ▸ valid original inside

theorem weighted_table_bind_key_property (allowed : J → Prop)
    (table : FiniteWeightedTable K) (branch : K → FiniteWeightedTable J)
    (valid : ∀ original, original ∈ table →
      WeightedTableKeyProperty allowed (branch original.fst)) :
    WeightedTableKeyProperty allowed (weightedTableBind table branch) := by
  intro entry member
  obtain ⟨original, inside, scaled⟩ := List.mem_flatMap.mp member
  obtain ⟨produced, outputMember, equal⟩ := List.mem_map.mp scaled
  exact equal ▸ valid original inside produced outputMember

end ReducibleFlow.Formal

