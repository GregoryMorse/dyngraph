module
public import WordHashCommonLoaderPlan

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonPlanCatalogue
open WordHashCommonFamily (Entry)
open WordHashCommonLoaderPlan (Op)

-- The complete catalogue depends only on the fixed algorithm source family.
-- It has no graph, machine-width or random-word argument.
def code (entry : Entry) : List Op := WordHashCommonLoaderPlan.ready WordHashCommonFamily.codeCapacity
  WordHashCommonFamily.scratchCapacity (WordHashCommonSourceTemplate.family entry)

def catalogue : List (Entry × List Op) := WordHashCommonFamily.inventory.map (fun entry=>(entry,code entry))

-- Row comparisons are reported separately from common-word execution events.
-- Physical representation and reads of the catalogue still need refinement.
def select (entry : Entry) : List (Entry × List Op) → List Op × Nat
  | [] => ([],0)
  | (key,plan)::rest => if key=entry then (plan,1) else
      let later:=select entry rest
      (later.1,later.2+1)

theorem select_bound (entry : Entry) (table : List (Entry × List Op)) :
    (select entry table).2≤table.length := by
  induction table with
  | nil => exact Nat.le_refl 0
  | cons head rest ih =>
    obtain ⟨key,plan⟩:=head
    dsimp only [select]
    split <;> simp only [List.length_cons] <;> omega

theorem select_generated (entries : List Entry) (entry : Entry) (member : entry∈entries) :
    (select entry (entries.map (fun key=>(key,code key)))).1=code entry := by
  induction entries with
  | nil => cases member
  | cons head rest ih =>
    rcases List.mem_cons.mp member with same|later
    · subst entry
      simp only [List.map_cons,select,ite_true]
    · simp only [List.map_cons,select]
      split
      · rename_i same
        rw [same]
      · exact ih later

theorem catalogue_select (entry : Entry) : (select entry catalogue).1=code entry :=
  select_generated _ entry (WordHashCommonFamily.inventory_complete entry)

theorem catalogue_length : catalogue.length=49 := by
  simp only [catalogue,List.length_map,WordHashCommonFamily.inventory_length]

theorem catalogue_select_bound (entry : Entry) : (select entry catalogue).2≤49 := by
  have h:=select_bound entry catalogue
  rw [catalogue_length] at h
  exact h

def capacity : Nat := WordHashCommonFamily.total (fun entry=>(code entry).length) WordHashCommonFamily.inventory

theorem code_capacity (entry : Entry) : (code entry).length≤capacity :=
  WordHashCommonFamily.member_total (fun key=>(code key).length) _ entry (WordHashCommonFamily.inventory_complete entry)

theorem code_source_bound (entry : Entry) : (code entry).length≤42*WordHashCommonFamily.codeCapacity+21 := by
  have h:=WordHashCommonLoaderPlan.ready_length WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
    (WordHashCommonSourceTemplate.family entry)
  have hs : WordHashCommonRawCompile.size (WordHashCommonSourceTemplate.family entry)≤WordHashCommonFamily.codeCapacity := by
    rw [WordHashCommonRawCompile.family_size]
    exact WordHashCommonFamily.source_size entry
  exact Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left 42 hs) 21)

def operations : List (Entry × List Op) → Nat
  | [] => 0
  | (_,plan)::rest => plan.length+operations rest

theorem generated_operations (entries : List Entry) :
    operations (entries.map (fun entry=>(entry,code entry)))+1=
      WordHashCommonFamily.total (fun entry=>(code entry).length) entries := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.map_cons,operations,WordHashCommonFamily.total]
    omega

theorem catalogue_operations : operations catalogue+1=capacity := generated_operations _

-- Counts list/row and operation constructors, not RAM words or Nat payloads.
def structureNodes (table : List (Entry × List Op)) : Nat := 2*table.length+2*operations table

theorem catalogue_structure_bound : structureNodes catalogue≤98+2*capacity := by
  have hc:=catalogue_operations
  dsimp only [structureNodes]
  rw [catalogue_length]
  omega

end DynamicLexBFS.WordHashCommonPlanCatalogue
