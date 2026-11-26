module
public import SelfcoreAllPathLevelShape

@[expose] public section

/-! Independent physical label frames for positive-depth selfcore chains.
There is no graph or canonical graph state in the index. Root h and mark m
are fixed; the innermost physical stratum is genuinely fat. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

abbrev SelfcoreChainOrdinary (h m : V) := {v : V // v ≠ h ∧ v ≠ m}

structure SelfcoreChainLabelFrame (h m : V) (depth : Nat) (markEntry : Bool) where
  owner : V → Fin (depth + 2)
  entry : Fin (depth + 2) → V
  root : owner h = 0
  mark : owner m = ⟨depth + 1, by omega⟩
  entryIn : ∀ i, owner (entry i) = i
  rootEntry : entry 0 = h
  terminal : entry ⟨depth + 1, by omega⟩ = m ↔ markEntry = true
  terminalFat : ∃ v, owner v = ⟨depth + 1, by omega⟩ ∧ v ≠ m

abbrev SelfcoreChainEntryChoice (h m : V) {depth : Nat} (markEntry : Bool)
    (tag : SelfcoreChainOrdinary h m → Fin (depth + 2)) (i : Fin (depth + 1)) :=
  {choice : Option (SelfcoreChainOrdinary h m) // match choice with
    | none => i.val = depth ∧ markEntry = true
    | some a => tag a = i.succ ∧ ¬ (i.val = depth ∧ markEntry = true)}

structure SelfcoreChainLabelCode (h m : V) (depth : Nat) (markEntry : Bool) where
  tag : SelfcoreChainOrdinary h m → Fin (depth + 2)
  choices : ∀ i : Fin (depth + 1), SelfcoreChainEntryChoice h m markEntry tag i
  terminalFat : ∃ a, tag a = ⟨depth + 1, by omega⟩

noncomputable def selfcoreChainOwner {h m : V} {depth : Nat}
    (tag : SelfcoreChainOrdinary h m → Fin (depth + 2)) (v : V) : Fin (depth + 2) := by
  classical
  exact if root : v = h then 0 else if mark : v = m then ⟨depth + 1, by omega⟩ else tag ⟨v, root, mark⟩

noncomputable def selfcoreChainCodeToFrame {h m : V} (different : m ≠ h) {depth : Nat} {markEntry : Bool}
    (code : SelfcoreChainLabelCode h m depth markEntry) : SelfcoreChainLabelFrame h m depth markEntry := by
  classical
  let owner := selfcoreChainOwner code.tag
  let entry : Fin (depth + 2) → V := Fin.cases h (fun i => match (code.choices i).val with
    | none => m | some a => a.val)
  have root : owner h = 0 := by simp [owner, selfcoreChainOwner]
  have mark : owner m = ⟨depth + 1, by omega⟩ := by
    simp [owner, selfcoreChainOwner, different]
  have ordinary : ∀ a : SelfcoreChainOrdinary h m, owner a.val = code.tag a := by
    intro a
    simp only [owner, selfcoreChainOwner, dite_eq_right a.property.1, dite_eq_right a.property.2]
  have entryIn : ∀ i, owner (entry i) = i := by
    intro i
    cases i using Fin.cases with
    | zero => exact root
    | succ i =>
      cases choice : (code.choices i).val with
      | none =>
        have forced := (code.choices i).property
        rw [choice] at forced
        change owner (match (code.choices i).val with | none => m | some a => a.val) = i.succ
        rw [choice]
        rw [mark]
        exact Fin.ext (by simp only [Fin.val_succ]; omega)
      | some a =>
        have selected := (code.choices i).property
        rw [choice] at selected
        change owner (match (code.choices i).val with | none => m | some a => a.val) = i.succ
        rw [choice]
        exact (ordinary a).trans selected.1
  have last : (⟨depth + 1, by omega⟩ : Fin (depth + 2)) = (⟨depth, by omega⟩ : Fin (depth + 1)).succ := Fin.ext rfl
  refine ⟨owner, entry, root, mark, entryIn, rfl, ?_, ?_⟩
  · rw [last]
    cases choice : (code.choices ⟨depth, by omega⟩).val with
    | none =>
      have forced := (code.choices ⟨depth, by omega⟩).property
      rw [choice] at forced
      change (match (code.choices ⟨depth, by omega⟩).val with | none => m | some a => a.val) = m ↔ markEntry = true
      rw [choice]
      exact ⟨fun _ => forced.2, fun _ => rfl⟩
    | some a =>
      have selected := (code.choices ⟨depth, by omega⟩).property
      rw [choice] at selected
      change (match (code.choices ⟨depth, by omega⟩).val with | none => m | some a => a.val) = m ↔ markEntry = true
      rw [choice]
      exact ⟨fun same => False.elim (a.property.2 same), fun flag => False.elim (selected.2 ⟨rfl, flag⟩)⟩
  · obtain ⟨a, member⟩ := code.terminalFat
    exact ⟨a.val, (ordinary a).trans member, a.property.2⟩

noncomputable def selfcoreChainFrameToCode {h m : V} {depth : Nat} {markEntry : Bool}
    (frame : SelfcoreChainLabelFrame h m depth markEntry) : SelfcoreChainLabelCode h m depth markEntry := by
  classical
  let tag := fun a : SelfcoreChainOrdinary h m => frame.owner a.val
  have entryNotRoot : ∀ i : Fin (depth + 1), frame.entry i.succ ≠ h := by
    intro i same
    have selected := frame.entryIn i.succ
    rw [same, frame.root] at selected
    have impossible := congrArg Fin.val selected
    change 0 = i.val + 1 at impossible
    omega
  have entryMark : ∀ i : Fin (depth + 1), frame.entry i.succ = m ↔ i.val = depth ∧ markEntry = true := by
    intro i
    constructor
    · intro same
      have selected := frame.entryIn i.succ
      rw [same, frame.mark] at selected
      have value := congrArg Fin.val selected
      have last : i.succ = (⟨depth + 1, by omega⟩ : Fin (depth + 2)) := Fin.ext (by simp only [Fin.val_succ] at value ⊢; omega)
      exact ⟨by simp only [Fin.val_succ] at value; omega, frame.terminal.mp (last ▸ same)⟩
    · rintro ⟨same, flag⟩
      have last : i.succ = (⟨depth + 1, by omega⟩ : Fin (depth + 2)) := Fin.ext (by simp only [Fin.val_succ]; omega)
      exact last.symm ▸ frame.terminal.mpr flag
  let choices : ∀ i, SelfcoreChainEntryChoice h m markEntry tag i := fun i =>
    if same : frame.entry i.succ = m then ⟨none, (entryMark i).mp same⟩ else
      ⟨some ⟨frame.entry i.succ, entryNotRoot i, same⟩, frame.entryIn i.succ, fun forced => same ((entryMark i).mpr forced)⟩
  refine ⟨tag, choices, ?_⟩
  obtain ⟨a, member, notMark⟩ := frame.terminalFat
  have notRoot : a ≠ h := by
    intro same
    rw [same, frame.root] at member
    have impossible := congrArg Fin.val member
    change 0 = depth + 1 at impossible
    omega
  exact ⟨⟨a, notRoot, notMark⟩, member⟩

end ReducibleFlow.Formal

