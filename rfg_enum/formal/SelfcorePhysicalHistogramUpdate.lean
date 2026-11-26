module
public import SelfcorePhysicalHistogramRows
public import FiniteMarkedSelection

@[expose] public section

/-! Independent physical source assignments recover prefix/last populations
and the whole reverse boundary update when current/descendant rows are joined. -/
namespace ReducibleFlow.Formal
universe u v

public theorem histogramSplit {R : Type u} (rows : FiniteListing R) (d : Nat) (assignment : R → Fin (d+1)) :
    selfcorePhysicalHistogram rows (d+1) assignment=
      ((finListing d).elements.map (fun i => (tagFiberListing rows assignment i.castSucc).elements.length))++
      [(tagFiberListing rows assignment (Fin.last d)).elements.length] := by
  simp only [selfcorePhysicalHistogram,finListing,List.finRange_succ_last,List.map_append,List.map_map,
    Function.comp_def,List.map_cons,List.map_nil]

theorem selfcore_physical_histogram_prefix_last_populations
    {R : Type u} (rows : FiniteListing R) (d : Nat) (assignment : R → Fin (d+1)) :
    (selfcorePhysicalHistogram rows (d+1) assignment).dropLast.sum=
      selectionSize rows.elements (fun a => (assignment a).val<d) ∧
    (selfcorePhysicalHistogram rows (d+1) assignment).getLastD 0=
      selectionSize rows.elements (fun a => (assignment a).val=d) := by
  classical
  have split := histogramSplit rows d assignment
  have total : (selfcorePhysicalHistogram rows (d+1) assignment).sum=rows.elements.length :=
    color_population_vector_total rows (finListing (d+1)) assignment
  have lastSize : (tagFiberListing rows assignment (Fin.last d)).elements.length=
      selectionSize rows.elements (fun a => (assignment a).val=d) := by
    have counted := selection_size_listing rows (fun a => assignment a=Fin.last d)
    have predicate : (fun a => assignment a=Fin.last d)=(fun a => (assignment a).val=d) := by
      funext a
      exact propext ⟨fun same => congrArg Fin.val same,fun same => Fin.ext same⟩
    exact counted.trans (congrArg (selectionSize rows.elements) predicate)
  have partition := selection_size_test_partition rows.elements (fun _ => True) (fun a => (assignment a).val=d)
  have optional : (fun a => ¬ (assignment a).val=d ∧ True)=(fun a => (assignment a).val<d) := by
    funext a
    apply propext
    have bound := (assignment a).isLt
    exact ⟨fun h => by omega, fun h => ⟨by omega, trivial⟩⟩
  have mandatory : (fun a => (assignment a).val=d ∧ True)=(fun a => (assignment a).val=d) := by funext a; exact and_true _
  rw [optional,mandatory] at partition
  have allRows : selectionSize rows.elements (fun _ => True)=rows.elements.length := by simp [selectionSize]
  rw [allRows] at partition
  rw [split,List.sum_append,List.sum_cons,List.sum_nil] at total
  simp only [Nat.add_zero] at total
  rw [lastSize] at total
  rw [split,List.dropLast_concat,List.getLastD_concat,lastSize]
  exact ⟨by omega,rfl⟩

public theorem combinedCoefficient {D : Type u} {C : Type v} (descendants : FiniteListing D) (current : FiniteListing C)
    (parts : Nat) (oldAssignment : D → Fin parts) (newAssignment : C → Fin parts) (i : Fin parts) :
    (tagFiberListing (sumListing descendants current) (Sum.elim oldAssignment newAssignment) i).elements.length=
      (tagFiberListing descendants oldAssignment i).elements.length+(tagFiberListing current newAssignment i).elements.length := by
  classical
  have counted := selection_size_marked_sum descendants current (fun a => oldAssignment a=i) (fun a => newAssignment a=i)
  have predicate : (fun a => Sum.elim oldAssignment newAssignment a=i)=
      Sum.elim (fun a => oldAssignment a=i) (fun a => newAssignment a=i) := by funext a; cases a <;> rfl
  calc
    _ = selectionSize (sumListing descendants current).elements
        (fun a => Sum.elim oldAssignment newAssignment a=i) :=
      selection_size_listing _ _
    _ = selectionSize descendants.elements (fun a => oldAssignment a=i)+
        selectionSize current.elements (fun a => newAssignment a=i) := by rw [predicate,counted]
    _ = _ := by rw [← selection_size_listing descendants (fun a => oldAssignment a=i),
      ← selection_size_listing current (fun a => newAssignment a=i)]; rfl

theorem selfcore_physical_histogram_WHOLE_current_descendant_merge
    {D : Type u} {C : Type v} (descendants : FiniteListing D) (current : FiniteListing C)
    (parts : Nat) (oldAssignment : D → Fin parts) (newAssignment : C → Fin parts) :
    selfcorePhysicalHistogram (sumListing descendants current) parts (Sum.elim oldAssignment newAssignment)=
      List.zipWith (·+·) (selfcorePhysicalHistogram descendants parts oldAssignment) (selfcorePhysicalHistogram current parts newAssignment) := by
  unfold selfcorePhysicalHistogram
  rw [List.zipWith_map,List.zipWith_self]
  apply congrArg (fun f => List.map f (finListing parts).elements)
  funext i
  exact combinedCoefficient descendants current parts oldAssignment newAssignment i

theorem selfcore_physical_histogram_reverse_lower_current_descendant_update
    {D : Type u} {C : Type v} (descendants : FiniteListing D) (current : FiniteListing C)
    (d : Nat) (oldAssignment : D → Fin (d+1)) (newAssignment : C → Fin (d+1)) :
    (selfcorePhysicalHistogram (sumListing descendants current) (d+1) (Sum.elim oldAssignment newAssignment)).dropLast=
      List.zipWith (·+·) (selfcorePhysicalHistogram descendants (d+1) oldAssignment).dropLast
        (selfcorePhysicalHistogram current (d+1) newAssignment).dropLast := by
  rw [histogramSplit,histogramSplit descendants,histogramSplit current]
  simp only [List.dropLast_concat,List.zipWith_map,List.zipWith_self]
  apply congrArg (fun f => List.map f (finListing d).elements)
  funext i
  exact combinedCoefficient descendants current (d+1) oldAssignment newAssignment i.castSucc

theorem selfcore_physical_histogram_actual_reverse_optional_mandatory_update
    {D : Type u} {C : Type v} (descendants : FiniteListing D) (current : FiniteListing C)
    (d : Nat) (oldAssignment : D → Fin (d+1)) (newAssignment : C → Fin (d+1)) :
    selectionSize (sumListing descendants current).elements (fun a => (Sum.elim oldAssignment newAssignment a).val<d)=
      (selfcorePhysicalHistogram descendants (d+1) oldAssignment).dropLast.sum+current.elements.length-
        (selfcorePhysicalHistogram current (d+1) newAssignment).getLastD 0 ∧
    selectionSize (sumListing descendants current).elements (fun a => (Sum.elim oldAssignment newAssignment a).val=d)=
      (selfcorePhysicalHistogram descendants (d+1) oldAssignment).getLastD 0+
        (selfcorePhysicalHistogram current (d+1) newAssignment).getLastD 0 := by
  classical
  have old := selfcore_physical_histogram_prefix_last_populations descendants d oldAssignment
  have fresh := selfcore_physical_histogram_prefix_last_populations current d newAssignment
  have total : (selfcorePhysicalHistogram current (d+1) newAssignment).sum=current.elements.length :=
    color_population_vector_total current (finListing (d+1)) newAssignment
  have mass : (selfcorePhysicalHistogram current (d+1) newAssignment).dropLast.sum+
      (selfcorePhysicalHistogram current (d+1) newAssignment).getLastD 0=current.elements.length := by
    rw [histogramSplit,List.dropLast_concat,List.getLastD_concat]
    rw [histogramSplit,List.sum_append,List.sum_cons,List.sum_nil] at total
    simp only [Nat.add_zero] at total
    exact total
  have optional := selection_size_marked_sum descendants current (fun a => (oldAssignment a).val<d) (fun a => (newAssignment a).val<d)
  have mandatory := selection_size_marked_sum descendants current (fun a => (oldAssignment a).val=d) (fun a => (newAssignment a).val=d)
  have optionalPred : (fun a => (Sum.elim oldAssignment newAssignment a).val<d)=
      Sum.elim (fun a => (oldAssignment a).val<d) (fun a => (newAssignment a).val<d) := by funext a; cases a <;> rfl
  have mandatoryPred : (fun a => (Sum.elim oldAssignment newAssignment a).val=d)=
      Sum.elim (fun a => (oldAssignment a).val=d) (fun a => (newAssignment a).val=d) := by funext a; cases a <;> rfl
  rw [optionalPred,optional,← old.1,← fresh.1,mandatoryPred,mandatory,← old.2,← fresh.2]
  exact ⟨by omega,rfl⟩

end ReducibleFlow.Formal

