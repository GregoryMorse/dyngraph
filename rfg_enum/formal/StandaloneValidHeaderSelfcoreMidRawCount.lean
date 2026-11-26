module
public import StandaloneValidHeaderSelfcoreMidCount

@[expose] public section

/-! Every whole physical decoration has Q mass bounded by its level sizes;
therefore the packed mid sum equals the full raw histogram recurrence. -/
namespace ReducibleFlow.Formal

def standaloneValidHeaderSelfcoreHistoryQMass (history : StandaloneValidHeaderSelfcoreMidHistory) : Nat :=
  (history.map (fun row => row.headD 0)).sum

def standaloneValidHeaderSelfcoreRemainingQCapacity (sizes : Nat → Nat) : Nat → Nat → Nat
  | _start,0 => 0
  | start,count+1 => sizes start+1+standaloneValidHeaderSelfcoreRemainingQCapacity sizes (start+1) count

public theorem zipQBound (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat) :
    standaloneValidHeaderSelfcorePrefixQMass (history.zip degrees)≤standaloneValidHeaderSelfcoreHistoryQMass history := by
  induction history generalizing degrees with
  | nil => exact Nat.le_refl 0
  | cons row rest ih =>
    cases degrees with
    | nil => simp [standaloneValidHeaderSelfcorePrefixQMass,standaloneValidHeaderSelfcoreHistoryQMass]
    | cons degree tail =>
      have later := ih tail
      simp only [standaloneValidHeaderSelfcorePrefixQMass,standaloneValidHeaderSelfcoreHistoryQMass,List.zip_cons_cons,
        List.map_cons,List.sum_cons] at later ⊢
      omega

public theorem MKeyBound (s : Nat) (entry : StandaloneValidHeaderFMMP2bMKey × Int)
    (member : entry∈standaloneValidHeaderSelfcorePhysicalMTable s) : entry.1.1≤s+1 := by
  obtain ⟨graph,inside,same⟩ := List.mem_map.mp member
  subst entry
  exact standalone_valid_header_selfcore_M_physical_source_q_budget s (finListing (s+3)) (fin_listing_length _)
    ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩
    (by intro equal; have equalVal := congrArg Fin.val equal; change 0=2 at equalVal; omega)
    (by intro equal; have equalVal := congrArg Fin.val equal; change 1=2 at equalVal; omega) graph

public theorem IsKeyBound (s : Nat) (entry : Nat × Int)
    (member : entry∈standaloneValidHeaderSelfcorePhysicalIsTable s) : entry.1≤s+1 := by
  cases s with
  | zero => cases member
  | succ s =>
    obtain ⟨graph,inside,same⟩ := List.mem_map.mp member
    subst entry
    exact standalone_valid_header_selfcore_Is_physical_FULL_Q_budget (s+1) (finListing (s+3)) (fin_listing_length _)
      ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩
      (by intro equal; have equalVal := congrArg Fin.val equal; change 0=2 at equalVal; omega) graph

public theorem terminalRaw (n size : Nat) (entryMark : Bool) (history : StandaloneValidHeaderSelfcoreMidHistory)
    (degrees : List Nat) (budget : standaloneValidHeaderSelfcoreHistoryQMass history+size+1≤n) :
    standaloneValidHeaderSelfcoreMidTerminal entryMark size (FlatStrongNumber (size+1) : Int)
      (standaloneValidHeaderSelfcorePhysicalIsTable size) history degrees (standaloneValidHeaderSelfcoreFsumPacked (n+1))=
    standaloneValidHeaderSelfcoreMidTerminal entryMark size (FlatStrongNumber (size+1) : Int)
      (standaloneValidHeaderSelfcorePhysicalIsTable size) history degrees standaloneValidHeaderSelfcoreFsumRaw := by
  have raw : ∀ q, q≤size+1 → standaloneValidHeaderSelfcoreFsumPacked (n+1) (history++[[q]]) degrees=
      standaloneValidHeaderSelfcoreFsumRaw (history++[[q]]) degrees := by
    intro q small
    apply standalone_valid_header_selfcore_FULL_fsum_code_zero_raw_packed_equal
    have bounded := zipQBound (history++[[q]]) degrees
    simp only [standaloneValidHeaderSelfcoreHistoryQMass,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,List.headD_cons,Nat.add_zero] at bounded
    change standaloneValidHeaderSelfcorePrefixQMass ((history++[[q]]).zip degrees)≤standaloneValidHeaderSelfcoreHistoryQMass history+q at bounded
    omega
  cases entryMark with
  | true =>
    unfold standaloneValidHeaderSelfcoreMidTerminal
    simp only [ite_true]
    apply congrArg List.sum
    apply List.map_congr_left
    intro q member
    have small : q≤size+1 := by have bound := List.mem_range.mp member; omega
    rw [raw q small]
  | false =>
    simp only [standaloneValidHeaderSelfcoreMidTerminal,ite_eq_right Bool.false_ne_true]
    unfold weightedTableObservation
    apply congrArg List.sum
    apply List.map_congr_left
    intro entry member
    exact congrArg (fun value : Int => entry.2*value) (raw entry.1 (IsKeyBound size entry member))

noncomputable def standaloneValidHeaderSelfcorePhysicalMidRawSum (k : Nat) (sizes : Nat → Nat) (entryMark : Bool)
    (j : Fin (k+1)) (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat) : Int :=
  standaloneValidHeaderSelfcoreMidDecorationSum k (fun index => standaloneValidHeaderSelfcorePhysicalMTable (sizes index))
    entryMark (sizes k) (FlatStrongNumber (sizes k+1) : Int) (standaloneValidHeaderSelfcorePhysicalIsTable (sizes k))
    standaloneValidHeaderSelfcoreFsumRaw j history degrees

theorem standalone_valid_header_selfcore_WHOLE_physical_mid_packed_raw_sum
    (n k : Nat) (sizes : Nat → Nat) (entryMark : Bool) (j : Fin (k+1))
    (history : StandaloneValidHeaderSelfcoreMidHistory) (degrees : List Nat)
    (budget : standaloneValidHeaderSelfcoreHistoryQMass history+
      standaloneValidHeaderSelfcoreRemainingQCapacity sizes j.val (k+1-j.val)≤n) :
    standaloneValidHeaderSelfcorePhysicalMidSum k sizes entryMark (n+1) j history degrees=
      standaloneValidHeaderSelfcorePhysicalMidRawSum k sizes entryMark j history degrees := by
  have all : ∀ distance, ∀ index : Fin (k+1), k-index.val=distance → ∀ history degrees,
      standaloneValidHeaderSelfcoreHistoryQMass history+standaloneValidHeaderSelfcoreRemainingQCapacity sizes index.val (k+1-index.val)≤n →
      standaloneValidHeaderSelfcorePhysicalMidSum k sizes entryMark (n+1) index history degrees=
        standaloneValidHeaderSelfcorePhysicalMidRawSum k sizes entryMark index history degrees := by
    intro distance
    induction distance using Nat.strongRecOn with
    | ind distance ih =>
      intro index measured history degrees budget
      unfold standaloneValidHeaderSelfcorePhysicalMidSum standaloneValidHeaderSelfcorePhysicalMidRawSum
      rw [standaloneValidHeaderSelfcoreMidDecorationSum.eq_def,standaloneValidHeaderSelfcoreMidDecorationSum.eq_def]
      by_cases terminal : index.val=k
      · simp only [dite_eq_left terminal]
        have bound : standaloneValidHeaderSelfcoreHistoryQMass history+sizes k+1≤n := by
          simpa only [terminal,Nat.add_sub_cancel_left,standaloneValidHeaderSelfcoreRemainingQCapacity,Nat.add_zero,Nat.add_assoc] using budget
        exact terminalRaw n (sizes k) entryMark history degrees bound
      · simp only [dite_eq_right terminal]
        unfold weightedTableObservation
        apply congrArg List.sum
        apply List.map_congr_left
        intro entry member
        have small := MKeyBound (sizes index.val) entry member
        have bounded : index.val+1<k+1 := by omega
        have less : k-(index.val+1)<distance := by omega
        have remaining : k+1-index.val=(k+1-(index.val+1))+1 := by omega
        rw [remaining,standaloneValidHeaderSelfcoreRemainingQCapacity] at budget
        have nextBudget : standaloneValidHeaderSelfcoreHistoryQMass (history++[[entry.1.1,entry.1.2.1]])+
            standaloneValidHeaderSelfcoreRemainingQCapacity sizes (index.val+1) (k+1-(index.val+1))≤n := by
          simp only [standaloneValidHeaderSelfcoreHistoryQMass,List.map_append,List.map_cons,List.map_nil,List.sum_append,
            List.sum_cons,List.sum_nil,List.headD_cons,Nat.add_zero]
          change standaloneValidHeaderSelfcoreHistoryQMass history+entry.1.1+_≤n
          omega
        have child := ih _ less ⟨index.val+1,bounded⟩ rfl (history++[[entry.1.1,entry.1.2.1]]) (degrees++[entry.1.2.2]) nextBudget
        exact congrArg (fun value : Int => entry.2*value) child
  exact all (k-j.val) j rfl history degrees budget

public theorem capacityShift (sizes : Nat → Nat) (start count : Nat) :
    standaloneValidHeaderSelfcoreRemainingQCapacity sizes (start+1) count=
      standaloneValidHeaderSelfcoreRemainingQCapacity (fun index => sizes (index+1)) start count := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    simp only [standaloneValidHeaderSelfcoreRemainingQCapacity,ih]

public theorem positiveCompositionCapacity (levels : List Nat) (positive : ∀ level∈levels,0<level) :
    standaloneValidHeaderSelfcoreRemainingQCapacity (fun index => (levels[index]?.getD 1)-1) 0 levels.length=levels.sum := by
  induction levels with
  | nil => rfl
  | cons first rest ih =>
    have firstPositive := positive first List.mem_cons_self
    have tailPositive := fun level member => positive level (List.mem_cons_of_mem _ member)
    have later := ih tailPositive
    simp only [List.length_cons,standaloneValidHeaderSelfcoreRemainingQCapacity,List.getElem?_cons_zero,Option.getD_some,
      List.sum_cons]
    rw [capacityShift,Nat.sub_add_cancel (by omega : 1≤first)]
    simpa only [List.getElem?_cons_succ] using congrArg (fun total => first+total) later

theorem standalone_valid_header_selfcore_positive_composition_caller_Q_budget
    (n k : Nat) (levels : List Nat) (size : levels.length=k+1) (total : levels.sum=n)
    (positive : ∀ level∈levels,0<level) :
    standaloneValidHeaderSelfcoreRemainingQCapacity (fun index => (levels[index]?.getD 1)-1) 1 k<n := by
  have exactCapacity := positiveCompositionCapacity levels positive
  rw [size,total,standaloneValidHeaderSelfcoreRemainingQCapacity] at exactCapacity
  simp only [Nat.zero_add] at exactCapacity
  omega

theorem standalone_valid_header_selfcore_actual_WHOLE_cold_positive_composition_raw_sum
    {Other : Type} (n k : Nat) (kPositive : 0<k) (levels : List Nat) (size : levels.length=k+1)
    (total : levels.sum=n) (positive : ∀ level∈levels,0<level) (entryMark : Bool) (initialDegree : Nat) :
    ∃ value updated, standaloneValidHeaderSelfcoreMidWholeQuery n k kPositive
      (fun index => (levels[index]?.getD 1)-1) entryMark initialDegree
      (⟨[],[],⟨[],[],[]⟩⟩ : StandaloneValidHeaderSelfcoreMidQueryState Other)=some (value,[initialDegree],updated) ∧
      value=standaloneValidHeaderSelfcorePhysicalMidRawSum k (fun index => (levels[index]?.getD 1)-1)
        entryMark ⟨1,by omega⟩ [] [initialDegree] ∧ StandaloneValidHeaderSelfcoreMidQueryModels updated ∧
      StandaloneValidHeaderSelfcoreIsZeroCacheModels updated.alphabet := by
  obtain ⟨value,updated,run,count,models,zero⟩ := standalone_valid_header_selfcore_mid_actual_WHOLE_cold_physical_sum
    (Other := Other) n k kPositive (fun index => (levels[index]?.getD 1)-1) entryMark initialDegree
  have capacity := standalone_valid_header_selfcore_positive_composition_caller_Q_budget n k levels size total positive
  have indexCount : k+1-1=k := by omega
  have budget : standaloneValidHeaderSelfcoreHistoryQMass []+
      standaloneValidHeaderSelfcoreRemainingQCapacity (fun index => (levels[index]?.getD 1)-1) 1 (k+1-1)≤n := by
    simpa only [standaloneValidHeaderSelfcoreHistoryQMass,List.map_nil,List.sum_nil,Nat.zero_add,indexCount] using Nat.le_of_lt capacity
  exact ⟨value,updated,run,count.trans (standalone_valid_header_selfcore_WHOLE_physical_mid_packed_raw_sum
    n k (fun index => (levels[index]?.getD 1)-1) entryMark ⟨1,by omega⟩ [] [initialDegree] budget),models,zero⟩

end ReducibleFlow.Formal

