module
public import PaperCertificatePeakModel

@[expose] public section

/-! D4: finite counts of every present certificate record, including
temporarily detached records. Enumeration limits are not dense arrays. -/
namespace DynamicLexBFS.PaperCertificatePeakBasic
open History CertificateHeap PaperCertificatePeakProgram

structure Growth (before after : Snapshot) : Prop where
  limit : before.limit≤after.limit
  bounded : bounded after
  support : subset before after

def Below (points : List Snapshot) (upper : Snapshot) : Prop :=
  ∀ point,point∈points → bounded point ∧ point.limit≤upper.limit ∧ subset point upper

theorem subset_refl (state : Snapshot) : subset state state := fun _ h => h
theorem subset_trans (a b c : Snapshot) (ab : subset a b) (bc : subset b c) : subset a c := fun i h => bc i (ab i h)

theorem bounded_weaken (heap : Heap Nat) (a b : Nat) (bound : bounded ⟨heap,a⟩) (le : a≤b) : bounded ⟨heap,b⟩ := by
  intro i hi
  change b≤i at hi
  exact bound i (by change a≤i;omega)

theorem bounded_subset (a b : Snapshot) (same : a.limit=b.limit) (sub : subset a b) (bound : bounded b) : bounded a := by
  intro i hi
  have empty:=bound i (by rw [←same];exact hi)
  cases found : a.heap i with
  | none => rfl
  | some node =>
    have hit:=sub i (by simp [found])
    rw [empty] at hit
    cases hit

theorem count_mono (a b : Snapshot) (limit : a.limit≤b.limit) (sub : subset a b) : nodes a≤nodes b := by
  have unique : ((List.range a.limit).filter (fun i => (a.heap i).isSome)).Nodup:=(List.nodup_range).filter _
  apply unique.length_le_of_subset
  intro i member
  have hit:=List.mem_filter.mp member
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hit.1) limit),sub i hit.2⟩

theorem growth_refl (state : Snapshot) (bound : bounded state) : Growth state state := ⟨Nat.le_refl _,bound,subset_refl _⟩
theorem growth_trans (a b c : Snapshot) (ab : Growth a b) (bc : Growth b c) : Growth a c :=
  ⟨Nat.le_trans ab.limit bc.limit,bc.bounded,subset_trans a b c ab.support bc.support⟩

theorem below_single (state : Snapshot) (bound : bounded state) : Below [state] state := by
  intro point member
  have same:=List.mem_singleton.mp member
  subst point
  exact ⟨bound,Nat.le_refl _,subset_refl _⟩

theorem below_append (xs ys : List Snapshot) (upper : Snapshot) (left : Below xs upper) (right : Below ys upper) :
    Below (xs++ys) upper := by
  intro point member
  rcases List.mem_append.mp member with h | h
  · exact left point h
  · exact right point h

theorem below_extend (points : List Snapshot) (a b : Snapshot) (old : Below points a) (step : Growth a b) : Below points b := by
  intro point member
  obtain ⟨bound,limit,sub⟩:=old point member
  exact ⟨bound,Nat.le_trans limit step.limit,subset_trans point a b sub step.support⟩

theorem present_before (state : CertificateRecord.State Nat) (bound : CertificateRecord.StoreBound state)
    (i : Nat) (present : (state.heap i).isSome=true) : i<state.next := by
  by_cases h : i<state.next
  · exact h
  · have empty:=bound i (by omega)
    rw [empty] at present
    cases present

theorem some_write_support (heap : Heap Nat) (key : Nat) (node : Node Nat) (i : Nat)
    (present : (heap i).isSome=true) : (write heap key (some node) i).isSome=true := by
  by_cases same : i=key <;> simp [write,same,present]

theorem some_write_bound (heap : Heap Nat) (limit key : Nat) (node : Node Nat)
    (bound : bounded ⟨heap,limit⟩) (inside : key<limit) : bounded ⟨write heap key (some node),limit⟩ := by
  intro i hi
  change limit≤i at hi
  have different : i≠key:=by omega
  change write heap key (some node) i=none
  rw [write,ite_eq_right different]
  exact bound i hi

theorem erase_support (heap : Heap Nat) (key : Nat) : subset ⟨write heap key none,0⟩ ⟨heap,0⟩ := by
  intro i hit
  by_cases same : i=key
  · simp [write,same] at hit
  · simpa only [write,ite_eq_right same] using hit

end DynamicLexBFS.PaperCertificatePeakBasic
