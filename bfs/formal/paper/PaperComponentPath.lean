module
public import ComponentOrders

@[expose] public section

/-! S02.interfaces / LEX:extra:component_updates. A real obstruction to
charging whole-component rebuilding to the rooted suffix. This concerns
the explicitly proposed from-scratch rebuilding, not a problem lower bound. -/
namespace DynamicLexBFS.PaperComponentPath
open History Completion

def chain : Nat → Nat → List Nat
  | _,0 => []
  | start,count+1 => start :: chain (start+1) count

theorem chain_length (start count : Nat) : (chain start count).length = count := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih => simp only [chain,List.length_cons,ih]

theorem chain_mem (start count v : Nat) : v ∈ chain start count ↔ start ≤ v ∧ v < start+count := by
  induction count generalizing start with
  | zero =>
    constructor
    · intro hv; cases hv
    · rintro ⟨hlo,hhi⟩; omega
  | succ count ih => simp only [chain,List.mem_cons,ih]; omega

theorem chain_unique (start count : Nat) : (chain start count).Nodup := by
  induction count generalizing start with
  | zero => exact List.nodup_nil
  | succ count ih =>
    apply List.nodup_cons.mpr
    exact ⟨by rw [chain_mem]; omega,ih (start+1)⟩

theorem chain_append (start a b : Nat) : chain start (a+b) = chain start a ++ chain (start+a) b := by
  induction a generalizing start with
  | zero => simp only [chain,List.nil_append,Nat.add_zero,Nat.zero_add]
  | succ a ih =>
    have he : (start+1)+a = start+(a+1) := by omega
    simpa only [Nat.succ_add,chain,List.cons_append,he] using congrArg (List.cons start) (ih (start+1))

theorem chain_snoc (n : Nat) : chain 0 (n+1) = chain 0 n ++ [n] := by
  simpa only [chain,Nat.zero_add] using chain_append 0 n 1

def path (N u v : Nat) : Bool := decide (u < N ∧ v < N ∧ (u+1=v ∨ v+1=u))

theorem path_closed (N : Nat) : Closed (path N) (chain 0 N) := by
  intro u _ v he
  have hv : v < N := ((of_decide_eq_true he).2.1)
  exact (chain_mem 0 N v).mpr ⟨Nat.zero_le _,by omega⟩

theorem path_labels (N start count : Nat) (hs : start+count=N) :
    ClassicalLabels.Labels (path N) (chain 0 start) (chain start count) := by
  induction count generalizing start with
  | zero => trivial
  | succ count ih =>
    constructor
    · intro w hw
      by_cases he : w = start
      · subst w
        exact Partition.better_self _ _ _
      · apply ClassicalLabels.better_zero_left
        intro p hp
        have hp' := (chain_mem 0 start p).mp hp
        have hw' := (chain_mem start (count+1) w).mp hw
        have hz : ¬(p < N ∧ w < N ∧ (p+1=w ∨ w+1=p)) := by omega
        simp [path,hz]
    · rw [← chain_snoc]
      exact ih (start+1) (by omega)

theorem path_reaches (N v : Nat) (hv : v < N) : Reachable (path N) 0 v := by
  induction v with
  | zero => exact Reach.root
  | succ v ih =>
    apply Reach.step (ih (by omega))
    simp [path]
    omega

theorem rooted_path (N : Nat) (hN : 0 < N) : RootedOrder (path N) 0 (chain 0 N) (chain 0 N) := by
  apply RootedLabels.rooted_of_labels
  · cases N with
    | zero => omega
    | succ n => rfl
  · exact chain_unique 0 N
  · intro v
    constructor
    · intro hv
      exact reachable_in (path N) 0 _ (path_closed N) ((chain_mem 0 N 0).mpr ⟨Nat.zero_le _,by omega⟩) v hv
    · intro hv
      exact path_reaches N v (by have h := (chain_mem 0 N v).mp hv; omega)
  · exact path_labels N 0 N (by omega)

theorem remaining_suffix (n : Nat) : remaining (chain 0 (n+2)) (chain 0 n ++ [n]) = [n+1] := by
  rw [← chain_snoc n,chain_snoc (n+1)]
  unfold remaining
  rw [List.filter_append]
  have hz : (chain 0 (n+1)).filter (fun v => !(chain 0 (n+1)).contains v) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨hm,hn⟩ := List.mem_filter.mp hv
    have hnot : v ∉ chain 0 (n+1) := by simpa using hn
    exact hnot hm
  have hn : n+1 ∉ chain 0 (n+1) := by rw [chain_mem]; omega
  rw [hz]
  simp [hn]

theorem last_successors (n w : Nat) :
    Dynamic.update false (path (n+2)) n (n+1) (n+1) w = true ↔ w = n := by
  have hn : n+1 ≠ n := by omega
  simp only [Dynamic.update,ite_eq_right hn,path,decide_eq_true_eq]
  omega

theorem last_predecessors (n w : Nat) :
    Dynamic.update false (path (n+2)) n (n+1) w (n+1) = false := by
  by_cases hw : w = n
  · subst w
    simp only [Dynamic.update,ite_true,Dynamic.changed]
  · have hz : ¬(w < n+2 ∧ n+1 < n+2 ∧ (w+1=n+1 ∨ n+1+1=w)) := by omega
    simp [Dynamic.update,hw,path] <;> omega

theorem boolean_ext (a b : Bool) (h : a=true ↔ b=true) : a=b := by
  cases a <;> cases b <;> simp_all

theorem path_symmetric (N : Nat) : ComponentCut.Symmetric (path N) := by
  intro u v
  apply boolean_ext
  simp only [path,decide_eq_true_eq]
  omega

theorem first_root_closed (n : Nat) :
    Closed (Dynamic.update false (path (n+2)) n (n+1)) (chain 0 (n+1)) := by
  intro u hu v huv
  have hub := (chain_mem 0 (n+1) u).mp hu
  by_cases hux : u=n
  · subst u
    by_cases hv : v=n+1
    · subst v
      simp only [Dynamic.update,ite_true,Dynamic.changed] at huv
      cases huv
    · have hpath : path (n+2) n v=true := by
        simpa only [Dynamic.update,ite_true,Dynamic.changed,ite_eq_right hv] using huv
      have hp := of_decide_eq_true hpath
      exact (chain_mem 0 (n+1) v).mpr ⟨Nat.zero_le _,by omega⟩
  · have hpath : path (n+2) u v=true := by simpa only [Dynamic.update,ite_eq_right hux] using huv
    have hp := of_decide_eq_true hpath
    exact (chain_mem 0 (n+1) v).mpr ⟨Nat.zero_le _,by omega⟩

theorem last_unreachable (n : Nat) :
    ¬Reachable (Dynamic.update false (path (n+2)) n (n+1)) 0 (n+1) := by
  intro hreach
  have hm := reachable_in _ 0 _ (first_root_closed n) ((chain_mem 0 (n+1) 0).mpr ⟨Nat.zero_le _,by omega⟩) _ hreach
  have hb := (chain_mem 0 (n+1) (n+1)).mp hm
  omega

theorem two_arc_delete (n : Nat) :
    Dynamic.update false (Dynamic.update false (path (n+2)) n (n+1)) (n+1) n = path (n+1) := by
  funext u v
  apply boolean_ext
  by_cases hu : u=n+1 <;> by_cases hv : v=n <;> by_cases hx : u=n <;> by_cases hy : v=n+1
  all_goals first | omega | (simp_all [Dynamic.update,Dynamic.changed,path] <;> omega)

/-- The first directed update has one remaining vertex, whose actual outgoing
row is [n] and whose actual incoming row is empty, by the two row laws above. -/
def suffixMeasure (n : Nat) := (remaining (chain 0 (n+2)) (chain 0 n ++ [n])).length+([n] : List Nat).length

theorem suffix_measure (n : Nat) : suffixMeasure n = 2 := by simp only [suffixMeasure,remaining_suffix,List.length_cons,List.length_nil]

theorem rebuilt_component (n : Nat) : RootedOrder
    (Dynamic.update false (Dynamic.update false (path (n+2)) n (n+1)) (n+1) n)
    0 (chain 0 (n+1)) (chain 0 (n+1)) := by
  rw [two_arc_delete]
  exact rooted_path (n+1) (by omega)

theorem no_uniform_rebuild_bound : ¬∃ C : Nat, ∀ n,
    (chain 0 (n+1)).length ≤ C*suffixMeasure n := by
  rintro ⟨C,hC⟩
  have h := hC (2*C+1)
  rw [chain_length,suffix_measure] at h
  omega

end DynamicLexBFS.PaperComponentPath
