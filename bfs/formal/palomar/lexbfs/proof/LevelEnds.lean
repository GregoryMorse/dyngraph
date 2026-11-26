module
public import LevelValues

@[expose] public section

/-! Canonical indexed endpoints of levels. On a nondecreasing sequence,
the number of entries at most k is the last position of level k when that
level is present. These lists are specifications, not executed scans. -/
namespace DynamicLexBFS.LevelEnds

def endpoint (labels : List Nat) (k : Nat) : Option Nat :=
  if k ∈ labels then some ((labels.filter (fun j => decide (j ≤ k))).length) else none

def height (labels : List Nat) : Nat := labels.foldl (fun _ k => k+1) 0

theorem at_empty (k : Nat) : endpoint [] k = none := by simp [endpoint]

theorem at_none (labels : List Nat) (k : Nat) : endpoint labels k = none ↔ k ∉ labels := by
  simp [endpoint]

theorem at_append (labels : List Nat) (k : Nat) (hmax : ∀ j ∈ labels, j ≤ k) (q : Nat) :
    endpoint (labels ++ [k]) q = if q = k then some (labels.length+1) else endpoint labels q := by
  by_cases hq : q = k
  · subst q
    have hf : labels.filter (fun j => decide (j ≤ k)) = labels :=
      List.filter_eq_self.mpr (fun j hj => by simpa only [decide_eq_true_eq] using hmax j hj)
    simp [endpoint,List.filter_append,hf]
  · by_cases hk : k ≤ q
    · have hn : q ∉ labels := by
        intro hm
        have hh := hmax q hm
        omega
      simp [endpoint,hn,hq]
    · simp [endpoint,List.filter_append,hk,hq]

theorem height_append (labels : List Nat) (k : Nat) : height (labels ++ [k]) = k+1 := by
  simp [height,List.foldl_append]

theorem below_cut (pre tail : List Nat) (cut k : Nat) (hk : k < cut)
    (ht : ∀ j ∈ tail, cut ≤ j) : endpoint (pre ++ tail) k = endpoint pre k := by
  have hn : k ∉ tail := by
    intro hm
    have hh := ht k hm
    omega
  have hf : tail.filter (fun j => decide (j ≤ k)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hj
    have hm := List.mem_filter.mp hj
    have hh := ht j hm.1
    have hle : j ≤ k := by simpa only [decide_eq_true_eq] using hm.2
    omega
  simp only [endpoint,List.mem_append,hn,or_false,List.filter_append,hf,List.append_nil]

theorem above_cut (pre : List Nat) (cut k : Nat) (hk : cut < k)
    (hp : ∀ j ∈ pre, j ≤ cut) : endpoint pre k = none := by
  apply (at_none pre k).mpr
  intro hm
  have hh := hp k hm
  omega

theorem at_cut (pre : List Nat) (cut : Nat) (hc : cut ∈ pre) (hp : ∀ j ∈ pre, j ≤ cut) :
    endpoint pre cut = some pre.length := by
  have hf : pre.filter (fun j => decide (j ≤ cut)) = pre :=
    List.filter_eq_self.mpr (fun j hj => by simpa only [decide_eq_true_eq] using hp j hj)
  simp only [endpoint,ite_eq_left hc,hf]

end DynamicLexBFS.LevelEnds
