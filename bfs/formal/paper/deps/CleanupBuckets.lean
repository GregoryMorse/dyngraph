module
public import RankStore

@[expose] public section

/-! Direct-address cleanup buckets: fill from optional old-position keys,
then read the finite bucket range in descending order. These procedures
use indexed reads and writes; their list specifications are proof views. -/
namespace DynamicLexBFS.CleanupBuckets
variable {α : Type}

def fill (key : α → Option Nat) : List α → RankStore.Store α → RankStore.Store α × Nat
  | [], state => (state,0)
  | v :: vs, state =>
    match key v with
    | none =>
      let rest := fill key vs state
      (rest.1,rest.2+2)
    | some i =>
      let rest := fill key vs (RankStore.put state i (some v))
      (rest.1,rest.2+4)

theorem fill_charge (key : α → Option Nat) (xs : List α) (state : RankStore.Store α) :
    (fill key xs state).2 ≤ 4*xs.length := by
  induction xs generalizing state with
  | nil => simp [fill]
  | cons v vs ih =>
    cases hk : key v with
    | none =>
      have hh := ih state
      simp only [fill,hk,List.length_cons]
      omega
    | some i =>
      have hh := ih (RankStore.put state i (some v))
      simp only [fill,hk,List.length_cons]
      omega

theorem fill_frame (key : α → Option Nat) (xs : List α) (state : RankStore.Store α)
    (i : Nat) (hn : ∀ v ∈ xs, key v ≠ some i) : (fill key xs state).1 i = state i := by
  induction xs generalizing state with
  | nil => rfl
  | cons v vs ih =>
    have ht : ∀ w ∈ vs, key w ≠ some i := fun w hw => hn w (List.mem_cons_of_mem v hw)
    cases hk : key v with
    | none => simpa only [fill,hk] using ih state ht
    | some j =>
      have hij : i ≠ j := by
        intro he
        exact hn v (by simp) (he ▸ hk)
      simpa only [fill,hk,RankStore.put,ite_eq_right hij] using ih (RankStore.put state j (some v)) ht

theorem fill_constant (key : α → Option Nat) (xs : List α) (state : RankStore.Store α)
    (i : Nat) (v : α) (hs : state i = some v)
    (hu : ∀ w ∈ xs, key w = some i → w = v) : (fill key xs state).1 i = some v := by
  induction xs generalizing state with
  | nil => exact hs
  | cons w ws ih =>
    have ht : ∀ z ∈ ws, key z = some i → z = v := fun z hz => hu z (List.mem_cons_of_mem w hz)
    cases hk : key w with
    | none => simpa only [fill,hk] using ih state hs ht
    | some j =>
      have hnew : RankStore.put state j (some w) i = some v := by
        by_cases hij : i = j
        · have hw : w = v := hu w (by simp) (hij ▸ hk)
          simp [RankStore.put,hij,hw]
        · simpa only [RankStore.put,ite_eq_right hij] using hs
      simpa only [fill,hk] using ih (RankStore.put state j (some w)) hnew ht

theorem fill_at (key : α → Option Nat) (xs : List α) (state : RankStore.Store α)
    (i : Nat) (v : α) (hv : v ∈ xs) (hk : key v = some i)
    (hu : ∀ w ∈ xs, key w = some i → w = v) : (fill key xs state).1 i = some v := by
  induction xs generalizing state with
  | nil => cases hv
  | cons w ws ih =>
    have ht : ∀ z ∈ ws, key z = some i → z = v := fun z hz => hu z (List.mem_cons_of_mem w hz)
    rcases List.mem_cons.mp hv with he | hv
    · subst w
      simpa only [fill,hk] using
        fill_constant key ws (RankStore.put state i (some v)) i v (by simp [RankStore.put]) ht
    · cases hw : key w with
      | none => simpa only [fill,hw] using ih state hv ht
      | some j => simpa only [fill,hw] using ih (RankStore.put state j (some w)) hv ht

theorem fill_origin (key : α → Option Nat) (xs : List α) (state : RankStore.Store α)
    (i : Nat) (v : α) (hv : (fill key xs state).1 i = some v) :
    (v ∈ xs ∧ key v = some i) ∨ state i = some v := by
  induction xs generalizing state with
  | nil => exact Or.inr hv
  | cons w ws ih =>
    cases hk : key w with
    | none =>
      have hh := ih state (by simpa only [fill,hk] using hv)
      rcases hh with hh | hh
      · exact Or.inl ⟨List.mem_cons_of_mem w hh.1,hh.2⟩
      · exact Or.inr hh
    | some j =>
      have hh := ih (RankStore.put state j (some w)) (by simpa only [fill,hk] using hv)
      rcases hh with hh | hh
      · exact Or.inl ⟨List.mem_cons_of_mem w hh.1,hh.2⟩
      · by_cases hij : i = j
        · have hw : w = v := Option.some.inj (by simpa only [RankStore.put,ite_eq_left hij] using hh)
          subst w
          exact Or.inl ⟨by simp,hij ▸ hk⟩
        · exact Or.inr (by simpa only [RankStore.put,ite_eq_right hij] using hh)

def UniqueKeys (key : α → Option Nat) (xs : List α) : Prop :=
  ∀ v ∈ xs, ∀ w ∈ xs, ∀ i, key v = some i → key w = some i → v = w

theorem fill_lookup (key : α → Option Nat) (xs : List α) (hu : UniqueKeys key xs)
    (i : Nat) (v : α) :
    (fill key xs (fun _ => none)).1 i = some v ↔ v ∈ xs ∧ key v = some i := by
  constructor
  · intro h
    rcases fill_origin key xs (fun _ => none) i v h with hh | hh
    · exact hh
    · cases hh
  · rintro ⟨hv,hk⟩
    exact fill_at key xs (fun _ => none) i v hv hk (fun w hw he => hu w hw v hv i he hk)

def collect (state : RankStore.Store α) : Nat → List α × Nat
  | 0 => ([],0)
  | n+1 =>
    match state n with
    | none =>
      let rest := collect state n
      (rest.1,rest.2+2)
    | some v =>
      let rest := collect state n
      (v :: rest.1,rest.2+3)

theorem collect_spec (state : RankStore.Store α) (n : Nat) :
    (collect state n).1 = (List.range n).reverse.filterMap state := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases hs : state n <;> simp [collect,hs,List.range_succ,List.reverse_append,ih]

theorem collect_charge (state : RankStore.Store α) (n : Nat) : (collect state n).2 ≤ 3*n := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    cases hs : state n <;> simp only [collect,hs] <;> omega

theorem clear_empty (n : Nat) :
    (RankStore.clearFrom (fun _ => none : RankStore.Store α) 0 n).1 = fun _ => none := by
  funext i
  rw [RankStore.clear_value]
  split <;> rfl

def build (key : α → Option Nat) (xs : List α) (n : Nat) : List α × Nat :=
  let empty := RankStore.clearFrom (fun _ => none) 0 n
  let filled := fill key xs empty.1
  let result := collect filled.1 n
  (result.1,empty.2+filled.2+result.2+3)

theorem build_spec_cost (key : α → Option Nat) (xs : List α) (n : Nat) :
    (build key xs n).1 = (List.range n).reverse.filterMap (fill key xs (fun _ => none)).1 ∧
      (build key xs n).2 ≤ 5*n+4*xs.length+3 := by
  have hf := fill_charge key xs (fun _ => none)
  have hc := collect_charge (fill key xs (fun _ => none)).1 n
  simp only [build,clear_empty,RankStore.clear_charge]
  exact ⟨collect_spec _ n,by omega⟩

end DynamicLexBFS.CleanupBuckets
