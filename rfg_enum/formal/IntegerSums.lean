module
public import MomentEndpoints

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

def IntPrefixSum (n : Nat) (weight : Nat → Int) : Int :=
  ((finListing n).elements.map (fun i => weight i.val)).sum

theorem sum_map_zero_integer (labels : List A) : (labels.map (fun _ => (0 : Int))).sum = 0 := by
  induction labels with
  | nil => rfl
  | cons _ labels ih => simp only [List.map_cons, List.sum_cons, ih, Int.zero_add]

theorem sum_map_add_integer (labels : List A) (first second : A → Int) :
    (labels.map (fun a => first a + second a)).sum =
      (labels.map first).sum + (labels.map second).sum := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum_map_neg_integer (labels : List A) (weight : A → Int) :
    (labels.map (fun a => -weight a)).sum = -(labels.map weight).sum := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem sum_map_mul_left_integer (labels : List A) (c : Int) (weight : A → Int) :
    (labels.map (fun a => c * weight a)).sum = c * (labels.map weight).sum := by
  induction labels with
  | nil => simp
  | cons a labels ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem sum_map_mul_right_integer (labels : List A) (c : Int) (weight : A → Int) :
    (labels.map (fun a => weight a * c)).sum = (labels.map weight).sum * c := by
  induction labels with
  | nil => simp
  | cons a labels ih => simp only [List.map_cons, List.sum_cons, ih, Int.add_mul]

theorem sum_map_exchange_integer (first : List A) (second : List B) (weight : A → B → Int) :
    (first.map (fun a => (second.map (weight a)).sum)).sum =
      (second.map (fun b => (first.map (fun a => weight a b)).sum)).sum := by
  induction first with
  | nil => simp only [List.map_nil, List.sum_nil, sum_map_zero_integer]
  | cons a first ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [sum_map_add_integer, ih]

theorem sum_map_nat_cast (labels : List A) (weight : A → Nat) :
    (labels.map (fun a => (weight a : Int))).sum = ((labels.map weight).sum : Int) := by
  induction labels with
  | nil => rfl
  | cons a labels ih => simp only [List.map_cons, List.sum_cons, ih, Int.natCast_add]

theorem int_prefix_sum_zero (weight : Nat → Int) : IntPrefixSum 0 weight = 0 := rfl

theorem int_prefix_sum_succ (n : Nat) (weight : Nat → Int) :
    IntPrefixSum (n + 1) weight = IntPrefixSum n weight + weight n := by
  unfold IntPrefixSum
  change ((List.finRange (n + 1)).map (fun i => weight i.val)).sum = _
  rw [List.finRange_succ_last]
  simp only [List.map_append, List.sum_append, List.map_map, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Int.add_zero]
  rfl

theorem int_prefix_sum_head (n : Nat) (weight : Nat → Int) :
    IntPrefixSum (n + 1) weight = weight 0 + IntPrefixSum n (fun i => weight (i + 1)) := by
  unfold IntPrefixSum
  change ((List.finRange (n + 1)).map (fun i => weight i.val)).sum = _
  rw [List.finRange_succ]
  simp only [List.map_cons, List.sum_cons, List.map_map]
  rfl

theorem int_prefix_sum_add (n : Nat) (first second : Nat → Int) :
    IntPrefixSum n (fun i => first i + second i) = IntPrefixSum n first + IntPrefixSum n second :=
  sum_map_add_integer _ _ _

theorem int_prefix_sum_neg (n : Nat) (weight : Nat → Int) :
    IntPrefixSum n (fun i => -weight i) = -IntPrefixSum n weight :=
  sum_map_neg_integer _ _

theorem int_prefix_sum_mul_left (n : Nat) (c : Int) (weight : Nat → Int) :
    IntPrefixSum n (fun i => c * weight i) = c * IntPrefixSum n weight :=
  sum_map_mul_left_integer _ _ _

theorem int_prefix_sum_mul_right (n : Nat) (c : Int) (weight : Nat → Int) :
    IntPrefixSum n (fun i => weight i * c) = IntPrefixSum n weight * c :=
  sum_map_mul_right_integer _ _ _

theorem int_prefix_sum_truncate (weight : Nat → Int) (m n : Nat) (bounded : m ≤ n)
    (zeroTail : ∀ i, m ≤ i → i < n → weight i = 0) :
    IntPrefixSum n weight = IntPrefixSum m weight := by
  induction n generalizing m with
  | zero =>
    have same : m = 0 := by omega
    subst m
    rfl
  | succ n ih =>
    by_cases same : m = n + 1
    · rw [same]
    · have before : m ≤ n := by omega
      rw [int_prefix_sum_succ, zeroTail n before (by omega), Int.add_zero]
      exact ih m before (fun i lower upper => zeroTail i lower (by omega))

theorem int_prefix_sum_exchange (m n : Nat) (weight : Nat → Nat → Int) :
    IntPrefixSum m (fun i => IntPrefixSum n (weight i)) =
      IntPrefixSum n (fun j => IntPrefixSum m (fun i => weight i j)) :=
  sum_map_exchange_integer _ _ _

theorem int_prefix_sum_congr (n : Nat) (first second : Nat → Int)
    (same : ∀ i, i < n → first i = second i) : IntPrefixSum n first = IntPrefixSum n second :=
  congrArg List.sum (List.map_congr_left (fun i _ => same i.val i.isLt))

theorem sum_map_single_integer [DecidableEq A] {labels : List A} (nodup : labels.Nodup)
    (a : A) (member : a ∈ labels) (weight : Int) :
    (labels.map (fun b => if b = a then weight else 0)).sum = weight := by
  induction labels with
  | nil => cases member
  | cons b labels ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    by_cases same : b = a
    · subst b
      have allZero : (labels.map (fun b => if b = a then weight else 0)) = labels.map (fun _ => 0) := by
        apply List.map_congr_left
        intro b hb
        have different : b ≠ a := fun same => fresh (same ▸ hb)
        rw [if_neg different]
      simp only [List.map_cons, List.sum_cons, allZero, sum_map_zero_integer]
      simp
    · have remains : a ∈ labels := (List.mem_cons.mp member).resolve_left (Ne.symm same)
      simp only [List.map_cons, List.sum_cons, if_neg same, Int.zero_add]
      exact ih tail remains

theorem int_prefix_sum_single (n j : Nat) (bounded : j < n) (weight : Nat → Int) :
    IntPrefixSum n (fun i => if i = j then weight i else 0) = weight j := by
  let index : Fin n := ⟨j, bounded⟩
  have mask : (fun i : Fin n => if i.val = j then weight i.val else 0) =
      (fun i => if i = index then weight j else 0) := by
    funext i
    by_cases same : i = index
    · subst i
      simp [index]
    · have different : i.val ≠ j := fun equal => same (Fin.ext equal)
      rw [if_neg different, if_neg same]
  unfold IntPrefixSum
  rw [mask]
  exact sum_map_single_integer (finListing n).nodup index ((finListing n).complete index) (weight j)

theorem int_prefix_sum_split (m n : Nat) (weight : Nat → Int) :
    IntPrefixSum (m + n) weight = IntPrefixSum m weight + IntPrefixSum n (fun i => weight (m + i)) := by
  induction n with
  | zero => simp only [Nat.add_zero, int_prefix_sum_zero, Int.add_zero]
  | succ n ih =>
    rw [Nat.add_succ, int_prefix_sum_succ, ih, int_prefix_sum_succ]
    omega

end ReducibleFlow.Formal

