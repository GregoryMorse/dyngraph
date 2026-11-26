module
public import Completion

@[expose] public section

/-! Transport actual complete recorded executions to the position-indexed
static characterization, including the exact-reach hypothesis and BFS facts.
Outside the output's index range the transported graph has no arcs. -/
namespace DynamicLexBFS.Relabel
open History Completion
variable {α : Type} [DecidableEq α]

def position (order : List α) (fallback : α) (i : Nat) := order.getD i fallback

omit [DecidableEq α] in
theorem position_eq (order : List α) (r : α) (i : Nat) (hi : i < order.length) :
    position order r i = order[i] := by
  simp [position, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

omit [DecidableEq α] in
theorem position_mem (order : List α) (r : α) (i : Nat) (hi : i < order.length) :
    position order r i ∈ order := by rw [position_eq order r i hi]; exact List.getElem_mem hi

omit [DecidableEq α] in
theorem position_exists (order : List α) (r v : α) (hv : v ∈ order) :
    ∃ i, i < order.length ∧ position order r i = v := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hv
  exact ⟨i, hi, (position_eq order r i hi).trans he⟩

def graph (E : α → α → Bool) (r : α) (order : List α) (u v : Nat) :=
  decide (u < order.length ∧ v < order.length) && E (position order r u) (position order r v)

omit [DecidableEq α] in
theorem graph_edge (E : α → α → Bool) (r : α) (order : List α) (u v : Nat)
    (hu : u < order.length) (hv : v < order.length) :
    graph E r order u v = E (position order r u) (position order r v) := by simp [graph, hu, hv]

theorem exact_reach (E : α → α → Bool) (r : α) (V order : List α)
    (ho : RootedOrder E r V order) : Reachability.ExactReach (graph E r order) order.length := by
  have hne : order ≠ [] := by intro he; have hh := ho.1; simp [he] at hh
  have hn : 0 < order.length := List.length_pos_iff.mpr hne
  have hroot : position order r 0 = r := by
    simpa [position, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?] using congrArg (fun z => z.getD r) ho.1
  have lift : ∀ v, Completion.Reachable E r v →
      ∃ i, i < order.length ∧ position order r i = v ∧ Reachability.Reachable (graph E r order) i := by
    intro v hv
    induction hv with
    | root => exact ⟨0, hn, hroot, .root⟩
    | @step u v hu he ih =>
      obtain ⟨i, hi, hip, hir⟩ := ih
      obtain ⟨j, hj, hjp⟩ := position_exists order r v ((ho.2.2.1 v).mp (.step hu he))
      refine ⟨j, hj, hjp, .step hir ?_⟩
      rw [graph_edge E r order i j hi hj, hip, hjp]
      exact he
  intro i
  constructor
  · intro hi
    induction hi with
    | root => exact hn
    | step _ he _ => simp only [graph, Bool.and_eq_true, decide_eq_true_eq] at he; exact he.1.2
  · intro hi
    obtain ⟨j, hj, hjp, hjr⟩ := lift _ ((ho.2.2.1 _).mpr (position_mem order r i hi))
    have he : j = i := (List.Nodup.getD_inj hj hi ho.2.1).mp hjp
    exact he ▸ hjr

omit [DecidableEq α] in
theorem map_range_take (order : List α) (r : α) (b : Nat) (hb : b ≤ order.length) :
    (List.range b).map (position order r) = order.take b := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hb]
  · intro i hi hi'
    have hib : i < b := by simpa using hi
    simp only [List.getElem_map, List.getElem_range]
    rw [position_eq order r i (by omega), List.getElem_take]

omit [DecidableEq α] in
theorem better_map (E : α → α → Bool) (f : Nat → α) (ps : List Nat) (u v : Nat) :
    Partition.better (fun a b => E (f a) (f b)) ps u v =
      Partition.better E (ps.map f) (f u) (f v) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [Partition.better, List.map_cons, ih]

theorem better_congr (E F : Nat → Nat → Bool) (ps : List Nat) (u v : Nat)
    (he : ∀ p ∈ ps, E p u = F p u ∧ E p v = F p v) :
    Partition.better E ps u v = Partition.better F ps u v := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := he p (by simp)
    simp only [Partition.better, hp.1, hp.2, ih (fun q hq => he q (by simp [hq]))]

omit [DecidableEq α] in
theorem better_positions (E : α → α → Bool) (r : α) (order : List α) (b a v : Nat)
    (hb : b ≤ order.length) (ha : a < order.length) (hv : v < order.length) :
    Order.better b (fun c => graph E r order c a) (fun c => graph E r order c v) =
      Partition.better E (order.take b) (position order r a) (position order r v) := by
  have hr := Partition.better_range' (graph E r order) b 0 a v
  simp only [← List.range_eq_range', Nat.zero_add] at hr
  rw [← hr]
  rw [better_congr (graph E r order) (fun u v => E (position order r u) (position order r v))
    (List.range b) a v (by
      intro p hp
      have hp' : p < order.length := Nat.lt_of_lt_of_le (List.mem_range.mp hp) hb
      exact ⟨graph_edge E r order p a hp' ha, graph_edge E r order p v hp' hv⟩)]
  rw [better_map, map_range_take order r b hb]

omit [DecidableEq α] in
theorem position_not_in_take (order : List α) (r : α) (a b : Nat)
    (hn : order.Nodup) (ha : a < order.length) (hba : b ≤ a) :
    position order r a ∉ order.take b := by
  intro hm
  obtain ⟨j, hj, hje⟩ := List.mem_take_iff_getElem.mp hm
  rw [position_eq order r a ha] at hje
  have he : j = a := (List.Nodup.getElem_inj hn).mp hje
  omega

/-- The static characterization is applied to the order produced by the
generic recorded replay. This joins the previously separate developments. -/
theorem rooted_order_labels (E : α → α → Bool) (r : α) (V order : List α)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V order) :
    Order.LabelValid (graph E r order) order.length := by
  have hne : order ≠ [] := by intro he; have hh := ho.1; simp [he] at hh
  have hwhole := ready_prefix E r V order hr hn hne ho.2.2.2
  intro b a hba han
  by_cases hb0 : b = 0
  · subst b; rfl
  have hbn : b < order.length := by omega
  have hpne : order.take b ≠ [] := by
    intro he
    have hh := congrArg List.length he
    simp only [List.length_take, List.length_nil] at hh
    omega
  have hv := (valid_append E r [] (order.take b) (order.drop b) 1 _).mp
    (by simpa only [List.take_append_drop] using ho.2.2.2)
  have hready := ready_prefix E r V (order.take b) hr hn hpne hv.1
  have hf : Partition.Front (position order r b)
      (fringe (run E 1 (order.take b) (Size.initial r V))) := by
    have hv' := hv.2
    rw [List.drop_eq_getElem_cons hbn] at hv'
    rw [position_eq order r b hbn]
    exact hv'.1
  have hm := (ready_front E r V (order.take b) _ hready _).mp hf
  rw [better_positions E r order b a b (by omega) han hbn]
  exact hm.2 _ ((mem_remaining V _ _).mpr
    ⟨hwhole.subset (position_mem order r a han), position_not_in_take order r a b ho.2.1 han (by omega)⟩)

theorem rooted_order_characterization (E : α → α → Bool) (r : α) (V order : List α)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V order) :
    Reachability.ExactReach (graph E r order) order.length ∧
    Reachability.RootedReplay (graph E r order) order.length ∧
    Order.FourPoint (graph E r order) order.length := by
  have he := exact_reach E r V order ho
  have hf := (Order.label_valid_iff_four_point _ _).mp (rooted_order_labels E r V order hr hn ho)
  exact ⟨he, (Reachability.rooted_replay_iff_four_point _ _ he).mpr hf, hf⟩

theorem rooted_order_bfs (E : α → α → Bool) (r : α) (V order : List α)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V order) :
    ∃ p level, Reachability.Earliest (graph E r order) order.length p ∧
      Reachability.LevelRecurrence order.length p level ∧
      (∀ b a, b ≤ a → a < order.length → level b ≤ level a) ∧
      (∀ v, v < order.length → Reachability.Walk (graph E r order) v (level v) ∧
        ∀ k, Reachability.Walk (graph E r order) v k → level v ≤ k) :=
  Reachability.bfs_structure_exists _ _ (exact_reach E r V order ho)
    (rooted_order_labels E r V order hr hn ho)

end DynamicLexBFS.Relabel
