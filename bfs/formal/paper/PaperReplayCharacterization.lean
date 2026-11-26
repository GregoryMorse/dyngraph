module
public import Relabel
public import RootedLabels

@[expose] public section

/-! LEX:thm:replay. Transport the four-point condition on the output
positions back to the actual published replay, including an unreached
residue in the registered universe. -/
namespace DynamicLexBFS.PaperReplayCharacterization
open Completion Relabel History

variable {α : Type} [DecidableEq α]

private theorem maxima (E : α → α → Bool) (r : α) (V order : List α)
    (reachable : ∀ v, Reachable E r v ↔ v ∈ order)
    (four : Order.FourPoint (graph E r order) order.length)
    (b : Nat) (hb : b < order.length) (w : α) (hw : w ∈ remaining V (order.take b)) :
    Partition.better E (order.take b) w (position order r b) = false := by
  by_cases present : w ∈ order
  · obtain ⟨a,ha,atA⟩ := position_exists order r w present
    have removed : w ∉ order.take b := ((mem_remaining V _ w).mp hw).2
    have later : b ≤ a := by
      by_cases later : b ≤ a
      · exact later
      exfalso
      apply removed
      apply List.mem_take_iff_getElem.mpr
      exact ⟨a,by omega,(position_eq order r a ha).symm.trans atA⟩
    by_cases same : a = b
    · subst a
      rw [← atA]
      exact Partition.better_self _ _ _
    · have label := (Order.label_valid_iff_four_point _ _).mpr four b a (by omega) ha
      rw [better_positions E r order b a b (by omega) ha hb, atA] at label
      exact label
  · apply ClassicalLabels.better_zero_left
    intro p hp
    cases edge : E p w with
    | false => rfl
    | true =>
      exact False.elim (present ((reachable w).mp (.step
        ((reachable p).mpr (List.mem_of_mem_take hp)) edge)))

private theorem valid_tail (E : α → α → Bool) (r : α) (V order : List α)
    (closed : Closed E V) (unique : order.Nodup)
    (reachable : ∀ v, Reachable E r v ↔ v ∈ order)
    (four : Order.FourPoint (graph E r order) order.length)
    (seen todo : List α) (split : seen ++ todo = order)
    (time : Nat) (tree : Tree α) (ready : Ready E r V seen tree) :
    Execution.Valid E r seen time todo tree := by
  induction todo generalizing seen time tree with
  | nil => exact True.intro
  | cons v rest ih =>
    have root := ready.subset ready.root_seen
    have reaches : Reachable E r v := (reachable v).mpr (by rw [← split]; simp)
    have hseen : v ∉ seen := by
      have h := List.nodup_append.mp (show (seen ++ v :: rest).Nodup by rw [split]; exact unique)
      intro member
      exact h.2.2 v member v (by simp) rfl
    have hbin : v ∈ remaining V seen := (mem_remaining V seen v).mpr
      ⟨reachable_in E r V closed root v reaches,hseen⟩
    let b := seen.length
    have inside : b < order.length := by rw [← split]; simp [b]
    have take : order.take b = seen := by rw [← split]; simp [b]
    have atB : position order r b = v := by
      rw [position_eq order r b inside]
      subst order
      simp [b,List.getElem_append_right]
    have greatest (w : α) (hw : w ∈ remaining V seen) :
        Partition.better E seen w v = false := by
      have h := maxima E r V order reachable four b inside w (by rw [take]; exact hw)
      rw [take,atB] at h
      exact h
    have front := (ready_front E r V seen tree ready v).mpr ⟨hbin,greatest⟩
    have active : Execution.Reached E r seen v := by
      by_cases active : Execution.Reached E r seen v
      · exact active
      exfalso
      obtain ⟨p,w,hp,hw,hreach,edge⟩ :=
        path_crosses_seen E r seen ready.root_seen v reaches hseen
      have stays := reachable_in E r V closed root w hreach
      have zero : ∀ c ∈ seen, E c v = false := by
        intro c hc
        cases edge' : E c v with
        | false => rfl
        | true => exact False.elim (active (Or.inr ⟨c,hc,edge'⟩))
      have bigger := better_than_zero E seen w v zero ⟨p,hp,edge⟩
      rw [greatest w ((mem_remaining V seen w).mpr ⟨stays,hw⟩)] at bigger
      contradiction
    refine ⟨front,active,?_⟩
    apply ih (seen ++ [v]) (by simpa [List.append_assoc] using split)
    exact ready_step E r V seen tree ready v time front active

theorem rooted_replay_iff_four_point (E : α → α → Bool) (r : α) (V order : List α)
    (hr : r ∈ V) (vertices : V.Nodup) (closed : Closed E V)
    (head : order.head? = some r) (unique : order.Nodup)
    (reachable : ∀ v, Reachable E r v ↔ v ∈ order) :
    RootedOrder E r V order ↔ Order.FourPoint (graph E r order) order.length := by
  constructor
  · intro rooted
    exact (Relabel.rooted_order_characterization E r V order hr vertices rooted).2.2
  · intro four
    cases order with
    | nil => simp at head
    | cons v rest =>
      have same : v = r := by simpa using head
      subst v
      refine ⟨head,unique,reachable,RootedLabels.initial_front r V,Or.inl rfl,?_⟩
      exact valid_tail E r V (r :: rest) closed unique reachable four [r] rest rfl
        2 (step E r 1 (Size.initial r V)) (ready_after_root E r V hr vertices)

end DynamicLexBFS.PaperReplayCharacterization
