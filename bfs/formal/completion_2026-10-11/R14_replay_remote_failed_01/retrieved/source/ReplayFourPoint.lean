import ReplayReachableLabels
import Relabel
set_option autoImplicit false
namespace DynamicLexBFS.ReplayFourPoint
open Completion ClassicalLabels History
variable {α : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem labels_of_indexed (E : α→α→Bool) (r : α) (order : List α) (unique : order.Nodup)
    (valid : Order.LabelValid (Relabel.graph E r order) order.length) : Labels E [] order := by
  have build : ∀ todo seen : List α, seen++todo=order→Labels E seen todo := by
    intro todo
    induction todo with
    | nil => intro seen _;trivial
    | cons v vs ih =>
      intro seen decomp
      have prefixEq : order.take seen.length=seen := by rw [←decomp];simp
      have small : seen.length<order.length := by rw [←decomp,List.length_append,List.length_cons];omega
      have head : Relabel.position order r seen.length=v := by
        rw [Relabel.position_eq order r seen.length small]
        simp [←decomp]
      refine ⟨?_,?_⟩
      · intro w member
        by_cases same : w=v
        · subst w;exact Partition.better_self E seen v
        · have whole : w∈order := decomp ▸ List.mem_append_right seen member
          obtain ⟨a,ha,position⟩:=Relabel.position_exists order r w whole
          have combinedUnique : (seen++v::vs).Nodup := by rw [decomp];exact unique
          have unseen : w∉seen := fun old=>
            (List.nodup_append.mp combinedUnique).2.2 w old w member rfl
          have notEarlier : ¬a<seen.length := by
            intro earlier
            have inPrefix : w∈order.take seen.length := List.mem_take_iff_getElem.mpr
              ⟨a,by omega,(Relabel.position_eq order r a ha).symm.trans position⟩
            rw [prefixEq] at inPrefix
            exact unseen inPrefix
          have notEqual : a≠seen.length := by
            intro equal
            subst a
            exact same (position.symm.trans head)
          have later : seen.length<a := by omega
          have maximal:=valid seen.length a later ha
          rw [Relabel.better_positions E r order seen.length a seen.length (by omega) ha small,
            prefixEq,position,head] at maximal
          exact maximal
      · apply ih (seen++[v])
        simpa only [List.append_assoc,List.singleton_append] using decomp
  exact build order [] rfl

theorem rooted_iff_indexed_four_point (E : α→α→Bool) (r : α) (V order : List α)
    (closed : Closed E V) (hr : r∈V) (hn : V.Nodup) (hh : order.head?=some r)
    (unique : order.Nodup) (coverage : ∀ w, Reachable E r w↔w∈order) :
    RootedOrder E r V order ↔ Order.FourPoint (Relabel.graph E r order) order.length := by
  constructor
  · intro replay
    exact (Relabel.rooted_order_characterization E r V order hr hn replay).2.2
  · intro four
    apply ReplayReachableLabels.rooted_of_labels E r V order hr hn
      (fun w reachable=>reachable_in E r V closed hr w reachable) hh unique coverage
    exact labels_of_indexed E r order unique ((Order.label_valid_iff_four_point _ _).mpr four)

def FourPointOnOrder (E : α→α→Bool) (r : α) (order : List α) : Prop :=
  ∀ a b c, c<b→b<a→a<order.length→
    E (Relabel.position order r c) (Relabel.position order r a)=true→
    E (Relabel.position order r c) (Relabel.position order r b)=false→
    ∃ d, d<c ∧ E (Relabel.position order r d) (Relabel.position order r b)=true ∧
      E (Relabel.position order r d) (Relabel.position order r a)=false

omit [DecidableEq α] in
theorem original_iff_indexed (E : α→α→Bool) (r : α) (order : List α) :
    FourPointOnOrder E r order ↔ Order.FourPoint (Relabel.graph E r order) order.length := by
  constructor
  · intro original a b c hcb hba han hca hcbEdge
    have hbn : b<order.length := by omega
    have hcn : c<order.length := by omega
    rw [Relabel.graph_edge E r order c a hcn han] at hca
    rw [Relabel.graph_edge E r order c b hcn hbn] at hcbEdge
    obtain ⟨d,hd,hdb,hda⟩:=original a b c hcb hba han hca hcbEdge
    have hdn : d<order.length := by omega
    exact ⟨d,hd,by rwa [Relabel.graph_edge E r order d b hdn hbn],by rwa [Relabel.graph_edge E r order d a hdn han]⟩
  · intro indexed a b c hcb hba han hca hcbEdge
    have hbn : b<order.length := by omega
    have hcn : c<order.length := by omega
    obtain ⟨d,hd,hdb,hda⟩:=indexed a b c hcb hba han
      (by rwa [Relabel.graph_edge E r order c a hcn han])
      (by rwa [Relabel.graph_edge E r order c b hcn hbn])
    have hdn : d<order.length := by omega
    rw [Relabel.graph_edge E r order d b hdn hbn] at hdb
    rw [Relabel.graph_edge E r order d a hdn han] at hda
    exact ⟨d,hd,hdb,hda⟩

theorem paper_replay_characterization (E : α→α→Bool) (r : α) (V order : List α)
    (closed : Closed E V) (hr : r∈V) (hn : V.Nodup) (hh : order.head?=some r)
    (unique : order.Nodup) (coverage : ∀ w, Reachable E r w↔w∈order) :
    RootedOrder E r V order ↔ FourPointOnOrder E r order :=
  (rooted_iff_indexed_four_point E r V order closed hr hn hh unique coverage).trans
    (original_iff_indexed E r order).symm

theorem rooted_terminal (E : α→α→Bool) (r : α) (V order : List α)
    (hr : r∈V) (hn : V.Nodup) (replay : RootedOrder E r V order) :
    Terminal E r order (run E 1 order (Size.initial r V)) := by
  have nonempty : order≠[] := by
    intro empty
    have first:=replay.1
    simp [empty] at first
  have ready:=ready_prefix E r V order hr hn nonempty replay.2.2.2
  cases selected : choose (run E 1 order (Size.initial r V)) with
  | none => exact Or.inl selected
  | some v =>
    refine Or.inr ⟨v,selected,?_⟩
    intro reached
    have remaining:=((ready_front E r V order _ ready v).mp (choose_front _ v selected)).1
    have unvisited:=((mem_remaining V order v).mp remaining).2
    apply unvisited
    apply (replay.2.2.1 v).mp
    rcases reached with equal|⟨p,hp,edge⟩
    · rw [equal];exact .root
    · exact .step (ready.reached p hp) edge

theorem paper_replay_terminal_characterization (E : α→α→Bool) (r : α) (V order : List α)
    (closed : Closed E V) (hr : r∈V) (hn : V.Nodup) (hh : order.head?=some r)
    (unique : order.Nodup) (coverage : ∀ w, Reachable E r w↔w∈order) :
    (RootedOrder E r V order ∧ Terminal E r order (run E 1 order (Size.initial r V))) ↔
      FourPointOnOrder E r order := by
  have characterization:=paper_replay_characterization E r V order closed hr hn hh unique coverage
  exact ⟨fun replay=>characterization.mp replay.1,fun four=>
    let replay:=characterization.mpr four
    ⟨replay,rooted_terminal E r V order hr hn replay⟩⟩

end DynamicLexBFS.ReplayFourPoint
