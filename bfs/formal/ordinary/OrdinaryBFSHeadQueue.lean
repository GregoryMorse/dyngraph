module
public import OrdinaryBFSHeadOffer

@[expose] public section

set_option autoImplicit false

/-! BFS:23–25. The actual first head scan schedules each selected
neighbor once. A retained child is monitored and an offered child is
queued. A monitor alone is sufficient to activate the head after rotation. -/
namespace DynamicLexBFS.OrdinaryBFSHeadQueue
open OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues OrdinaryBFSInsertionScan OrdinaryBFSHeadOffer
variable {α : Type} [DecidableEq α]

def Picked (select : α → Bool) (seen : List α) (v : α) : Prop := v ∈ seen ∧ select v = true

structure Described (owner q : α) (select : α → Bool) (parent : α → Option α)
    (seen : List α) (s : Queues α) : Prop where
  here : s.here = (start owner q).here
  elsewhere : ∀ p, p ≠ q → s.later p = none
  offers : ∀ v, v ∈ bucket s.later q ↔ Picked select seen v ∧ parent v ≠ some q
  watched : ∀ v, s.monitor v = true ↔ Picked select seen v ∧ parent v = some q
  excluded : ∀ v, s.exclude v = true ↔ v = q ∨ Picked select seen v
  awake : s.later q ≠ none ↔ ∃ v, Picked select seen v
  unique : (bucket s.later q).Nodup

theorem described_start (owner q : α) (select : α → Bool) (parent : α → Option α) :
    Described owner q select parent [] (start owner q) := by
  refine ⟨rfl,fun _ _ => rfl,?_,?_,?_,?_,by simp [start,bucket]⟩ <;> simp [start,bucket,mark,Picked]

theorem keep_description (owner q v : α) (select : α → Bool) (parent : α → Option α)
    (seen : List α) (s : Queues α) (h : Described owner q select parent seen s)
    (already : select v = true → v ∈ seen) : Described owner q select parent (v::seen) s := by
  have same (w : α) : Picked select (v::seen) w ↔ Picked select seen w := by
    constructor
    · rintro ⟨mem,yes⟩
      rcases List.mem_cons.mp mem with eq | earlier
      · subst w
        exact ⟨already yes,yes⟩
      · exact ⟨earlier,yes⟩
    · rintro ⟨mem,yes⟩
      exact ⟨List.mem_cons_of_mem v mem,yes⟩
  exact ⟨h.here,h.elsewhere,fun w => by rw [same]; exact h.offers w,
    fun w => by rw [same]; exact h.watched w,fun w => by rw [same]; exact h.excluded w,
    by simpa only [same] using h.awake,h.unique⟩

theorem add_description (owner q v : α) (select : α → Bool) (parent : α → Option α)
    (seen : List α) (s : Queues α) (h : Described owner q select parent seen s)
    (lvl : Nat) (depth : Option Nat) (future : depth ≠ some lvl)
    (hit : select v = true) (new : s.exclude v = false) :
    Described owner q select parent (v::seen) (schedule s q v lvl depth (decide (parent v = some q))) := by
  let out := schedule s q v lvl depth (decide (parent v = some q))
  have notPicked : ¬Picked select seen v := by
    intro pick
    have old := (h.excluded v).mpr (Or.inr pick)
    simp [new] at old
  have same {w : α} (away : w ≠ v) : Picked select (v::seen) w ↔ Picked select seen w := by
    simp [Picked,away]
  have pickedHere : Picked select (v::seen) v := ⟨by simp,hit⟩
  have alive : out.later q ≠ none := by
    by_cases own : parent v = some q <;> simp [out,schedule,future,own,setRow]
  refine ⟨?_,?_,?_,?_,?_,⟨fun _ => ⟨v,pickedHere⟩,fun _ => alive⟩,?_⟩
  · by_cases own : parent v = some q <;> simpa [out,schedule,future,own] using h.here
  · intro p away
    by_cases own : parent v = some q <;> simpa [out,schedule,future,own,setRow,away] using h.elsewhere p away
  · intro w
    by_cases atV : w = v
    · subst w
      by_cases own : parent v = some q
      · have absent : v ∉ bucket s.later q := fun mem => ((h.offers v).mp mem).2 own
        simp [schedule,future,own,setRow,bucket,show v ∉ (s.later q).getD [] from absent]
      · simp [schedule,future,own,setRow,bucket,pickedHere]
    · by_cases own : parent v = some q <;>
        simpa [out,schedule,future,own,setRow,bucket,atV,same atV] using h.offers w
  · intro w
    by_cases atV : w = v
    · subst w
      by_cases own : parent v = some q
      · simp [schedule,future,own,mark,pickedHere]
      · have absent : s.monitor v ≠ true := fun yes => own ((h.watched v).mp yes).2
        simp [schedule,future,own,absent]
    · by_cases own : parent v = some q <;>
        simpa [out,schedule,future,own,mark,atV,same atV] using h.watched w
  · intro w
    change (schedule s q v lvl depth _).exclude w = true ↔ _
    rw [schedule_marks]
    by_cases atV : w = v
    · subst w
      simp [mark,pickedHere]
    · simpa [mark,atV,same atV] using h.excluded w
  · by_cases own : parent v = some q
    · simpa [out,schedule,future,own,setRow,bucket] using h.unique
    · have absent : v ∉ bucket s.later q := fun mem => notPicked ((h.offers v).mp mem).1
      have added : (bucket s.later q ++ [v]).Nodup := by
        apply List.nodup_append.mpr
        refine ⟨h.unique,by simp,?_⟩
        intro a mem b only eq
        have bAtV : b = v := List.mem_singleton.mp only
        exact absent ((eq.trans bAtV) ▸ mem)
      simpa [out,schedule,future,own,setRow,bucket] using added

theorem scan_described (base before : Numbering α) (done seen : List α) (s : Queues α)
    (depth : α → Option Nat) (parent : α → Option α) (owner q : α) (lvl : Nat)
    (row : List α) (out : ScanResult α) (written : Prefix base before done) (fresh : q ∉ done)
    (positive : ∀ p i, (place before q).index p = some i → 0 < i)
    (apart : ∀ v ∈ row, depth v = some lvl → parent v ≠ some q)
    (h : Described owner q (selected depth parent q lvl (done ++ [q])) parent seen s)
    (run : scanRow (place before q) depth parent owner q lvl s row = some out) :
    Described owner q (selected depth parent q lvl (done ++ [q])) parent (row ++ seen) out.queues := by
  let n := place before q
  let select := selected depth parent q lvl (done ++ [q])
  induction row generalizing s seen out with
  | nil => cases run; exact h
  | cons v vs ih =>
    cases first : offer s n depth parent owner q v lvl with
    | none => simp [scanRow,n,first] at run
    | some t =>
      cases rest : scanRow n depth parent owner q lvl t vs with
      | none => simp [scanRow,n,first,rest] at run
      | some tail =>
        have singleton : bucket s.here owner = [q] := by simp [h.here,start,setRow,bucket]
        have step := offer_at_head base before done s t depth parent owner q v lvl written fresh singleton positive first
        have next : Described owner q select parent (v::seen) t := by
          by_cases selectedNow : s.exclude v = false ∧ selected depth parent q lvl (done ++ [q]) v = true
          · rw [show t = schedule s q v lvl (depth v) (decide (parent v = some q)) from by
              simpa only [ite_eq_left selectedNow] using step]
            exact add_description owner q v select parent seen s h lvl (depth v)
              (selected_later depth parent q lvl (done ++ [q]) v (apart v (by simp)) selectedNow.2)
              selectedNow.2 selectedNow.1
          · rw [show t = s from by simpa only [ite_eq_right selectedNow] using step]
            apply keep_description owner q v select parent seen s h
            intro hit
            have excluded : s.exclude v = true := by
              cases marked : s.exclude v
              · exact False.elim (selectedNow ⟨marked,hit⟩)
              · rfl
            have away := selected_not_head depth parent q lvl (done ++ [q]) v hit
            exact (((h.excluded v).mp excluded).resolve_left away).1
        have described := ih (v::seen) t tail (fun w mem => apart w (List.mem_cons_of_mem v mem)) next rest
        simp [scanRow,n,first,rest] at run
        cases run
        -- Membership records the visited set. The output bucket is still an ordered list.
        have same (w : α) : Picked select (vs ++ v :: seen) w ↔ Picked select ((v::vs) ++ seen) w := by
          simp [Picked,List.mem_append,or_left_comm]
        exact ⟨described.here,described.elsewhere,fun w => by rw [←same]; exact described.offers w,
          fun w => by rw [←same]; exact described.watched w,fun w => by rw [←same]; exact described.excluded w,
          ⟨fun awake => by obtain ⟨w,pick⟩ := described.awake.mp awake; exact ⟨w,(same w).mp pick⟩,
            fun ⟨w,pick⟩ => described.awake.mpr ⟨w,(same w).mpr pick⟩⟩,described.unique⟩

theorem rotated_head (owner q : α) (select : α → Bool) (parent : α → Option α)
    (row : List α) (s : Queues α) (h : Described owner q select parent row s) :
    (∀ p, p ≠ q → (rotate s).here p = none) ∧
    ((rotate s).here q ≠ none ↔ ∃ v, Picked select row v) ∧
    (∀ v, v ∈ bucket (rotate s).here q ↔ Picked select row v ∧ parent v ≠ some q) ∧
    (∀ v, (rotate s).monitor v = true ↔ Picked select row v ∧ parent v = some q) ∧
    (bucket (rotate s).here q).Nodup :=
  ⟨h.elsewhere,h.awake,h.offers,h.watched,h.unique⟩

end DynamicLexBFS.OrdinaryBFSHeadQueue
