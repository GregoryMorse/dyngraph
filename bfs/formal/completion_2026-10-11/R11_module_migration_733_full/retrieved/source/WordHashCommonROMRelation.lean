module
public import WordHashCommonROMStoreSafety

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMRelation
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonMetadataMachine (State)
open WordHashCommonLoaderPlan (Op step execute)
open WordHashCommonROMObservation (View view)

-- Only the private RAM counter is ignored; all other RAM and loader data
-- registers are related. The counter value is established separately.
structure Match (dataWidth : Nat) (left right : State (layout dataWidth budget)) : Prop where
  memory : ∀ address,address≠WordHashCommonROMFetch.headerAddress dataWidth budget → left.core.memory address=right.core.memory address
  x : left.core.registers .x=right.core.registers .x
  y : left.core.registers .y=right.core.registers .y
  z : left.core.registers .z=right.core.registers .z
  base : left.base=right.base
  mask : left.mask=right.mask

theorem refl (dataWidth : Nat) (state : State (layout dataWidth budget)) : Match dataWidth state state :=
  ⟨fun _ _=>rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem symm {dataWidth : Nat} {left right : State (layout dataWidth budget)} (h : Match dataWidth left right) :
    Match dataWidth right left :=
  ⟨fun a ha=>(h.memory a ha).symm,h.x.symm,h.y.symm,h.z.symm,h.base.symm,h.mask.symm⟩

theorem trans {dataWidth : Nat} {left middle right : State (layout dataWidth budget)}
    (h : Match dataWidth left middle) (k : Match dataWidth middle right) : Match dataWidth left right :=
  ⟨fun a ha=>(h.memory a ha).trans (k.memory a ha),h.x.trans k.x,h.y.trans k.y,h.z.trans k.z,
    h.base.trans k.base,h.mask.trans k.mask⟩

theorem of_view {dataWidth : Nat} {left right : State (layout dataWidth budget)} (h : view left=view right) :
    Match dataWidth left right :=
  ⟨fun a _=>congrFun (congrArg View.memory h) a,congrArg View.x h,congrArg View.y h,
    congrArg View.z h,congrArg View.base h,congrArg View.mask h⟩

theorem view_memory {cfg : WordHashCommonLayout.Layout} {left right : State cfg} (h : view left=view right) :
    left.core.memory=right.core.memory := congrArg View.memory h

theorem step_match {dataWidth : Nat} (op : Op) (left right : State (layout dataWidth budget))
    (h : Match dataWidth left right) : Match dataWidth (step op left) (step op right) := by
  have hm:=h.memory
  have hx:=h.x
  have hy:=h.y
  have hz:=h.z
  have hb:=h.base
  have hk:=h.mask
  cases op with
  | literal target n | base target | mask target | add target | bitAnd target =>
    cases target <;> constructor <;>
      first | exact hm | simp [step,WordHashCommonLoaderPlan.register,WordHashCommonPrimitive.put,hx,hy,hz,hb,hk]
  | store =>
    constructor
    · intro address different
      simp only [step,WordHashCommonRAM.write,hx,hy]
      by_cases selected : address=right.core.registers .x
      · simp only [selected,ite_true]
      · simpa only [selected,ite_false] using hm address different
    · exact hx
    · exact hy
    · exact hz
    · exact hb
    · exact hk

theorem execute_match {dataWidth : Nat} (ops : List Op) (left right : State (layout dataWidth budget))
    (h : Match dataWidth left right) : Match dataWidth (execute ops left).1 (execute ops right).1 := by
  induction ops generalizing left right with
  | nil => exact h
  | cons op rest ih => exact ih (step op left) (step op right) (step_match op left right h)

theorem safe_transfer {dataWidth : Nat} (ops : List Op) (left right : State (layout dataWidth budget))
    (h : Match dataWidth left right) (safe : WordHashCommonROMStoreSafety.Safe (layout dataWidth budget) ops left) :
    WordHashCommonROMStoreSafety.Safe (layout dataWidth budget) ops right := by
  induction ops generalizing left right with
  | nil => trivial
  | cons op rest ih =>
    constructor
    · intro store
      rw [←h.x]
      exact safe.1 store
    · exact ih (step op left) (step op right) (step_match op left right h) safe.2

theorem written_match (dataWidth : Nat) (state : State (layout dataWidth budget))
    (value : WordHashLookupPacket.Word (width (layout dataWidth budget))) :
    Match dataWidth (WordHashCommonROMCounter.written dataWidth budget state value) state := by
  constructor
  · intro address different
    exact WordHashCommonRAM.write_other (layout:=layout dataWidth budget) _ _ _ _ different
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

theorem complete {dataWidth : Nat} (left right : State (layout dataWidth budget))
    (value : WordHashLookupPacket.Word (width (layout dataWidth budget))) (h : Match dataWidth left right)
    (counter : left.core.memory (WordHashCommonROMFetch.headerAddress dataWidth budget)=value) :
    view left=view (WordHashCommonROMCounter.written dataWidth budget right value) := by
  have hm : left.core.memory=(WordHashCommonROMCounter.written dataWidth budget right value).core.memory := by
    funext address
    by_cases same : address=WordHashCommonROMFetch.headerAddress dataWidth budget
    · subst address
      rw [WordHashCommonROMCounter.written_pc,counter]
    · exact (h.memory address same).trans
        (WordHashCommonRAM.write_other (layout:=layout dataWidth budget) _ _ _ _ same).symm
  simp only [view,WordHashCommonROMCounter.written,hm,h.x,h.y,h.z,h.base,h.mask]

theorem cycle_match (dataWidth pc : Nat) (op : Op) (state : State (layout dataWidth budget))
    (base : state.base=WordHashLookupPacket.word (width (layout dataWidth budget)) (2^dataWidth))
    (stored : state.core.memory (WordHashCommonROMFetch.headerAddress dataWidth budget)=
      WordHashLookupPacket.word (width (layout dataWidth budget)) pc)
    (loaded : WordHashCommonROMInstall.Loaded dataWidth budget state.core.memory pc op) :
    Match dataWidth
      (WordHashCommonMetadataMachine.execute (WordHashCommonROMCycle.program (layout dataWidth budget)) state).1
      (step op state) :=
  trans (of_view (WordHashCommonROMCycle.cycle_correct dataWidth budget pc op state base stored loaded))
    (written_match dataWidth (step op state) _)

end DynamicLexBFS.WordHashCommonROMRelation
