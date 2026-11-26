module
public import WordHashCommonROMInitialize

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMObservation
open WordHashCommonLayout (Layout width)
open WordHashLookupPacket (Word)
open WordHashCommonMetadataMachine (State)

-- Fetch/dispatch uses private scratch registers. The source loader observes
-- RAM, x/y/z and the two protected metadata words.
structure View (cfg : Layout) where
  memory : WordHashCommonRAM.Memory cfg
  x : Word (width cfg)
  y : Word (width cfg)
  z : Word (width cfg)
  base : Word (width cfg)
  mask : Word (width cfg)

def view {cfg : Layout} (state : State cfg) : View cfg :=
  ⟨state.core.memory,state.core.registers .x,state.core.registers .y,state.core.registers .z,state.base,state.mask⟩

theorem step_congr {cfg : Layout} (op : WordHashCommonLoaderPlan.Op) (left right : State cfg)
    (same : view left=view right) :
    view (WordHashCommonLoaderPlan.step op left)=view (WordHashCommonLoaderPlan.step op right) := by
  have hm:=congrArg (View.memory) same
  have hx:=congrArg (View.x) same
  have hy:=congrArg (View.y) same
  have hz:=congrArg (View.z) same
  have hb:=congrArg (View.base) same
  have hk:=congrArg (View.mask) same
  change left.core.memory=right.core.memory at hm
  change left.core.registers .x=right.core.registers .x at hx
  change left.core.registers .y=right.core.registers .y at hy
  change left.core.registers .z=right.core.registers .z at hz
  change left.base=right.base at hb
  change left.mask=right.mask at hk
  cases op with
  | literal target value => cases target <;> simp [WordHashCommonLoaderPlan.step,WordHashCommonLoaderPlan.register,
      WordHashCommonPrimitive.put,view,hm,hx,hy,hz,hb,hk]
  | base target => cases target <;> simp [WordHashCommonLoaderPlan.step,WordHashCommonLoaderPlan.register,
      WordHashCommonPrimitive.put,view,hm,hx,hy,hz,hb,hk]
  | mask target => cases target <;> simp [WordHashCommonLoaderPlan.step,WordHashCommonLoaderPlan.register,
      WordHashCommonPrimitive.put,view,hm,hx,hy,hz,hb,hk]
  | add target => cases target <;> simp [WordHashCommonLoaderPlan.step,WordHashCommonLoaderPlan.register,
      WordHashCommonPrimitive.put,view,hm,hx,hy,hz,hb,hk]
  | bitAnd target => cases target <;> simp [WordHashCommonLoaderPlan.step,WordHashCommonLoaderPlan.register,
      WordHashCommonPrimitive.put,view,hm,hx,hy,hz,hb,hk]
  | store => simp [WordHashCommonLoaderPlan.step,view,hm,hx,hy,hz,hb,hk]

end DynamicLexBFS.WordHashCommonROMObservation
