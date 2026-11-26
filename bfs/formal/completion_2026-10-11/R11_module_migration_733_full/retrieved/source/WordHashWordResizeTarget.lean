module
public import WordHashWordArenaCore

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordResizeTarget
open WordHashLookupPacket WordHashWordProgram

-- A finite-word logical right shift by one: one operand read and one shift.
def half {width : Nat} (value : Word width) : Word width × Nat :=
  (word width (value.val/2),2)

theorem half_value {width : Nat} (value : Word width) :
    (half value).1.val=value.val/2 ∧ (half value).2=2 := by
  dsimp only [half]
  rw [word_value width _ (by have h:=value.isLt;have h':=Nat.div_le_self value.val 2;omega)]
  exact ⟨rfl,rfl⟩

def execute {width : Nat} (context : Context width) (machine : Machine width) : Option (Word width) × Nat :=
  let same:=test context machine (.equal (.metadata .live) (.metadata .capacity))
  if same.1 then
    let twice:=evaluate context machine (.multiply (.literal 2) (.metadata .capacity))
    let small:=test context machine (.less (.multiply (.literal 2) (.metadata .capacity)) (.literal 4))
    let chosen:=if small.1 then evaluate context machine (.literal 4) else (twice.1,1)
    (some chosen.1,8+same.2+1+twice.2+small.2+1+chosen.2+4)
  else
    let low:=test context machine (.less (.metadata .capacity) (.literal 8))
    if low.1 then (none,8+same.2+1+low.2+1+2) else
      let dense:=test context machine (.less (.metadata .capacity) (.multiply (.literal 4) (.metadata .live)))
      if dense.1 then (none,8+same.2+1+low.2+1+dense.2+1+2) else
        let selected:=half context.capacity
        (some selected.1,8+same.2+1+low.2+1+dense.2+1+selected.2+4)

theorem refinement {width : Nat} (context : Context width) (machine : Machine width)
    (hw : 8<2^width) (hc : 4*context.capacity.val<2^width)
    (hl : context.live.val≤context.capacity.val) :
    (execute context machine).1=(WordHashMigrationBatch.target context.live.val context.capacity.val).map (word width) ∧
    (execute context machine).2≤64 := by
  have htwo:=word_value width 2 (by omega)
  have hfour:=word_value width 4 (by omega)
  have height:=word_value width 8 (by omega)
  have hdouble:=word_value width (2*context.capacity.val) (by omega)
  have hquad:=word_value width (4*context.live.val) (by omega)
  by_cases he : context.live.val=context.capacity.val
  · by_cases hs : 2*context.capacity.val<4
    · have hm : max 4 (2*context.capacity.val)=4 :=Nat.max_eq_left (by omega)
      simp [execute,test,evaluate,contextGet,WordHashMigrationBatch.target,he,htwo,hfour,hdouble,hs,hm]
    · have hm : max 4 (2*context.capacity.val)=2*context.capacity.val :=Nat.max_eq_right (by omega)
      simp [execute,test,evaluate,contextGet,WordHashMigrationBatch.target,he,htwo,hfour,hdouble,hs,hm]
  · by_cases low : context.capacity.val<8
    · have hn : ¬8≤context.capacity.val :=by omega
      simp [execute,test,evaluate,contextGet,WordHashMigrationBatch.target,he,height,low,hn]
    · have hn : 8≤context.capacity.val :=by omega
      by_cases dense : context.capacity.val<4*context.live.val
      · have hd : ¬4*context.live.val≤context.capacity.val :=by omega
        simp [execute,test,evaluate,contextGet,WordHashMigrationBatch.target,he,height,hfour,hquad,low,hn,dense,hd]
      · have hd : 4*context.live.val≤context.capacity.val :=by omega
        simp [execute,test,evaluate,contextGet,WordHashMigrationBatch.target,he,height,hfour,hquad,low,hn,dense,hd,half]

theorem selected_lt {width : Nat} (count cap destination : Nat) (hw : 4<2^width)
    (hc : 2*cap<2^width) (hs : WordHashMigrationBatch.target count cap=some destination) : destination<2^width := by
  unfold WordHashMigrationBatch.target at hs
  split at hs
  · have he : destination=max 4 (2*cap) :=(Option.some.inj hs).symm
    rw [he]
    omega
  · split at hs
    · have he : destination=cap/2 :=(Option.some.inj hs).symm
      have hd:=Nat.div_le_self cap 2
      omega
    · cases hs

end DynamicLexBFS.WordHashWordResizeTarget
