module
public import WordHashWordResizeTarget

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordReservation
open WordHashLookupPacket WordHashWordProgram

def execute {width : Nat} (limit : Word width) (arena : WordHashArena.State width)
    (requested : Word width) : Option (WordHashArena.State width × Bool) × Nat :=
  let context : Context width:=⟨arena.second,limit,arena.first,requested⟩
  let machine:=WordHashWordErase.entry ⟨arena.memory,arena.first,arena.second⟩ (word width 0) requested (word width 0) (word width 0)
  let positive:=test context machine (.less (.literal 0) (.metadata .live))
  if positive.1 then
    let over:=test context machine (.less (.metadata .capacity) (.metadata .live))
    if over.1 then (none,30+positive.2+1+over.2+1+2) else
      let firstFree:=test context machine (.equal (.metadata .initialized) (.literal 0))
      if firstFree.1 then
        (some ({arena with first:=requested},false),30+positive.2+1+over.2+1+firstFree.2+1+4+6)
      else
        let secondFree:=test context machine (.equal (.metadata .start) (.literal 0))
        if secondFree.1 then
          (some ({arena with second:=requested},true),30+positive.2+1+over.2+1+firstFree.2+1+secondFree.2+1+4+6)
        else (none,30+positive.2+1+over.2+1+firstFree.2+1+secondFree.2+1+2)
  else (none,30+positive.2+1+2)

theorem refinement {width : Nat} (limit : Word width) (arena : WordHashArena.State width)
    (requested : Word width) (hw : 14*limit.val+7<2^width) :
    (execute limit arena requested).1=WordHashArena.reserve limit.val requested.val arena ∧
    (execute limit arena requested).2≤80 := by
  have hz:=word_value width 0 (by omega)
  have hr:=word_value width requested.val requested.isLt
  have hre : word width requested.val=requested :=Fin.ext hr
  by_cases hp : 0<requested.val
  · by_cases hb : requested.val≤limit.val
    · have hover : ¬limit.val<requested.val :=by omega
      by_cases hf : arena.first.val=0
      · simp [execute,test,evaluate,contextGet,hz,hp,hover,hf,WordHashArena.reserve,hb,hw,WordHashArena.vacant,WordHashArena.assign,hre]
      · by_cases hs : arena.second.val=0
        · simp [execute,test,evaluate,contextGet,hz,hp,hover,hf,hs,WordHashArena.reserve,hb,hw,WordHashArena.vacant,WordHashArena.assign,hre]
        · simp [execute,test,evaluate,contextGet,hz,hp,hover,hf,hs,WordHashArena.reserve,hb,hw,WordHashArena.vacant]
    · have hover : limit.val<requested.val :=by omega
      simp [execute,test,evaluate,contextGet,hz,hp,hover,WordHashArena.reserve,hb]
  · simp [execute,test,evaluate,contextGet,hz,hp,WordHashArena.reserve]

end DynamicLexBFS.WordHashWordReservation
