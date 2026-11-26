module
public import WordHashSlotCoupling

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashWordSlotTrace
open WordHashLookupPacket WordHashGlobalBuild WordHashSlotPayload

theorem empty_observe {width : Nat} (buckets : Nat) (state : WordHashLazyBank.State width)
    (hz : state.count.val=0) (row : Nat) : observe (WordHashLazyBank.project buckets state) row=none := by
  by_cases hi : row<state.data.size/4
  · dsimp only [observe]
    rw [WordHashLazyBank.data_cell buckets state row hi,WordHashLazyBank.load_empty state hz]
    rfl
  · have hb : (WordHashLazyBank.project buckets state).data.size≤row :=by
      simp only [WordHashLazyBank.project,Array.size_ofFn];omega
    simp only [observe,Array.getElem?_eq_none hb,Option.getD_none,Option.map_none]

theorem empty_coupled {width : Nat} (leftBuckets rightBuckets : Nat)
    (left right : WordHashLazyBank.State width) (hl : left.count.val=0) (hr : right.count.val=0)
    (hs : left.data.size=right.data.size) :
    Coupled (WordHashLazyBank.project leftBuckets left) (WordHashLazyBank.project rightBuckets right) := by
  refine ⟨hl.trans hr.symm,?_,?_⟩
  · simp only [WordHashLazyBank.project,Array.size_ofFn,hs]
  · intro row
    rw [empty_observe leftBuckets left hl row,empty_observe rightBuckets right hr row]

theorem lazy_hit_equal {width leftBuckets rightBuckets : Nat} (capacity : Nat)
    (leftHash : Word width → Fin leftBuckets) (rightHash : Word width → Fin rightBuckets)
    (leftNames rightNames : List (Entry width)) (left right : WordHashLazyBank.State width) (key : Word width)
    (hl : WordHashLazyAPI.Rep leftHash capacity leftNames left)
    (hr : WordHashLazyAPI.Rep rightHash capacity rightNames right)
    (hc : Coupled (WordHashLazyBank.project leftBuckets left) (WordHashLazyBank.project rightBuckets right)) :
    WordHashLazyErase.hit left leftHash key=WordHashLazyErase.hit right rightHash key := by
  have lh:=WordHashLazyErase.hit_valid capacity leftBuckets left leftHash leftNames hl.model hl.data_size key hl.width_bound hl.capacity_bound
  have rh:=WordHashLazyErase.hit_valid capacity rightBuckets right rightHash rightNames hr.model hr.data_size key hr.width_bound hr.capacity_bound
  exact WordHashSlotCoupling.hit_equal _ _ leftNames rightNames key _ _ hc lh rh hl.keys hr.keys

theorem lazy_tail_equal {width leftBuckets rightBuckets : Nat} (capacity : Nat)
    (leftHash : Word width → Fin leftBuckets) (rightHash : Word width → Fin rightBuckets)
    (leftNames rightNames : List (Entry width)) (left right : WordHashLazyBank.State width)
    (hl : WordHashLazyAPI.Rep leftHash capacity leftNames left)
    (hr : WordHashLazyAPI.Rep rightHash capacity rightNames right)
    (hc : Coupled (WordHashLazyBank.project leftBuckets left) (WordHashLazyBank.project rightBuckets right)) :
    (WordHashLazyBank.load left left.count).map payload=(WordHashLazyBank.load right right.count).map payload := by
  have hcount : left.count.val=right.count.val:=hc.1
  by_cases hz : left.count.val=0
  · have hz' : right.count.val=0:=hcount.symm.trans hz
    rw [WordHashLazyBank.load_empty left hz,WordHashLazyBank.load_empty right hz']
  · have hleft:=(WordHashLazyAPI.layout capacity leftHash leftNames left hl).2
    have hright:=(WordHashLazyAPI.layout capacity rightHash rightNames right hr).2
    have hli : left.count.val-1<left.data.size/4 :=by omega
    have hri : right.count.val-1<right.data.size/4 :=by omega
    have hla : word width (left.count.val-1+1)=left.count :=by
      apply Fin.ext
      rw [word_value width _ (by have h:=left.count.isLt;omega)]
      omega
    have hra : word width (right.count.val-1+1)=right.count :=by
      apply Fin.ext
      rw [word_value width _ (by have h:=right.count.isLt;omega)]
      omega
    have ht:=WordHashSlotCoupling.tail_equal _ _ hc
    change observe (WordHashLazyBank.project leftBuckets left) (left.count.val-1)=
      observe (WordHashLazyBank.project rightBuckets right) (right.count.val-1) at ht
    dsimp only [observe] at ht
    rw [WordHashLazyBank.data_cell leftBuckets left _ hli,WordHashLazyBank.data_cell rightBuckets right _ hri,hla,hra] at ht
    exact ht

theorem lazy_erase_coupled {width leftBuckets rightBuckets : Nat} (capacity : Nat)
    (leftHash : Word width → Fin leftBuckets) (rightHash : Word width → Fin rightBuckets)
    (leftNames rightNames : List (Entry width)) (left right : WordHashLazyBank.State width) (key : Word width)
    (hl : WordHashLazyAPI.Rep leftHash capacity leftNames left)
    (hr : WordHashLazyAPI.Rep rightHash capacity rightNames right)
    (hc : Coupled (WordHashLazyBank.project leftBuckets left) (WordHashLazyBank.project rightBuckets right)) :
    Coupled (WordHashLazyBank.project leftBuckets (WordHashLazyErase.erase left leftHash key))
      (WordHashLazyBank.project rightBuckets (WordHashLazyErase.erase right rightHash key)) := by
  have le:=WordHashLazyErase.refinement capacity leftBuckets left leftHash leftNames hl.heads hl.model hl.nodup hl.keys hl.data_size key hl.width_bound hl.capacity_bound
  have re:=WordHashLazyErase.refinement capacity rightBuckets right rightHash rightNames hr.heads hr.model hr.nodup hr.keys hr.data_size key hr.width_bound hr.capacity_bound
  have lh:=WordHashLazyErase.hit_valid capacity leftBuckets left leftHash leftNames hl.model hl.data_size key hl.width_bound hl.capacity_bound
  have rh:=WordHashLazyErase.hit_valid capacity rightBuckets right rightHash rightNames hr.model hr.data_size key hr.width_bound hr.capacity_bound
  rw [le,re]
  exact WordHashSlotCoupling.erase_at_coupled capacity leftHash rightHash leftNames rightNames _ _ key _ _ hc hl.model hr.model hl.nodup hr.nodup hl.keys hr.keys lh rh

theorem heap_tail_equal {width : Nat} (leftStart rightStart cap : Nat)
    (left right : WordHashHeapPut.State width) (leftHash rightHash : Word width → Fin cap)
    (leftNames rightNames : List (Entry width))
    (hl : WordHashLazyAPI.Rep leftHash cap leftNames (WordHashHeapPut.view leftStart cap left))
    (hr : WordHashLazyAPI.Rep rightHash cap rightNames (WordHashHeapPut.view rightStart cap right))
    (hc : Coupled (WordHashLazyBank.project cap (WordHashHeapPut.view leftStart cap left))
      (WordHashLazyBank.project cap (WordHashHeapPut.view rightStart cap right))) :
    (WordHashHeapBank.load left.memory leftStart cap left.liveCount left.liveCount).map payload=
      (WordHashHeapBank.load right.memory rightStart cap right.liveCount right.liveCount).map payload := by
  rw [WordHashHeapBank.load_refinement left.memory leftStart cap left.headCount left.liveCount,
    WordHashHeapBank.load_refinement right.memory rightStart cap right.headCount right.liveCount]
  exact lazy_tail_equal cap leftHash rightHash leftNames rightNames _ _ hl hr hc

def erase {width : Nat} (start cap : Nat) (state : WordHashHeapPut.State width)
    (hash : Word width → Fin cap) (key : Word width) :=
  WordHashWordErase.execute start cap state.headCount state.liveCount hash
    (WordHashWordErase.entry state (word width (hash key).val) state.liveCount key (word width 0))

theorem word_erase_coupled {width : Nat} (leftStart rightStart cap : Nat)
    (left right : WordHashHeapPut.State width) (leftHash rightHash : Word width → Fin cap)
    (leftNames rightNames : List (Entry width)) (key : Word width)
    (hl : WordHashLazyAPI.Rep leftHash cap leftNames (WordHashHeapPut.view leftStart cap left))
    (hr : WordHashLazyAPI.Rep rightHash cap rightNames (WordHashHeapPut.view rightStart cap right))
    (hc : Coupled (WordHashLazyBank.project cap (WordHashHeapPut.view leftStart cap left))
      (WordHashLazyBank.project cap (WordHashHeapPut.view rightStart cap right)))
    (hleft : leftStart+7*cap<2^width) (hright : rightStart+7*cap<2^width) :
    Coupled (WordHashLazyBank.project cap (WordHashHeapPut.view leftStart cap (erase leftStart cap left leftHash key).bank))
      (WordHashLazyBank.project cap (WordHashHeapPut.view rightStart cap (erase rightStart cap right rightHash key).bank)) := by
  have le : (erase leftStart cap left leftHash key).bank=WordHashHeapErase.erase leftStart cap left leftHash key :=
    (WordHashWordErase.refinement leftStart cap left.headCount left.liveCount
      (WordHashWordErase.entry left (word width (leftHash key).val) left.liveCount key (word width 0)) leftHash leftNames hl rfl hleft).1
  have re : (erase rightStart cap right rightHash key).bank=WordHashHeapErase.erase rightStart cap right rightHash key :=
    (WordHashWordErase.refinement rightStart cap right.headCount right.liveCount
      (WordHashWordErase.entry right (word width (rightHash key).val) right.liveCount key (word width 0)) rightHash rightNames hr rfl hright).1
  rw [le,re,WordHashHeapErase.erase_refinement leftStart cap left leftHash key (by omega),
    WordHashHeapErase.erase_refinement rightStart cap right rightHash key (by omega)]
  exact lazy_erase_coupled cap leftHash rightHash leftNames rightNames _ _ key hl hr hc

theorem lazy_add_coupled {width leftBuckets rightBuckets : Nat} (capacity : Nat)
    (leftHash : Word width → Fin leftBuckets) (rightHash : Word width → Fin rightBuckets)
    (leftNames rightNames : List (Entry width)) (left right : WordHashLazyBank.State width) (entry : Entry width)
    (hl : WordHashLazyAPI.Rep leftHash capacity leftNames left)
    (hr : WordHashLazyAPI.Rep rightHash capacity rightNames right)
    (hc : Coupled (WordHashLazyBank.project leftBuckets left) (WordHashLazyBank.project rightBuckets right))
    (room : left.count.val<capacity) :
    Coupled (WordHashLazyBank.project leftBuckets (WordHashLazyInsert.add leftHash left entry))
      (WordHashLazyBank.project rightBuckets (WordHashLazyInsert.add rightHash right entry)) := by
  have hcount : left.count.val=right.count.val:=hc.1
  have le:=WordHashLazyInsert.add_refinement capacity leftBuckets leftHash left entry hl.heads hl.data_size room
    (by have h:=hl.capacity_bound;omega) (by have h:=hl.width_bound;omega)
  have re:=WordHashLazyInsert.add_refinement capacity rightBuckets rightHash right entry hr.heads hr.data_size (by omega)
    (by have h:=hr.capacity_bound;omega) (by have h:=hr.width_bound;omega)
  rw [le,re]
  exact WordHashSlotCoupling.add_coupled leftHash rightHash _ _ entry hc

def insert {width : Nat} (start cap : Nat) (state : WordHashHeapPut.State width)
    (hash : Word width → Fin cap) (key value : Word width) : WordHashHeapPut.State width :=
  WordHashWordInsert.result (WordHashWordProgram.run
    (WordHashWordFields.environment width start cap state.headCount state.liveCount) WordHashWordInsert.code
    (WordHashWordErase.entry state (word width (hash key).val) key value (word width 0))).1

theorem word_insert_coupled {width : Nat} (leftStart rightStart cap : Nat)
    (left right : WordHashHeapPut.State width) (leftHash rightHash : Word width → Fin cap)
    (leftNames rightNames : List (Entry width)) (key value : Word width)
    (hl : WordHashLazyAPI.Rep leftHash cap leftNames (WordHashHeapPut.view leftStart cap left))
    (hr : WordHashLazyAPI.Rep rightHash cap rightNames (WordHashHeapPut.view rightStart cap right))
    (hc : Coupled (WordHashLazyBank.project cap (WordHashHeapPut.view leftStart cap left))
      (WordHashLazyBank.project cap (WordHashHeapPut.view rightStart cap right)))
    (room : left.liveCount.val<cap) (hleft : leftStart+7*cap<2^width) (hright : rightStart+7*cap<2^width) :
    Coupled (WordHashLazyBank.project cap (WordHashHeapPut.view leftStart cap (insert leftStart cap left leftHash key value)))
      (WordHashLazyBank.project cap (WordHashHeapPut.view rightStart cap (insert rightStart cap right rightHash key value))) := by
  have le : insert leftStart cap left leftHash key value=WordHashHeapPut.add leftStart cap left leftHash key value :=
    WordHashWordInsert.add_refinement leftStart cap left.headCount left.liveCount
      (WordHashWordErase.entry left (word width (leftHash key).val) key value (word width 0)) leftHash rfl hleft (by have h:=hl.width_bound;omega)
  have re : insert rightStart cap right rightHash key value=WordHashHeapPut.add rightStart cap right rightHash key value :=
    WordHashWordInsert.add_refinement rightStart cap right.headCount right.liveCount
      (WordHashWordErase.entry right (word width (rightHash key).val) key value (word width 0)) rightHash rfl hright (by have h:=hr.width_bound;omega)
  rw [le,re,WordHashHeapPut.add_refinement leftStart cap left leftHash key value (by omega),
    WordHashHeapPut.add_refinement rightStart cap right rightHash key value (by omega)]
  exact lazy_add_coupled cap leftHash rightHash leftNames rightNames _ _ (key,value) hl hr hc room

theorem initialized_coupled {width : Nat} (limit : Nat)
    (leftMemory rightMemory : Word width → Word width) (leftHash rightHash : Word width → Fin 4)
    (hl : 4≤limit) (hw : 14*limit+7<2^width) :
    ∃ left right,WordHashArenaInitialized.initial limit leftMemory leftHash=some left ∧
      WordHashArenaInitialized.initial limit rightMemory rightHash=some right ∧
      Coupled (WordHashLazyBank.project 4 (WordHashHeapPut.view (WordHashArena.base limit false) 4 (WordHashArenaMode.singleState left)))
        (WordHashLazyBank.project 4 (WordHashHeapPut.view (WordHashArena.base limit false) 4 (WordHashArenaMode.singleState right))) := by
  let left : WordHashArenaMode.State width:=⟨⟨word width 4,word width 0,leftMemory⟩,.single 4 leftHash false,
    word width 0,word width 0,word width 0,word width 0⟩
  let right : WordHashArenaMode.State width:=⟨⟨word width 4,word width 0,rightMemory⟩,.single 4 rightHash false,
    word width 0,word width 0,word width 0,word width 0⟩
  have hz:=word_value width 0 (Nat.two_pow_pos width)
  refine ⟨left,right,?_,?_,?_⟩
  · simp [WordHashArenaInitialized.initial,WordHashArenaInitialized.blank,WordHashArena.reserve,
      WordHashArena.vacant,WordHashArena.assign,hz,hl,hw,left]
  · simp [WordHashArenaInitialized.initial,WordHashArenaInitialized.blank,WordHashArena.reserve,
      WordHashArena.vacant,WordHashArena.assign,hz,hl,hw,right]
  · apply empty_coupled
    · exact hz
    · exact hz
    · simp only [WordHashHeapPut.view,WordHashHeapBank.project,WordHashHeapFields.window,
        WordHashArenaSupply.slice,Array.size_ofFn,WordHashHeapFields.span]

end DynamicLexBFS.WordHashWordSlotTrace
