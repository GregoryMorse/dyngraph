module
public import WordHashActualCallSkeleton

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashActualEpochCoordinates
open WordHashLookupPacket WordHashSeedMetadata WordHashMultiplyShift
open WordHashSeededRequest WordHashSeededHistory WordHashArenaEpoch
open WordHashResizeMode (Edit)

def Coordinates {width : Nat} (seeds : List (Seed width)) (specs : SeedCatalog width) : Prop :=
  ∀ epoch spec,specs epoch=some spec → seeds[epoch]?=some spec.2

theorem append_get {width : Nat} (seeds : List (Seed width)) (next value : Seed width) (index : Nat)
    (he : seeds[index]?=some value) : (seeds++[next])[index]?=some value := by
  induction seeds generalizing index with
  | nil => simp only [List.getElem?_nil] at he;cases he
  | cons head tail ih =>
    cases index with
    | zero => exact he
    | succ index => exact ih index he

theorem append_last {width : Nat} (seeds : List (Seed width)) (next : Seed width) :
    (seeds++[next])[seeds.length]?=some next := by
  induction seeds with
  | nil => rfl
  | cons head tail ih => exact ih

theorem record_coordinates {width : Nat} (seeds : List (Seed width)) (specs : SeedCatalog width)
    (next : Nat) (creation : Option (Bool × Descriptor width)) (spec : Spec width)
    (hlen : seeds.length=next) (hc : Coordinates seeds specs) :
    Coordinates (seeds++[spec.2]) (recordSpecs next creation spec specs) := by
  intro epoch actual he
  cases creation with
  | none => exact append_get seeds spec.2 actual.2 epoch (hc epoch actual he)
  | some value =>
    by_cases hn : epoch=next
    · simp only [recordSpecs,hn,ite_true] at he
      have hs : spec=actual:=Option.some.inj he
      subst actual
      rw [hn,←hlen]
      exact append_last seeds spec.2
    · simp only [recordSpecs,hn,ite_false] at he
      exact append_get seeds spec.2 actual.2 epoch (hc epoch actual he)

theorem collect_coordinates {width : Nat} (limit : Word width) (next : Nat)
    (state : WordHashArenaMode.State width) (specs : SeedCatalog width)
    (inputs : List (WordHashSeededRequest.Input width)) (seeds : List (Seed width))
    (hlen : seeds.length=next) (hc : Coordinates seeds specs) :
    Coordinates (seeds++inputs.map (fun input=>input.2.2)) (collectSpecs limit next state specs inputs) := by
  induction inputs generalizing next state specs seeds with
  | nil => simpa only [List.map_nil,List.append_nil,collectSpecs] using hc
  | cons input rest ih =>
    rcases input with ⟨edit,bits,seed⟩
    have hr:=record_coordinates seeds specs next (WordHashWordEpochHistory.wordBirth limit state (make bits seed)) (bits,seed) hlen hc
    have ht:=ih (next+1) (WordHashWordPreparation.step limit state edit (make bits seed)).state
      (recordSpecs next (WordHashWordEpochHistory.wordBirth limit state (make bits seed)) (bits,seed) specs) (seeds++[seed])
      (by simp only [List.length_append,List.length_cons,List.length_nil,hlen]) hr
    simpa only [collectSpecs,List.map_cons,List.append_assoc,List.cons_append,List.nil_append] using ht

theorem initial_coordinates {width : Nat} (seed : Seed width) : Coordinates [seed] (initialSpecs seed) := by
  intro epoch spec he
  by_cases hz : epoch=0
  · simp only [initialSpecs,hz,ite_true] at he
    have hs : (2,seed)=spec:=Option.some.inj he
    subst spec
    rw [hz]
    rfl
  · simp only [initialSpecs,hz,ite_false] at he;cases he

theorem trace_seeds {width : Nat} (hw : 0<width) (limit : Word width) (state : WordHashArenaMode.State width)
    (fixed : WordHashSeedFixed.Fixed width) (inputs : List (WordHashSeedProducerHistory.Input width)) :
    (WordHashSeedFixed.fixedTrace hw limit state fixed inputs).map (fun input=>input.2.2)=
      inputs.map (fun input=>sample hw input.2) := by
  induction inputs generalizing state fixed with
  | nil => rfl
  | cons input rest ih =>
    rcases input with ⟨edit,raw⟩
    simp only [WordHashSeedFixed.fixedTrace,List.map_cons]
    rw [ih]

theorem zip_seeds {width : Nat} (hw : 0<width) (edits : List (Edit width)) (draws : List (Word width))
    (hlen : draws.length=edits.length) :
    (edits.zip draws).map (fun input=>sample hw input.2)=draws.map (sample hw) := by
  induction edits generalizing draws with
  | nil => cases draws <;> simp_all
  | cons edit rest ih =>
    cases draws with
    | nil => simp only [List.length_nil,List.length_cons] at hlen;omega
    | cons raw tail =>
      have hh:=ih tail (by simp only [List.length_cons] at hlen;omega)
      simpa only [List.zip_cons_cons,List.map_cons] using congrArg (fun rest=>sample hw raw::rest) hh

theorem actual_coordinates {width : Nat} (hw : 0<width) (limit : Word width) (state : WordHashArenaMode.State width)
    (initialRaw : Word width) (edits : List (Edit width)) (draws : List (Word width)) (hlen : draws.length=edits.length) :
    Coordinates ((initialRaw::draws).map (sample hw))
      (collectSpecs limit 1 state (initialSpecs (sample hw initialRaw))
        (WordHashSeedFixed.fixedTrace hw limit state (WordHashSeedFixed.initialFixed hw (sample hw initialRaw)) (edits.zip draws))) := by
  have hc:=collect_coordinates limit 1 state (initialSpecs (sample hw initialRaw))
    (WordHashSeedFixed.fixedTrace hw limit state (WordHashSeedFixed.initialFixed hw (sample hw initialRaw)) (edits.zip draws))
    [sample hw initialRaw] rfl (initial_coordinates (sample hw initialRaw))
  rw [trace_seeds,zip_seeds hw edits draws hlen] at hc
  exact hc

theorem initialized_call_coordinates {width : Nat} (hw : 0<width) (limit : Word width)
    (memory : Word width → Word width) (initialRaw : Word width) (edits : List (Edit width))
    (draws : List (Word width)) (hlen : draws.length=edits.length)
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ state,WordHashArenaInitialized.initial limit.val memory (initialHash (sample hw initialRaw))=some state ∧
      ∀ entry∈WordHashActualCallSkeleton.entries hw limit state initialRaw edits draws,
        ∃ spec,((initialRaw::draws).map (sample hw))[entry.1]?=some spec.2 ∧ Matches spec ⟨entry.2.cap,entry.2.hash⟩ := by
  obtain ⟨state,hi,hrep,hdrive,htarget,hcatalog,hbindings,hcost,hcount⟩:=
    WordHashSeedFixed.initialized_fixed hw limit memory initialRaw (edits.zip draws) hl hspace
  have hc:=actual_coordinates hw limit state initialRaw edits draws hlen
  refine ⟨state,hi,?_⟩
  intro entry he
  obtain ⟨spec,hs,hm⟩:=hbindings entry he
  exact ⟨spec,hc entry.1 spec hs,hm⟩

theorem matches_bits {width : Nat} (left right : Spec width) (ld rd : Descriptor width)
    (hl : Matches left ld) (hr : Matches right rd) (hc : ld.cap=rd.cap) : left.1=right.1 := by
  obtain ⟨lg,lc,lh⟩:=hl
  obtain ⟨rg,rc,rh⟩:=hr
  have hp : 2^left.1=2^right.1:=lc.symm.trans (hc.trans rc)
  have hle:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq hp)
  have hge:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_eq hp.symm)
  omega

theorem initialized_entry_count {width : Nat} (hw : 0<width) (limit : Word width)
    (memory : Word width → Word width) (initialRaw : Word width) (state : WordHashArenaMode.State width)
    (edits : List (Edit width)) (draws : List (Word width)) (hlen : draws.length=edits.length)
    (hl : 4≤limit.val) (hspace : 14*limit.val+7<2^width)
    (hi : WordHashArenaInitialized.initial limit.val memory (initialHash (sample hw initialRaw))=some state) :
    (WordHashActualCallSkeleton.entries hw limit state initialRaw edits draws).length≤10*edits.length := by
  obtain ⟨other,hi',hrep,hdrive,htarget,hcatalog,hbindings,hcost,hcount⟩:=
    WordHashSeedFixed.initialized_fixed hw limit memory initialRaw (edits.zip draws) hl hspace
  have he : other=state:=Option.some.inj (hi'.symm.trans hi)
  subst other
  have hp:=congrArg List.length (WordHashActualCallSkeleton.entries_projection hw limit state initialRaw edits draws)
  simp only [List.length_map] at hp
  rw [hp]
  simpa only [WordHashActualCallSkeleton.requests,List.length_zip,hlen,Nat.min_self] using hcount

theorem initialized_indexed_coordinates {width : Nat} (hw : 0<width) (limit : Word width)
    (lm rm : Word width → Word width) (li ri : Word width) (edits : List (Edit width))
    (left right : List (Word width)) (hl : left.length=edits.length) (hr : right.length=edits.length)
    (hlimit : 4≤limit.val) (hspace : 14*limit.val+7<2^width) :
    ∃ ls rs,WordHashArenaInitialized.initial limit.val lm (initialHash (sample hw li))=some ls ∧
      WordHashArenaInitialized.initial limit.val rm (initialHash (sample hw ri))=some rs ∧
      ∀ index,index<(WordHashActualCallSkeleton.entries hw limit ls li edits left).length →
        ∃ l r lspec rspec,
          (WordHashActualCallSkeleton.entries hw limit ls li edits left)[index]?=some l ∧
          (WordHashActualCallSkeleton.entries hw limit rs ri edits right)[index]?=some r ∧
          l.1=r.1 ∧ WordHashWordCallContext.Related l.2 r.2 ∧
          ((li::left).map (sample hw))[l.1]?=some lspec.2 ∧ Matches lspec ⟨l.2.cap,l.2.hash⟩ ∧
          ((ri::right).map (sample hw))[r.1]?=some rspec.2 ∧ Matches rspec ⟨r.2.cap,r.2.hash⟩ ∧
          lspec.1=rspec.1 ∧ l.1<edits.length+1 := by
  obtain ⟨ls,rs,hli,hri,hm⟩:=WordHashActualCallSkeleton.initialized_matched hw limit lm rm li ri edits left right hl hr hlimit hspace
  obtain ⟨ls',hli',hcl⟩:=initialized_call_coordinates hw limit lm li edits left hl hlimit hspace
  obtain ⟨rs',hri',hcr⟩:=initialized_call_coordinates hw limit rm ri edits right hr hlimit hspace
  have hel : ls'=ls:=Option.some.inj (hli'.symm.trans hli)
  have her : rs'=rs:=Option.some.inj (hri'.symm.trans hri)
  subst ls';subst rs'
  refine ⟨ls,rs,hli,hri,?_⟩
  intro index hi
  obtain ⟨l,r,hle,hre,hepoch,hrel⟩:=WordHashActualCallSkeleton.matched_index _ _ hm index hi
  obtain ⟨lspec,hlcoord,hlmatch⟩:=hcl l (List.mem_of_getElem? hle)
  obtain ⟨rspec,hrcoord,hrmatch⟩:=hcr r (List.mem_of_getElem? hre)
  have hb:=(List.getElem?_eq_some_iff.mp hlcoord).1
  have hbound : l.1<edits.length+1:=by
    simpa only [List.length_map,List.length_cons,hl,Nat.add_comm] using hb
  exact ⟨l,r,lspec,rspec,hle,hre,hepoch,hrel,hlcoord,hlmatch,hrcoord,hrmatch,
    matches_bits lspec rspec _ _ hlmatch hrmatch hrel.2.2.1,hbound⟩

theorem sum_swap (left right : Nat) (cost : Nat → Nat → Nat) :
    FiniteHashSums.total left (fun a=>FiniteHashSums.total right (cost a))=
      FiniteHashSums.total right (fun b=>FiniteHashSums.total left (fun a=>cost a b)) := by
  induction left generalizing cost with
  | zero => simp only [FiniteHashSums.total_zero,FiniteHashSums.total_constant,Nat.mul_zero]
  | succ left ih =>
    rw [FiniteHashSums.total_succ,ih,←FiniteHashSums.total_add]
    apply FiniteHashSums.total_congr
    intro b hb
    exact (FiniteHashSums.total_succ left (fun a=>cost a b)).symm

theorem product_append (alphabet before after : Nat) (cost : List Nat → Nat) :
    FiniteRawProduct.total alphabet (before+after) cost=
      FiniteRawProduct.total alphabet before (fun first=>FiniteRawProduct.total alphabet after (fun last=>cost (first++last))) := by
  induction before generalizing cost with
  | zero => rw [Nat.zero_add];rfl
  | succ before ih =>
    simp only [Nat.succ_add,FiniteRawProduct.total]
    apply FiniteHashSums.total_congr
    intro head hh
    exact ih (fun rest=>cost (head::rest))

theorem product_sum_swap (alphabet draws : Nat) (cost : List Nat → Nat → Nat) :
    FiniteRawProduct.total alphabet draws (fun world=>FiniteHashSums.total alphabet (cost world))=
      FiniteHashSums.total alphabet (fun value=>FiniteRawProduct.total alphabet draws (fun world=>cost world value)) := by
  induction draws generalizing cost with
  | zero => rfl
  | succ draws ih =>
    change FiniteHashSums.total alphabet (fun head=>FiniteRawProduct.total alphabet draws
      (fun tail=>FiniteHashSums.total alphabet (fun value=>cost (head::tail) value)))=_
    calc
      _ = FiniteHashSums.total alphabet (fun head=>FiniteHashSums.total alphabet
          (fun value=>FiniteRawProduct.total alphabet draws (fun tail=>cost (head::tail) value))) := by
        apply FiniteHashSums.total_congr
        intro head hh
        exact ih (fun tail value=>cost (head::tail) value)
      _ = _ := sum_swap alphabet alphabet (fun head value=>FiniteRawProduct.total alphabet draws (fun tail=>cost (head::tail) value))

theorem coordinate_split (alphabet before after : Nat) (cost : List Nat → Nat) :
    FiniteRawProduct.total alphabet (before+(1+after)) cost=
      FiniteHashSums.total alphabet (fun selected=>FiniteRawProduct.total alphabet before
        (fun first=>FiniteRawProduct.total alphabet after (fun last=>cost (first++selected::last)))) := by
  rw [product_append,Nat.one_add]
  change FiniteRawProduct.total alphabet before (fun first=>FiniteHashSums.total alphabet
    (fun selected=>FiniteRawProduct.total alphabet after (fun last=>cost (first++selected::last))))=_
  exact product_sum_swap alphabet before (fun first selected=>FiniteRawProduct.total alphabet after (fun last=>cost (first++selected::last)))

end DynamicLexBFS.WordHashActualEpochCoordinates
