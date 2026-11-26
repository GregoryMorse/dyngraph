import WordHashPreparedBankEdges
import WordHashPreparedQueryCharge
set_option autoImplicit false
namespace DynamicLexBFS.WordHashPreparedBankQuery
open WordHashLookupPacket WordHashFlatControl
open WordHashPhysicalStack (State Rep)
open WordHashInteriorUnlinkCost (StackState)
open WordHashControlFrames (live)

attribute [local irreducible] WordHashPreparedBankEdges.unit WordHashPreparedQueryCharge.queryFactor
  WordHashPreparedLoops.queryProfile WordHashInteriorKernelCost.queryProfile WordHashInteriorBankCost.queryProfile

def queryProfile {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (key : Word width) (state : State width) : State width × Nat :=
  let ready:=WordHashPreparedBankEdges.hashedProfile limit frame destination scratch (live frame destination) key (word width 0) .value state
  let out:=WordHashPreparedLoops.queryProfile base ready.1
  let back:=WordHashPreparedBankEdges.returnProfile out.1
  (back.1,ready.2+out.2+back.2+6)

theorem query_erasure {width : Nat} (base : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (scratch : Packet width) (key : Word width) (state : State width) :
    (queryProfile base limit frame destination scratch key state).1=
      WordHashPhysicalBank.query base limit frame destination scratch key state := by
  simp only [queryProfile,WordHashPreparedBankEdges.hashed_erasure,WordHashPreparedLoops.query_erasure,
    WordHashPreparedBankEdges.return_erasure,WordHashPhysicalBank.query]

def factor : Nat := WordHashPreparedQueryCharge.queryFactor+2*WordHashPreparedBankEdges.unit+16

theorem factor_bounds : WordHashPreparedQueryCharge.queryFactor≤factor ∧ 2*WordHashPreparedBankEdges.unit+16≤factor := by
  unfold factor
  constructor <;> omega

theorem absorb_front (actual body reference : Nat)
    (h : actual≤WordHashPreparedQueryCharge.queryFactor*body+2*WordHashPreparedBankEdges.unit+16)
    (hb : body+1≤reference) : actual≤factor*reference := by
  have hm:=Nat.mul_le_mul_right body factor_bounds.1
  have ht:=Nat.mul_le_mul_left factor hb
  have hf:=factor_bounds.2
  simp only [Nat.mul_add,Nat.mul_one] at ht
  omega

theorem query_reference_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination) :
    (queryProfile base limit frame destination scratch key physical).2≤
      factor*(WordHashInteriorBankCost.queryProfile limit frame destination heap scratch key logical).2 := by
  let ready:=WordHashPreparedBankEdges.hashedProfile limit frame destination scratch (live frame destination) key (word width 0) .value physical
  let lready:=WordHashInteriorBankCost.hashedRaw limit frame destination heap scratch (live frame destination) key (word width 0) .value logical
  have hw:=WordHashPhysicalBank.layout_window base capacity limit frame destination geo
  have hr : Rep base capacity lready ready.1 := by
    dsimp only [ready];rw [WordHashPreparedBankEdges.hashed_erasure]
    exact WordHashPhysicalBank.hashed_refines base capacity limit frame destination heap scratch (live frame destination) key (word width 0) .value logical physical h hm
  have hc:=WordHashPhysicalBank.hashed_context limit frame destination heap scratch (live frame destination) key (word width 0) .value logical geo.literals hw.2.2
  have hbody:=WordHashPreparedQueryCharge.query_reference_charge base capacity _ _ _ _ lready ready.1 hr geo.fits hc hw.1 hw.2.1 (by have hh:=geo.literals;omega)
  have hfront:=WordHashPreparedBankEdges.hashed_uniform_charge limit frame destination scratch (live frame destination) key (word width 0) .value physical
  have hback:=WordHashPreparedBankEdges.return_uniform_charge (WordHashPreparedLoops.queryProfile base ready.1).1
  apply absorb_front _ (WordHashInteriorKernelCost.queryProfile lready).2 _ _
    (WordHashPhysicalBankCost.query_tail_bound limit frame destination heap scratch key logical)
  change ready.2+(WordHashPreparedLoops.queryProfile base ready.1).2+
    (WordHashPreparedBankEdges.returnProfile (WordHashPreparedLoops.queryProfile base ready.1).1).2+6≤_
  change ready.2≤WordHashPreparedBankEdges.unit at hfront
  omega

theorem query_correct_cost {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination) :
    Rep base capacity (WordHashInteriorBankCost.queryProfile limit frame destination heap scratch key logical).1
      (queryProfile base limit frame destination scratch key physical).1 ∧
    (queryProfile base limit frame destination scratch key physical).2≤factor*
      (WordHashInteriorBankCost.queryProfile limit frame destination heap scratch key logical).2 := by
  constructor
  · rw [←WordHashInteriorBankCost.query_erasure,query_erasure]
    exact WordHashPhysicalBank.query_refines base capacity limit frame destination heap scratch key logical physical h hm geo
  · exact query_reference_charge _ _ _ _ _ _ _ _ _ _ h hm geo

theorem query_word_charge {width : Nat} (base capacity : Nat) (limit : Word width) (frame : Frame width) (destination : Bool)
    (heap : Word width → Word width) (scratch : Packet width) (key : Word width) (logical : StackState width) (physical : State width)
    (h : Rep base capacity logical physical) (hm : ∀ a,WordHashPhysicalStack.outside base capacity a → logical.store.heap a=heap a)
    (geo : WordHashPhysicalBank.Layout base capacity limit frame destination) :
    (queryProfile base limit frame destination scratch key physical).2≤(factor*4096)*
      (WordHashABIBank.query limit frame destination heap scratch key).work := by
  have hp:=query_reference_charge base capacity limit frame destination heap scratch key logical physical h hm geo
  have ht:=Nat.mul_le_mul_left factor (WordHashInteriorBankCost.query_work limit frame destination heap scratch key logical)
  rw [←Nat.mul_assoc] at ht
  exact Nat.le_trans hp ht

end DynamicLexBFS.WordHashPreparedBankQuery
