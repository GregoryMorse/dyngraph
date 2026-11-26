module
public import WordHashCommonCachedPlan

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonROMLayout
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (Layout width past privateWords Within Region)
open WordHashCommonRAM (Memory Typed Rep)

def layout (dataWidth budget : Nat) : Layout :=
  ⟨dataWidth,dataWidth+WordHashCommonFamily.codeCapacity+budget+200,
    WordHashCommonFamily.scratchCapacity,WordHashCommonFamily.codeCapacity⟩

def budget : Nat := 6*WordHashCommonPlanCatalogue.capacity+128

theorem extra_fits (cfg : Layout) (extra : Nat)
    (room : privateWords cfg+extra+2≤cfg.addressWidth+6*cfg.length+cfg.slots+100) :
    past cfg+extra<2^(width cfg) := by
  let need:=privateWords cfg+extra
  let pad:=cfg.addressWidth+6*cfg.length+cfg.slots+100
  have hp : need+2≤pad := room
  have small:=WordHashCompiledDispatch.power_room (need+1)
  have mono:=WordHashCommonWord.power_mono hp
  have he : need+1<2^pad := Nat.lt_of_lt_of_le small mono
  have pos:=Nat.two_pow_pos cfg.dataWidth
  have hm:=Nat.mul_lt_mul_of_pos_left he pos
  have base : 1≤2^cfg.dataWidth := by omega
  have hmul:=Nat.mul_le_mul_right need base
  simp only [Nat.one_mul] at hmul
  have hw : width cfg=cfg.dataWidth+pad := by dsimp only [width,pad];omega
  rw [WordHashCommonLayout.past_eq,hw,Nat.pow_add]
  change 2^cfg.dataWidth+privateWords cfg+extra<2^cfg.dataWidth*2^pad
  rw [Nat.add_assoc]
  change 2^cfg.dataWidth+need<2^cfg.dataWidth*2^pad
  rw [Nat.mul_add,Nat.mul_one] at hm
  omega

theorem reserved_fits (dataWidth reserved : Nat) :
    past (layout dataWidth reserved)+reserved<2^(width (layout dataWidth reserved)) := by
  apply extra_fits
  dsimp only [layout,privateWords]
  omega

theorem common_width (dataWidth reserved : Nat) :
    width (layout dataWidth reserved)=2*dataWidth+7*WordHashCommonFamily.codeCapacity+
      WordHashCommonFamily.scratchCapacity+reserved+300 := by
  dsimp only [layout,width]
  omega

theorem common_width_linear (dataWidth reserved : Nat) (positive : 0<dataWidth) :
    width (layout dataWidth reserved)≤
      (2+7*WordHashCommonFamily.codeCapacity+WordHashCommonFamily.scratchCapacity+reserved+300)*dataWidth := by
  have hm:=Nat.mul_le_mul_left (7*WordHashCommonFamily.codeCapacity+WordHashCommonFamily.scratchCapacity+reserved+300)
    (show 1≤dataWidth by omega)
  simp only [Nat.mul_one] at hm
  rw [common_width,show 2+7*WordHashCommonFamily.codeCapacity+WordHashCommonFamily.scratchCapacity+reserved+300=
    2+(7*WordHashCommonFamily.codeCapacity+WordHashCommonFamily.scratchCapacity+reserved+300) by omega,Nat.add_mul]
  omega

def address (dataWidth reserved offset : Nat) : Word (width (layout dataWidth reserved)) :=
  word (width (layout dataWidth reserved)) (past (layout dataWidth reserved)+offset)

theorem address_value (dataWidth reserved offset : Nat) (fits : offset<reserved) :
    (address dataWidth reserved offset).val=past (layout dataWidth reserved)+offset := by
  apply WordHashLookupPacket.word_value
  exact Nat.lt_trans (Nat.add_lt_add_left fits _) (reserved_fits dataWidth reserved)

theorem address_injective (dataWidth reserved left right : Nat) (hl : left<reserved) (hr : right<reserved)
    (same : address dataWidth reserved left=address dataWidth reserved right) : left=right := by
  have h:=congrArg (fun value : Word (width (layout dataWidth reserved))=>value.val) same
  rw [address_value dataWidth reserved left hl,address_value dataWidth reserved right hr] at h
  omega

theorem old_region_before (cfg : Layout) (region : Region) (target : Word (width cfg)) (h : Within cfg region target) :
    target.val<past cfg := by
  cases region <;>
    dsimp only [Within,WordHashCommonLayout.interval,past,WordHashCommonLayout.controlBase,
      WordHashCommonLayout.scratchBase,WordHashCommonLayout.registerBase,WordHashCommonLayout.codeBase] at h ⊢ <;> omega

theorem outside_old_region (dataWidth reserved offset : Nat) (fits : offset<reserved)
    (region : Region) (target : Word (width (layout dataWidth reserved)))
    (h : Within (layout dataWidth reserved) region target) : target≠address dataWidth reserved offset := by
  intro same
  have before:=old_region_before _ region target h
  have eqv:=congrArg (fun value : Word (width (layout dataWidth reserved))=>value.val) same
  rw [address_value dataWidth reserved offset fits] at eqv
  omega

theorem write_rep (dataWidth reserved offset : Nat) (fits : offset<reserved)
    (memory : Memory (layout dataWidth reserved)) (logical : Typed (layout dataWidth reserved))
    (h : Rep (layout dataWidth reserved) memory logical) (value : Word (width (layout dataWidth reserved))) :
    Rep (layout dataWidth reserved) (WordHashCommonRAM.write memory (address dataWidth reserved offset) value) logical := by
  constructor
  · intro a
    rw [WordHashCommonRAM.write_other _ _ _ _ (outside_old_region dataWidth reserved offset fits .heap _ (WordHashCommonRAM.data_within _ _))]
    exact h.heap a
  · intro location
    rw [WordHashCommonRAM.write_other _ _ _ _ (outside_old_region dataWidth reserved offset fits .registers _ (WordHashCommonLayout.register_within _ _))]
    exact h.registers location
  · intro index
    rw [WordHashCommonRAM.write_other _ _ _ _ (outside_old_region dataWidth reserved offset fits .scratch _ (WordHashCommonLayout.scratch_within _ _))]
    exact h.scratch index
  · rw [WordHashCommonRAM.write_other _ _ _ _ (outside_old_region dataWidth reserved offset fits .control _ (WordHashCommonLayout.control_within _ _ (by decide)))]
    exact h.pc

theorem source_fits (dataWidth reserved : Nat) (entry : WordHashCommonFamily.Entry) :
    WordHashCommonSource.size (WordHashCommonFamily.source entry)<2^(layout dataWidth reserved).addressWidth := by
  have old:=WordHashCommonFamily.source_fits dataWidth entry
  have hw : (WordHashCommonFamily.layout dataWidth).addressWidth≤(layout dataWidth reserved).addressWidth := by
    dsimp only [WordHashCommonFamily.layout,layout];omega
  exact Nat.lt_of_lt_of_le old (WordHashCommonWord.power_mono hw)

theorem emitter_address (dataWidth reserved offset : Nat) :
    WordHashCommonLayout.codeAddress (layout dataWidth reserved) (layout dataWidth reserved).length
      (79+(layout dataWidth reserved).slots+5+offset)=address dataWidth reserved offset := by
  apply congrArg (word (width (layout dataWidth reserved)))
  dsimp only [WordHashCommonLayout.codeAddress,address,past,WordHashCommonLayout.controlBase,
    WordHashCommonLayout.scratchBase,WordHashCommonLayout.registerBase]
  omega

end DynamicLexBFS.WordHashCommonROMLayout
