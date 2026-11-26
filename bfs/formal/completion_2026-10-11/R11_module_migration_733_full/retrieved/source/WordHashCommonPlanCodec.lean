module
public import WordHashCommonROMLayout

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonPlanCodec
open WordHashLookupPacket (word)
open WordHashCommonLayout (Layout width)
open WordHashCommonLoaderPlan (Op Target step event)
open WordHashCommonCode (Fields pack)

def targetIndex : Target → Nat
  | .x => 0 | .y => 1 | .z => 2

def decodeTarget : Nat → Target
  | 1 => .y | 2 => .z | _ => .x

theorem target_roundtrip (target : Target) : decodeTarget (targetIndex target)=target := by cases target <;> rfl

theorem target_value (layout : Layout) (target : Target) :
    (word (width layout) (targetIndex target)).val=targetIndex target := by
  apply WordHashCommonCode.small_value
  cases target <;> decide

def encode (layout : Layout) : Op → Fields layout
  | .literal target value => pack layout 1 (word _ (targetIndex target)) (word _ value) (word _ 0) (word _ 0) (word _ 0)
  | .base target => pack layout 2 (word _ (targetIndex target)) (word _ 0) (word _ 0) (word _ 0) (word _ 0)
  | .mask target => pack layout 3 (word _ (targetIndex target)) (word _ 0) (word _ 0) (word _ 0) (word _ 0)
  | .add target => pack layout 4 (word _ (targetIndex target)) (word _ 0) (word _ 0) (word _ 0) (word _ 0)
  | .bitAnd target => pack layout 5 (word _ (targetIndex target)) (word _ 0) (word _ 0) (word _ 0) (word _ 0)
  | .store => pack layout 6 (word _ 0) (word _ 0) (word _ 0) (word _ 0) (word _ 0)

def decode {layout : Layout} (fields : Fields layout) : Op :=
  match fields.tag.val with
  | 1 => .literal (decodeTarget fields.a.val) fields.b.val
  | 2 => .base (decodeTarget fields.a.val)
  | 3 => .mask (decodeTarget fields.a.val)
  | 4 => .add (decodeTarget fields.a.val)
  | 5 => .bitAnd (decodeTarget fields.a.val)
  | _ => .store

def normalize (layout : Layout) : Op → Op
  | .literal target value => .literal target (word (width layout) value).val
  | op => op

theorem decode_encode (layout : Layout) (op : Op) : decode (encode layout op)=normalize layout op := by
  have h1:=WordHashCommonCode.small_value layout 1 (by decide)
  have h2:=WordHashCommonCode.small_value layout 2 (by decide)
  have h3:=WordHashCommonCode.small_value layout 3 (by decide)
  have h4:=WordHashCommonCode.small_value layout 4 (by decide)
  have h5:=WordHashCommonCode.small_value layout 5 (by decide)
  have h6:=WordHashCommonCode.small_value layout 6 (by decide)
  cases op <;> simp only [encode,pack,decode,normalize,h1,h2,h3,h4,h5,h6,target_value,target_roundtrip]

theorem normalized_step (layout : Layout) (op : Op) (state : WordHashCommonMetadataMachine.State layout) :
    step (normalize layout op) state=step op state := by
  cases op <;> simp only [normalize,step,WordHashCommonColdWords.word_eta]

theorem normalized_event (layout : Layout) (op : Op) : event (normalize layout op)=event op := by cases op <;> rfl

theorem decoded_step (layout : Layout) (op : Op) (state : WordHashCommonMetadataMachine.State layout) :
    step (decode (encode layout op)) state=step op state := by rw [decode_encode,normalized_step]

def descriptors : Op → WordHashCommonGeneratedInstall.Fields
  | .literal target value => WordHashCommonGeneratedInstall.pack 1 (.scalar (targetIndex target)) (.scalar value) (.scalar 0) (.scalar 0) (.scalar 0)
  | .base target => WordHashCommonGeneratedInstall.pack 2 (.scalar (targetIndex target)) (.scalar 0) (.scalar 0) (.scalar 0) (.scalar 0)
  | .mask target => WordHashCommonGeneratedInstall.pack 3 (.scalar (targetIndex target)) (.scalar 0) (.scalar 0) (.scalar 0) (.scalar 0)
  | .add target => WordHashCommonGeneratedInstall.pack 4 (.scalar (targetIndex target)) (.scalar 0) (.scalar 0) (.scalar 0) (.scalar 0)
  | .bitAnd target => WordHashCommonGeneratedInstall.pack 5 (.scalar (targetIndex target)) (.scalar 0) (.scalar 0) (.scalar 0) (.scalar 0)
  | .store => WordHashCommonGeneratedInstall.pack 6 (.scalar 0) (.scalar 0) (.scalar 0) (.scalar 0) (.scalar 0)

theorem descriptors_correct (layout : Layout) (op : Op) :
    WordHashCommonGeneratedInstall.fieldsMeaning layout (descriptors op)=encode layout op := by cases op <;> rfl

def rawField (op : Op) (index : Nat) : Nat :=
  match op,index with
  | .literal _ _,0 => 1
  | .base _,0 => 2
  | .mask _,0 => 3
  | .add _,0 => 4
  | .bitAnd _,0 => 5
  | .store,0 => 6
  | .literal target _,1 | .base target,1 | .mask target,1 | .add target,1 | .bitAnd target,1 => targetIndex target
  | .literal _ value,2 => value
  | _,_ => 0

theorem field_correct (layout : Layout) (op : Op) (index : Nat) :
    word (width layout) (rawField op index)=WordHashCommonInstall.field (encode layout op) index := by
  cases op <;> cases index with
  | zero => rfl
  | succ n => cases n with
    | zero => rfl
    | succ n => cases n with
      | zero => rfl
      | succ n => cases n with
        | zero => rfl
        | succ n => cases n with
          | zero => rfl
          | succ n => rfl

end DynamicLexBFS.WordHashCommonPlanCodec
