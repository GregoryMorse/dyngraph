module
public import WordHashScalarLanguage

@[expose] public section


set_option autoImplicit false

namespace DynamicLexBFS.WordHashScalarStep
open WordHashScalarLanguage WordHashLookupPacket

def setControl (value : Nat) : Code := .assign .control (.immediate value)
def isZero (register : Reg) : Test := .equal (.register register) (.immediate 0)
def missing : Code := .sequence (setControl 6) (.assign .nodeTag (.immediate 0))
def base : Expr := .multiply (.immediate 4) (.subtract (.register .cursor) (.immediate 1))
def cell (offset : Nat) : Expr := .load (.add base (.immediate offset))

def loadCode : Code :=
  .branch (isZero .cursor) missing
    (.branch (.less .count (.register .cursor)) missing
      (.branch (.equal (cell 0) (.immediate 0)) missing
        (.sequence (setControl 3)
          (.sequence (.assign .nodeTag (.immediate 1))
            (.sequence (.assign .key (cell 1))
              (.sequence (.assign .value (cell 2)) (.assign .next (cell 3))))))))

def fuelCode : Code := .branch (isZero .fuel) (setControl 6) (setControl 1)
def nullCode : Code := .branch (isZero .cursor) (setControl 6) (setControl 2)
def compareCode : Code := .branch (isZero .nodeTag) (setControl 6)
  (.branch (.equal (.register .key) (.register .query)) (setControl 4) (setControl 5))
def valueCode : Code := .branch (isZero .nodeTag)
  (.sequence (setControl 6) (.assign .answerTag (.immediate 0)))
  (.sequence (setControl 6)
    (.sequence (.assign .answerTag (.immediate 1)) (.assign .answer (.register .value))))
def nextCode : Code := .branch (isZero .nodeTag) (setControl 6)
  (.sequence (setControl 0)
    (.sequence (.assign .fuel (.subtract (.register .fuel) (.immediate 1)))
      (.sequence (.assign .cursor (.register .next)) (.assign .nodeTag (.immediate 0)))))

def code : Code :=
  .branch (.equal (.register .control) (.immediate 0)) fuelCode
    (.branch (.equal (.register .control) (.immediate 1)) nullCode
      (.branch (.equal (.register .control) (.immediate 2)) loadCode
        (.branch (.equal (.register .control) (.immediate 3)) compareCode
          (.branch (.equal (.register .control) (.immediate 4)) valueCode
            (.branch (.equal (.register .control) (.immediate 5)) nextCode .skip)))))

theorem dispatch (width : Nat) (input : Input width) (state : Packet width) (hw : 7<2^width) :
    exec input code state=
      match pc state.pc.val with
      | .fuel => exec input fuelCode state
      | .null => exec input nullCode state
      | .load => exec input loadCode state
      | .compare => exec input compareCode state
      | .value => exec input valueCode state
      | .next => exec input nextCode state
      | .done => state := by
  have hc : ∀ value,value≤6 → (word width value).val=value := by intro value hb;apply word_value;omega
  simp only [code,exec,test,eval,WordHashScalarLanguage.get,hc 0 (by omega),hc 1 (by omega),hc 2 (by omega),
    hc 3 (by omega),hc 4 (by omega),hc 5 (by omega),decide_eq_true_eq,pc]
  by_cases h0 : state.pc.val=0
  · simp only [h0,ite_true]
  · simp only [h0,ite_false]
    by_cases h1 : state.pc.val=1
    · simp only [h1,ite_true]
    · simp only [h1,ite_false]
      by_cases h2 : state.pc.val=2
      · simp only [h2,ite_true]
      · simp only [h2,ite_false]
        by_cases h3 : state.pc.val=3
        · simp only [h3,ite_true]
        · simp only [h3,ite_false]
          by_cases h4 : state.pc.val=4
          · simp only [h4,ite_true]
          · simp only [h4,ite_false]
            by_cases h5 : state.pc.val=5
            · simp only [h5,ite_true]
            · simp only [h5,ite_false]

theorem load_equivalent (width : Nat) (input : Input width) (state : Packet width)
    (hw : 7<2^width) (hn : input.count.val=input.data.size/4) :
    exec input loadCode state=
      match WordHashPackedArray.read width input.data state.cursor with
      | none => {state with pc:=word width 6,nodeTag:=word width 0}
      | some node => {state with pc:=word width 3,nodeTag:=word width 1,key:=node.key,value:=node.value,next:=node.next} := by
  have hc : ∀ value,value≤6 → (word width value).val=value := by intro value hb;apply word_value;omega
  have hp : (word width (state.cursor.val-1)).val=state.cursor.val-1 := by
    apply word_value;have h := state.cursor.isLt;omega
  simp only [loadCode,missing,setControl,isZero,exec,test,eval,WordHashScalarLanguage.get,put,cell,base,
    hc 0 (by omega),hc 1 (by omega),hc 2 (by omega),hc 3 (by omega),hc 4 (by omega),hn,hp,decide_eq_true_eq,
    WordHashPackedArray.read]
  by_cases hz : state.cursor.val=0
  · simp only [hz,ite_true,true_or]
  · simp only [hz,ite_false,false_or]
    by_cases hb : input.data.size/4<state.cursor.val
    · simp only [hb,ite_true]
    · simp only [hb,ite_false,Nat.add_zero]
      have hz' : (word width (word width (4*(state.cursor.val-1))).val).val=
          (word width (4*(state.cursor.val-1))).val :=
        word_value width _ (word width (4*(state.cursor.val-1))).isLt
      simp only [hz']
      split <;> rfl

theorem equivalent (width : Nat) (input : Input width) (state : Packet width)
    (hw : 7<2^width) (hn : input.count.val=input.data.size/4) :
    exec input code state=WordHashLookupPacketExec.step (WordHashPackedArray.read width input.data) state := by
  have hc : ∀ value,value≤6 → (word width value).val=value := by intro value hb;apply word_value;omega
  rw [dispatch width input state hw]
  cases hp : pc state.pc.val <;> simp only [WordHashLookupPacketExec.step,hp]
  case fuel => simp only [fuelCode,isZero,setControl,exec,test,eval,WordHashScalarLanguage.get,put,hc 0 (by omega),decide_eq_true_eq]
  case null => simp only [nullCode,isZero,setControl,exec,test,eval,WordHashScalarLanguage.get,put,hc 0 (by omega),decide_eq_true_eq]
  case load => exact load_equivalent width input state hw hn
  case compare =>
    simp only [compareCode,isZero,setControl,exec,test,eval,WordHashScalarLanguage.get,put,hc 0 (by omega),decide_eq_true_eq]
    change (if state.nodeTag.val=0 then {state with pc:=word width 6}
      else if decide (state.key.val=state.query.val) then {state with pc:=word width 4}
      else {state with pc:=word width 5})=
      (if state.nodeTag.val=0 then {state with pc:=word width 6}
      else if state.key.val=state.query.val then {state with pc:=word width 4}
      else {state with pc:=word width 5})
    simp only [decide_eq_true_eq]
  case value =>
    simp only [valueCode,isZero,setControl,exec,test,eval,WordHashScalarLanguage.get,put,hc 0 (by omega),decide_eq_true_eq]
  case next =>
    simp only [nextCode,isZero,setControl,exec,test,eval,WordHashScalarLanguage.get,put,hc 0 (by omega),hc 1 (by omega),decide_eq_true_eq]

theorem bound_value : bound code=126 := by decide

theorem cost_bound (width : Nat) (input : Input width) (state : Packet width) :
    cost input code state≤126 := by
  rw [←bound_value]
  exact WordHashScalarLanguage.cost_bound width input code state

end DynamicLexBFS.WordHashScalarStep
