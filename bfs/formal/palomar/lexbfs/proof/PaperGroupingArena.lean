module
public import PaperMachineWordLoop

@[expose] public section

/-! Local three-word scratch records: value, optional-next flag, next index.
The functional heap is indexed RAM semantics, not a dictionary payload.
Each constructor/read/free below receives an explicit fixed scalar charge. -/
namespace DynamicLexBFS.PaperGroupingArena
open PaperVerifierMeter

abbrev Heap := Nat → Option (Nat × Option Nat)

def put (heap : Heap) (i : Nat) (node : Nat × Option Nat) : Heap :=
  fun q => if q=i then some node else heap q

inductive Chain (heap : Heap) : Nat → Option Nat → List Nat → Prop where
  | nil (bound : Nat) : Chain heap bound none []
  | cons {bound i v tail vs} (hi : i<bound) (node : heap i=some (v,tail))
      (rest : Chain heap i tail vs) : Chain heap bound (some i) (v::vs)

structure Arena where
  heap : Heap
  next : Nat
  keys : List Nat

def empty : Arena := ⟨fun _ => none,0,[]⟩

def pushed (arena : Arena) (v cell : Nat) (head : Option Nat) : Arena :=
  ⟨put arena.heap arena.next (v,head),arena.next+1,if head.isSome then arena.keys else cell::arena.keys⟩

def Closed (bits : Nat) (arena : Arena) : Prop :=
  ∀ i node,i<arena.next → arena.heap i=some node →
    node.1<2^bits ∧ ∀ j,node.2=some j → j<i

theorem chain_head {heap : Heap} {bound : Nat} {head : Option Nat} {xs : List Nat}
    (hc : Chain heap bound head xs) : ∀ i,head=some i → i<bound := by
  cases hc with
  | nil => intro i he;cases he
  | cons hi node rest => intro i he;cases he;exact hi

theorem chain_length {heap : Heap} {bound : Nat} {head : Option Nat} {xs : List Nat}
    (hc : Chain heap bound head xs) : xs.length≤bound := by
  induction hc with
  | nil => exact Nat.zero_le _
  | cons hi node rest ih => simp only [List.length_cons];omega

theorem chain_mono {heap : Heap} {bound bigger : Nat} {head : Option Nat} {xs : List Nat}
    (hc : Chain heap bound head xs) (hb : bound≤bigger) : Chain heap bigger head xs := by
  cases hc with
  | nil => exact .nil bigger
  | cons hi node rest => exact .cons (by omega) node rest

theorem chain_fresh {heap : Heap} {bound fresh : Nat} {head : Option Nat} {xs : List Nat}
    (hc : Chain heap bound head xs) (hf : bound≤fresh) (node : Nat × Option Nat) :
    Chain (put heap fresh node) bound head xs := by
  induction hc with
  | nil => exact .nil _
  | @cons bound i v tail vs hi entry rest ih =>
    refine .cons hi ?_ (ih (by omega))
    change (if i=fresh then some node else heap i)=some (v,tail)
    rw [ite_eq_right (by omega : i≠fresh)]
    exact entry

theorem pushed_chain (arena : Arena) (v cell : Nat) (head : Option Nat) (xs : List Nat)
    (hc : Chain arena.heap arena.next head xs) :
    Chain (pushed arena v cell head).heap (pushed arena v cell head).next (some arena.next) (v::xs) := by
  exact .cons (by change arena.next<arena.next+1;omega) (by simp only [pushed,put,ite_true]) (chain_fresh hc (Nat.le_refl _) (v,head))

theorem empty_closed (bits : Nat) : Closed bits empty := by intro i node hi;cases hi

theorem pushed_closed (bits : Nat) (arena : Arena) (v cell : Nat) (head : Option Nat)
    (hc : Closed bits arena) (hv : v<2^bits) (hh : ∀ i,head=some i → i<arena.next) :
    Closed bits (pushed arena v cell head) := by
  intro i node hi he
  by_cases h : i=arena.next
  · subst i
    have hn : (v,head)=node := Option.some.inj (by simpa only [pushed,put,ite_true] using he)
    cases hn
    exact ⟨hv,hh⟩
  · have hold : i<arena.next := by change i<arena.next+1 at hi;omega
    apply hc i node hold
    simpa only [pushed,put,ite_eq_right h] using he

def walk (heap : Heap) : Nat → Option Nat → List Nat → Result (List Nat)
  | 0,_,acc => ⟨acc,64,0⟩
  | _+1,none,acc => ⟨acc,64,0⟩
  | fuel+1,some i,acc =>
      match heap i with
      | none => ⟨acc,64,0⟩
      | some (v,tail) =>
          let out := walk heap fuel tail (v::acc)
          ⟨out.value,out.words+64,out.requests⟩

theorem walk_correct (heap : Heap) (bound fuel : Nat) (head : Option Nat) (xs acc : List Nat)
    (hc : Chain heap bound head xs) (hf : bound≤fuel) :
    (walk heap fuel head acc).value=xs.reverse++acc ∧
    (walk heap fuel head acc).words=64*(xs.length+1) ∧ (walk heap fuel head acc).requests=0 := by
  induction hc generalizing fuel acc with
  | nil => cases fuel <;> exact ⟨rfl,rfl,rfl⟩
  | @cons bound i v tail vs hi node rest ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have ht := ih fuel (v::acc) (by omega)
      refine ⟨?_,?_,?_⟩
      · simpa only [walk,node,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append] using ht.1
      · simp only [walk,node,List.length_cons]
        have hw := ht.2.1
        omega
      · simpa only [walk,node] using ht.2.2

def release (width : Nat) : Nat → PaperRequestProgram.Program width Unit
  | 0 => .halt () 64
  | n+1 => PaperRequestBind.charge 64 (release width n)

theorem release_meaning (width n : Nat) (c : PaperLinearCursor.Cursor) (records : List PaperHashBuckets.Entry) :
    PaperRequestProgram.meaning (release width n) c records=⟨(),records,c,64*(n+1),0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [release,PaperRequestBind.meaning_charge,ih];congr 1

end DynamicLexBFS.PaperGroupingArena
