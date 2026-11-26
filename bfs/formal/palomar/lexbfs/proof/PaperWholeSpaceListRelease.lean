module
public import PaperWholeSpaceEntryHeapBound

@[expose] public section

/-! D4 / LEX:complexity:certificate_space. Release a detached slot in the
standard indexed list model. Unlink edits neighbors. The two erases release
the removed slot's own fields after detachment. The program uses its handle
directly, with no walk of the dictionary or scan of the live list. -/
namespace DynamicLexBFS.PaperWholeSpaceListRelease
open PaperHashBuckets PaperHashChain PaperRequestProgram PaperRequestBind
open PaperIndexedWordModel

def clearFields (heap : IndexedLinks.Heap Nat) (base : Option Nat) (slot : Nat) : IndexedLinks.Heap Nat :=
  set (set heap false slot (base.getD slot)) true slot (base.getD slot)

def release (width bits row slot : Nat) : Program width Unit :=
  .ask (.erase (getKey width bits row false slot)) 64 (fun _ =>
    .ask (.erase (getKey width bits row true slot)) 64 (fun _ => .halt () 0))

def retire (width bits row : Nat) (base : Option Nat) (slot : Nat) : Program width Unit :=
  bind (PaperIndexedWordProgram.unlink width bits row base slot) (fun _ => release width bits row slot)

def Owned (bits row : Nat) (live : List Nat) (records : List Entry) : Prop :=
  ∀ back slot, slot < 2^bits → slot ∉ live →
    lookup records (PaperWordKeys.pack bits (tag back) row slot) = none

def keys (bits row : Nat) (live : List Nat) : List Nat :=
  live.map (PaperWordKeys.pack bits (tag false) row) ++
    live.map (PaperWordKeys.pack bits (tag true) row)

end DynamicLexBFS.PaperWholeSpaceListRelease
