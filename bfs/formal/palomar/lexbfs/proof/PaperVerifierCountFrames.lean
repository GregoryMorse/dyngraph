module
public import PaperVerifierWriteScope
public import PaperVerifierWordBag

@[expose] public section

namespace DynamicLexBFS.PaperVerifierCountFrames
open PaperHashBuckets PaperHashChain PaperWordKeys PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperVerifierWriteScope

theorem reset_writes {width : Nat} (bits tag owner : Nat) (L : List Nat)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits) (hb : ∀ v,v∈L → v<2^bits) :
    Writes (Region bits tag owner) (PaperVerifierWordReset.reset width bits tag owner L) := by
  induction L with
  | nil => exact True.intro
  | cons v vs ih =>
    exact ⟨action_region bits tag owner v (some 0) hw ht ho (hb v List.mem_cons_self),
      fun _ => ih (fun q hq => hb q (List.mem_cons_of_mem v hq))⟩

theorem both_writes {width : Nat} (bits tag owner : Nat) (C D : List Nat)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits)
    (hc : ∀ v,v∈C → v<2^bits) (hd : ∀ v,v∈D → v<2^bits) :
    Writes (Region bits tag owner) (PaperVerifierWordReset.both width bits tag owner C D) :=
  charge_writes _ _ _ (bind_writes _ _ _ (reset_writes bits tag owner C hw ht ho hc)
    (fun _ => reset_writes bits tag owner D hw ht ho hd))

theorem build_writes {width : Nat} (bits tag owner : Nat) (L : List Nat)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits) (hb : ∀ v,v∈L → v<2^bits) :
    Writes (Region bits tag owner) (PaperVerifierWordBuild.build width bits tag owner L) := by
  induction L with
  | nil => exact True.intro
  | cons v vs ih =>
    apply bind_writes _ _ _ (ih (fun q hq => hb q (List.mem_cons_of_mem v hq)))
    intro mass
    apply bind_writes _ _ _ (read_writes _ _ _ _ _)
    intro old
    exact bind_writes _ _ _ (write_writes bits tag owner v (some (old.getD 0+1)) hw ht ho (hb v List.mem_cons_self)) (fun _ => True.intro)

theorem consume_writes {width : Nat} (bits tag owner mass : Nat) (L : List Nat)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits) (hb : ∀ v,v∈L → v<2^bits) :
    Writes (Region bits tag owner) (PaperVerifierWordConsume.consume width bits tag owner mass L) := by
  induction L generalizing mass with
  | nil => exact True.intro
  | cons v vs ih =>
    apply bind_writes _ _ _ (read_writes _ _ _ _ _)
    intro old
    by_cases hz : old.getD 0=0
    · simp only [ite_eq_left hz,Writes]
    · simp only [ite_eq_right hz]
      exact bind_writes _ _ _ (write_writes bits tag owner v (some (old.getD 0-1)) hw ht ho (hb v List.mem_cons_self))
        (fun _ => charge_writes _ _ _ (ih (mass-1) (fun q hq => hb q (List.mem_cons_of_mem v hq))))

theorem bag_writes {width : Nat} (bits tag owner : Nat) (C D : List Nat)
    (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits)
    (hc : ∀ v,v∈C → v<2^bits) (hd : ∀ v,v∈D → v<2^bits) :
    Writes (Region bits tag owner) (PaperVerifierWordBag.check width bits tag owner C D) :=
  charge_writes _ _ _ (bind_writes _ _ _ (both_writes bits tag owner C D hw ht ho hc hd)
    (fun _ => bind_writes _ _ _ (build_writes bits tag owner C hw ht ho hc)
      (fun mass => consume_writes bits tag owner mass D hw ht ho hd)))

theorem bag_frame {width : Nat} (bits tag owner : Nat) (C D : List Nat) (records : List Entry) (c : Cursor)
    (q : Nat) (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits)
    (hc : ∀ v,v∈C → v<2^bits) (hd : ∀ v,v∈D → v<2^bits) (hq : ¬Region bits tag owner q) :
    lookup (meaning (PaperVerifierWordBag.check width bits tag owner C D) c records).records q=lookup records q :=
  meaning_frame _ _ records c q (bag_writes bits tag owner C D hw ht ho hc hd) hq

theorem bag_other_row {width : Nat} (bits tag owner : Nat) (C D : List Nat) (records : List Entry) (c : Cursor)
    (tag' owner' q : Nat) (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits) (ho' : owner'<2^bits)
    (hq : q<2^bits) (hne : tag'≠tag ∨ owner'≠owner)
    (hc : ∀ v,v∈C → v<2^bits) (hd : ∀ v,v∈D → v<2^bits) :
    lookup (meaning (PaperVerifierWordBag.check width bits tag owner C D) c records).records (pack bits tag' owner' q)=
      lookup records (pack bits tag' owner' q) :=
  bag_frame bits tag owner C D records c _ hw ht ho hc hd (other_region bits tag owner tag' owner' q ho ho' hq hne)

end DynamicLexBFS.PaperVerifierCountFrames
