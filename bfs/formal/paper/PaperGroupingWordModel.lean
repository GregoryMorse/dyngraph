module
public import PaperGroupingArena

@[expose] public section

namespace DynamicLexBFS.PaperGroupingWordModel
open PaperHashBuckets PaperHashChain PaperWordKeys PaperWordStore PaperLinearCursor
open PaperRequestProgram PaperRequestBind PaperIndexedWordFrame PaperGroupingArena

def headKey (width bits cell : Nat) := key width bits 8 0 cell
def action (width bits cell : Nat) (head : Option Nat) := edit width (headKey width bits cell) head
def Protected (bits q : Nat) : Prop :=
  ∃ tag owner field,tag≠8 ∧ owner<2^bits ∧ field<2^bits ∧ q=pack bits tag owner field
def Frame (bits : Nat) (before after : List Entry) := Keeps (Protected bits) before after

structure Rep (bits : Nat) (domain : List Nat) (records : List Entry) (arena : Arena) (s : FringeGrouping.State Nat) : Prop where
  keys : arena.keys=s.keys
  seen : ∀ k,k∈domain → s.seen k=(lookup records (pack bits 8 0 k)).isSome
  bucket : ∀ k,k∈domain → Chain arena.heap arena.next (lookup records (pack bits 8 0 k)) (s.bucket k)
  closed : Closed bits arena

theorem head_key_value {width : Nat} (bits cell : Nat) (hw : 2*bits+4≤width) (hc : cell<2^bits) :
    (headKey width bits cell).val=pack bits 8 0 cell :=
  key_value width 4 bits 8 0 cell (by decide) (Nat.two_pow_pos bits) hc hw

theorem edit_frame {width : Nat} (bits cell : Nat) (head : Option Nat) (records : List Entry)
    (hw : 2*bits+4≤width) (hc : cell<2^bits) (hv : ∀ n,head=some n → n<2^width) :
    Frame bits records (after records (action width bits cell head)) := by
  rintro q ⟨tag,owner,field,ht,ho,hf,he⟩
  rw [action,edit_lookup records (headKey width bits cell) head hv q,head_key_value bits cell hw hc]
  apply update_other
  rw [he]
  exact pack_tag_ne bits tag owner field 8 0 cell ho hf (Nat.two_pow_pos bits) hc ht

theorem machine_frame (bits : Nat) (before after : List Entry) (state : CertificateMachine.State Nat)
    (hm : PaperMachineWord.Rep bits before state) (hf : Frame bits before after) (hsize : 7<2^bits) :
    PaperMachineWord.Rep bits after state := by
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_,?_⟩
  · intro dir v hv
    rw [hf _ ⟨PaperIndexedWordModel.tag dir,1,v,by cases dir <;> decide,by omega,hv,rfl⟩]
    exact hm.partition.members.links dir v hv
  · intro v hv
    rw [hf _ ⟨6,0,v,by decide,Nat.two_pow_pos bits,hv,rfl⟩]
    exact hm.partition.members.owner v hv
  · intro dir v hv
    rw [hf _ ⟨PaperIndexedWordModel.tag dir,0,v,by cases dir <;> decide,Nat.two_pow_pos bits,hv,rfl⟩]
    exact hm.partition.outer dir v hv
  · intro i f hi hfield
    rw [hf _ ⟨7,i,f,by decide,hi,by omega,rfl⟩]
    exact hm.certificate i f hi hfield
  · intro cell hc
    rw [hf _ ⟨7,cell,7,by decide,hc,hsize,rfl⟩]
    exact hm.map cell hc

def reset (width bits : Nat) : List (Nat × Nat) → Program width Unit
  | [] => .halt () 64
  | z::zs => .ask (action width bits z.2 none) 64 (fun _ => reset width bits zs)

theorem reset_counts (width bits : Nat) (xs : List (Nat × Nat)) (records : List Entry) (c : Cursor) :
    (meaning (reset width bits xs) c records).words=64*(xs.length+1) ∧
    (meaning (reset width bits xs) c records).calls=xs.length := by
  induction xs generalizing records c with
  | nil => exact ⟨rfl,rfl⟩
  | cons z zs ih =>
    have ht := ih (after records (action width bits z.2 none)) (PaperLinearPolicy.choose c (after records (action width bits z.2 none)).length)
    simp only [reset,meaning,List.length_cons]
    constructor <;> omega

theorem reset_lookup {width : Nat} (bits : Nat) (xs : List (Nat × Nat)) (records : List Entry) (c : Cursor)
    (hw : 2*bits+4≤width) (hb : ∀ z,z∈xs → z.2<2^bits) (k : Nat) (hk : k<2^bits) :
    lookup (meaning (reset width bits xs) c records).records (pack bits 8 0 k)=
      if k∈xs.map Prod.snd then none else lookup records (pack bits 8 0 k) := by
  induction xs generalizing records c with
  | nil => simp only [reset,meaning,List.map_nil,List.not_mem_nil,ite_false]
  | cons z zs ih =>
    change lookup (meaning (reset width bits zs) _ (after records (action width bits z.2 none))).records _=_
    rw [ih _ _ (fun q hq => hb q (List.mem_cons_of_mem _ hq))]
    rw [action,edit_lookup records (headKey width bits z.2) none (by intro n he;cases he),head_key_value bits z.2 hw (hb z List.mem_cons_self)]
    by_cases he : k=z.2
    · subst k
      simp only [update,ite_true,List.map_cons,List.mem_cons_self] <;> split <;> rfl
    · have hn : pack bits 8 0 k≠pack bits 8 0 z.2 := by
        intro h
        exact he (pack_injective bits 8 0 k 8 0 z.2 (Nat.two_pow_pos bits) hk (Nat.two_pow_pos bits) (hb z List.mem_cons_self) h).2.2
      simp only [update,ite_eq_right hn,List.map_cons,List.mem_cons,he,false_or]

theorem reset_frame {width : Nat} (bits : Nat) (xs : List (Nat × Nat)) (records : List Entry) (c : Cursor)
    (hw : 2*bits+4≤width) (hb : ∀ z,z∈xs → z.2<2^bits) :
    Frame bits records (meaning (reset width bits xs) c records).records := by
  induction xs generalizing records c with
  | nil => exact keeps_refl _ _
  | cons z zs ih =>
    have hf := edit_frame bits z.2 none records hw (hb z List.mem_cons_self) (by intro n he;cases he)
    have ht := ih (after records (action width bits z.2 none)) (PaperLinearPolicy.choose c (after records (action width bits z.2 none)).length)
      (fun q hq => hb q (List.mem_cons_of_mem _ hq))
    exact keeps_trans _ _ _ _ hf ht

theorem reset_rep {width : Nat} (bits : Nat) (xs : List (Nat × Nat)) (records : List Entry) (c : Cursor)
    (hw : 2*bits+4≤width) (hb : ∀ z,z∈xs → z.2<2^bits) :
    Rep bits (xs.map Prod.snd) (meaning (reset width bits xs) c records).records empty FringeGrouping.empty := by
  refine ⟨rfl,?_,?_,empty_closed bits⟩
  · intro k hk
    have hb' : k<2^bits := by obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hk;exact hb z hz
    rw [reset_lookup bits xs records c hw hb k hb',ite_eq_left hk]
    rfl
  · intro k hk
    have hb' : k<2^bits := by obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hk;exact hb z hz
    rw [reset_lookup bits xs records c hw hb k hb',ite_eq_left hk]
    exact .nil 0

def push (width bits : Nat) (arena : Arena) (z : Nat × Nat) : Program width Arena :=
  .ask (.get (headKey width bits z.2)) 64 (fun head =>
    .ask (action width bits z.2 (some arena.next)) 64 (fun _ => .halt (pushed arena z.1 z.2 head) 64))

theorem push_rep {width : Nat} (bits : Nat) (domain : List Nat) (records : List Entry) (arena : Arena)
    (s : FringeGrouping.State Nat) (z : Nat × Nat) (hm : Rep bits domain records arena s)
    (hd : ∀ k,k∈domain → k<2^bits)
    (hw : 2*bits+4≤width) (hz : z.2∈domain) (hc : z.2<2^bits) (hv : z.1<2^bits) (hn : arena.next<2^bits) :
    Rep bits domain (after records (action width bits z.2 (some arena.next)))
      (pushed arena z.1 z.2 (lookup records (pack bits 8 0 z.2))) (FringeGrouping.add s z) := by
  have hword : arena.next<2^width := Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide : 1≤2) (by omega : bits≤width))
  have hlookup : ∀ k,k<2^bits → lookup (after records (action width bits z.2 (some arena.next))) (pack bits 8 0 k)=
      if k=z.2 then some arena.next else lookup records (pack bits 8 0 k) := by
    intro k hk
    rw [action,edit_lookup records (headKey width bits z.2) (some arena.next) (by intro n he;cases he;exact hword),head_key_value bits z.2 hw hc]
    by_cases he : k=z.2
    · subst k;simp only [update,ite_true]
    · have hnkey : pack bits 8 0 k≠pack bits 8 0 z.2 := by
        intro heq
        exact he (pack_injective bits 8 0 k 8 0 z.2 (Nat.two_pow_pos bits) hk (Nat.two_pow_pos bits) hc heq).2.2
      simp only [update,ite_eq_right hnkey,ite_eq_right he]
  refine ⟨?_,?_,?_,pushed_closed bits arena z.1 z.2 _ hm.closed hv (chain_head (hm.bucket z.2 hz))⟩
  · change (if (lookup records (pack bits 8 0 z.2)).isSome then arena.keys else z.2::arena.keys)=
      (if s.seen z.2 then s.keys else z.2::s.keys)
    rw [←hm.seen z.2 hz,hm.keys]
  · intro k hk
    rw [hlookup k (hd k hk)]
    by_cases he : k=z.2
    · simp only [FringeGrouping.add,he,ite_true,Option.isSome_some]
    · simp only [FringeGrouping.add,ite_eq_right he]
      exact hm.seen k hk
  · intro k hk
    rw [hlookup k (hd k hk)]
    by_cases he : k=z.2
    · subst k
      simp only [FringeGrouping.add,ite_true]
      exact pushed_chain arena z.1 z.2 _ _ (hm.bucket z.2 hz)
    · simp only [FringeGrouping.add,ite_eq_right he]
      exact chain_mono (chain_fresh (hm.bucket k hk) (Nat.le_refl _) _) (by change arena.next≤arena.next+1;omega)

end DynamicLexBFS.PaperGroupingWordModel
