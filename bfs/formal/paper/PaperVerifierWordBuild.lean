module
public import PaperVerifierWordTable

@[expose] public section

namespace DynamicLexBFS.PaperVerifierWordBuild
open PaperHashBuckets PaperHashChain PaperWordKeys PaperLinearCursor PaperRequestProgram PaperRequestBind
open PaperVerifierWordTable

theorem source_bounds (L : List Nat) :
    (PaperVerifierCompare.build L).value.mass=L.length ∧
      ∀ v,(PaperVerifierCompare.build L).value.count v≤L.length := by
  induction L with
  | nil => exact ⟨rfl,fun _ => Nat.le_refl _⟩
  | cons v vs ih =>
    refine ⟨?_,?_⟩
    · simp only [PaperVerifierCompare.build,ih.1,List.length_cons]
    · intro q
      have h := ih.2 q
      have hv := ih.2 v
      by_cases he : q=v <;> simp only [PaperVerifierCompare.build,TreeBagCompare.put,he,ite_true,ite_false,List.length_cons] <;> omega

def build (width bits tag owner : Nat) : List Nat → Program width Nat
  | [] => .halt 0 64
  | v::vs => bind (build width bits tag owner vs) (fun mass =>
      bind (read width bits tag owner v) (fun old =>
        bind (write width bits tag owner v (some (old.getD 0+1))) (fun _ => .halt (mass+1) 64)))

theorem build_correct {width : Nat} (bits tag owner : Nat) (domain : Nat → Prop) (L : List Nat)
    (records : List Entry) (c : Cursor) (hw : 2*bits+3≤width) (ht : tag<8) (ho : owner<2^bits)
    (hd : ∀ q,domain q → q<2^bits) (hl : ∀ q,q∈L → domain q)
    (hz : Counts bits tag owner domain records (fun _ => 0)) (hlen : L.length<2^bits) :
    let view := meaning (build width bits tag owner L) c records
    let source := PaperVerifierCompare.build L
    view.answer=source.value.mass ∧ Counts bits tag owner domain view.records source.value.count ∧
      view.words=192*L.length+64 ∧ view.calls=2*L.length := by
  induction L generalizing c records with
  | nil => exact ⟨rfl,hz,rfl,rfl⟩
  | cons v vs ih =>
    let first := meaning (build width bits tag owner vs) c records
    let counts := (PaperVerifierCompare.build vs).value.count
    have hvd : domain v := hl v List.mem_cons_self
    have hv : v<2^bits := hd v hvd
    have ht' := ih (records:=records) (c:=c) (fun q hq => hl q (List.mem_cons_of_mem v hq)) hz (by simp only [List.length_cons] at hlen;omega)
    have hr := read_meaning (width:=width) bits tag owner v first.records first.cursor hw ht ho hv
    rw [ht'.2.1 v hvd] at hr
    let next := after first.records (action width bits tag owner v (some (counts v+1)))
    let cursor := PaperLinearPolicy.choose first.cursor first.records.length
    have hn : counts v+1<2^bits := by
      have hb := (source_bounds vs).2 v
      change (PaperVerifierCompare.build vs).value.count v+1<2^bits
      simp only [List.length_cons] at hlen
      omega
    have hm := write_counts bits tag owner v (counts v+1) domain first.records counts ht'.2.1 hw ht ho hv hd hn
    have hw' := write_meaning (width:=width) bits tag owner v (some (counts v+1)) first.records cursor
    dsimp only [first] at hr
    dsimp only [first,cursor,counts] at hw'
    simp only [build,meaning_bind,ht'.1,hr,Option.getD_some,hw',meaning]
    refine ⟨?_,hm,?_,?_⟩
    · rfl
    · change first.words+(64+(64+64))=192*(vs.length+1)+64
      have hb : first.words=192*vs.length+64 := ht'.2.2.1
      omega
    · change first.calls+(1+(1+0))=2*(vs.length+1)
      have hb : first.calls=2*vs.length := ht'.2.2.2
      omega

end DynamicLexBFS.PaperVerifierWordBuild
