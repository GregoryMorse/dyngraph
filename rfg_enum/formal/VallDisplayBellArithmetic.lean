module
public import VallDisplayReturnCoefficients

@[expose] public section

/-! Bell-cell and composition arithmetic for the ten manuscript values.
The all-order evaluator and graph identities remain the verified native
system; these finite arrays only certify the displayed coefficients. -/
namespace ReducibleFlow.Formal

def vallDisplayBlocks : IntegerSeries :=
  fun n => ([0, 1, 4, 81, 2800, 137025, 8667936, 672150829, 61709208800, 6544722607713] : List Int).getD n 0

def vallDisplayBell (n k : Nat) : Int :=
  ((([[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 4, 1, 0, 0, 0, 0, 0, 0, 0], [0, 81, 12, 1, 0, 0, 0, 0, 0, 0], [0, 2800, 372, 24, 1, 0, 0, 0, 0, 0], [0, 137025, 17240, 1050, 40, 1, 0, 0, 0, 0], [0, 8667936, 1055760, 62400, 2340, 60, 1, 0, 0, 0], [0, 672150829, 80123652, 4648875, 172760, 4515, 84, 1, 0, 0], [0, 61709208800, 7243960864, 415043328, 15330000, 404320, 7896, 112, 1, 0], [0, 6544722607713, 759491655120, 43118820612, 1585576944, 42029190, 841680, 12852, 144, 1]] : List (List Int)).getD n []).getD k 0)

def vallDisplayRootedValues : IntegerSeries :=
  fun n => ([1, 1, 11, 262, 9789, 500916, 32615491, 2580756032, 240495307065, 25800274705420] : List Int).getD n 0

theorem vall_display_bell_boundaries :
    (∀ k : Fin 10, vallDisplayBell 0 k.val = if k.val = 0 then 1 else 0) ∧
    (∀ n : Fin 10, vallDisplayBell n.val 0 = if n.val = 0 then 1 else 0) := by
  decide +kernel

theorem vall_display_bell_arithmetic (n k : Fin 9) :
    vallDisplayBell (n.val + 1) (k.val + 1) =
      ((List.finRange (n.val + 1)).map (fun i =>
        (Binomial n.val i.val : Int) * vallDisplayBlocks (i.val + 1) *
          vallDisplayBell (n.val - i.val) k.val)).sum := by
  have checked : ∀ a b : Fin 9,
      vallDisplayBell (a.val + 1) (b.val + 1) =
        ((List.finRange (a.val + 1)).map (fun i =>
          (Binomial a.val i.val : Int) * vallDisplayBlocks (i.val + 1) *
            vallDisplayBell (a.val - i.val) b.val)).sum := by
    decide +kernel
  exact checked n k

theorem vall_display_block_arithmetic (n : Fin 9) :
    vallDisplayBlocks (n.val + 1) = (n.val + 1 : Nat) *
      ((List.finRange (n.val + 1)).map (fun b => vallDisplayBell n.val b.val *
        (vallDisplayFlat b.val + vallDisplayReturnQuotient b.val))).sum := by
  have checked : ∀ a : Fin 9,
      vallDisplayBlocks (a.val + 1) = (a.val + 1 : Nat) *
        ((List.finRange (a.val + 1)).map (fun b => vallDisplayBell a.val b.val *
          (vallDisplayFlat b.val + vallDisplayReturnQuotient b.val))).sum := by
    decide +kernel
  exact checked n

theorem vall_display_composition_arithmetic (n : Fin 10) :
    vallDisplayRootedValues n.val = ((List.finRange (n.val + 1)).map
      (fun b => vallDisplayBell n.val b.val * vallDisplayFlat b.val)).sum := by
  have checked : ∀ a : Fin 10,
      vallDisplayRootedValues a.val = ((List.finRange (a.val + 1)).map
        (fun b => vallDisplayBell a.val b.val * vallDisplayFlat b.val)).sum := by
    decide +kernel
  exact checked n

end ReducibleFlow.Formal

