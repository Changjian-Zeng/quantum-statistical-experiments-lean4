import MaskHigh

noncomputable section
namespace RowMask
open QuantumCommon RowLists ListSpectrum RowSpectrum RowCompare Real
open scoped Classical
set_option maxHeartbeats 2400000
variable {T J : Type} [Fintype J] {X : Table T} {F : RowCompare.System X → ℝ}

variable [Fintype T]

theorem low_character (hx : shared X) (F : RowCompare.System X → ℝ)
    (pos : ∀ A, 0 < F A) (unit : F 1 = 1)
    (mul : ∀ A B, F (A*B) = F A * F B) (sum : ∀ A B, F (A+B) = F A + F B)
    (mono : ∀ A B, reaches A B → F B ≤ F A)
    (_lt : F (lift X X (domain_origin hx)) < 1) :
    ∃ m : Mask T, upward X m.C ∧ ∀ Y (hy : Y ∈ domain X),
      F (lift X Y hy) = low m Y :=
  Character.low_complete ⟨⟨unit,sum⟩,pos,mul⟩ mono

theorem high_character (hx : shared X) (F : RowCompare.System X → ℝ)
    (pos : ∀ A, 0 < F A) (unit : F 1 = 1)
    (mul : ∀ A B, F (A*B) = F A * F B) (sum : ∀ A B, F (A+B) = F A + F B)
    (mono : ∀ A B, reaches A B → F A ≤ F B)
    (lt : 1 < F (lift X X (domain_origin hx))) :
    ∃ (i : T) (w : Weights T) (q : ℝ), admits i w X ∧ w.w i = 0 ∧ 0 < q ∧
      ∀ Y (hy : Y ∈ domain X), F (lift X Y hy) = high i w q Y :=
  Character.high_complete ⟨⟨unit,sum⟩,pos,mul⟩ mono hx lt

end RowMask

#print axioms RowMask.Character.value_mul
#print axioms RowMask.Character.scalar_eq
#print axioms RowMask.Character.least
#print axioms RowMask.low_character
#print axioms RowMask.high_character
