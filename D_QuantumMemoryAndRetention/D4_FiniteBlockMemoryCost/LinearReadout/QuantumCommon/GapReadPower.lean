import QuantumCommon.GapRead
import QuantumCommon.GapTensor

/-! Multiplicative bounds for measurements of tensor words. -/
namespace QuantumCommon
open Matrix BlockDiagMemory
open scoped ComplexOrder

variable {F I J : Type} [Fintype F] [DecidableEq F] [Fintype I] [Fintype J]

/-- An arbitrary joint measurement is allowed. The left and right squared
lengths enter separately, including for the empty word. -/
theorem gap_read_power_pair (n : ℕ)
    (D : J → Matrix (Fin n → F) (Fin n → F) ℂ)
    (hd : ∀ j, (D j).PosSemidef) (hs : ∑ j, D j = 1) {X : Matrix F F ℂ}
    (x y : I → F → ℂ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : X = ∑ i, (w i : ℂ) • vecMulVec (x i) (star (y i))) :
    ∑ j, ‖(D j * tensorPowerMat X n).trace‖ ≤
      ((∑ i, w i * ∑ t, ‖x i t‖ ^ 2) ^ n + (∑ i, w i * ∑ t, ‖y i t‖ ^ 2) ^ n) / 2 := by
  have hw' (r : Fin n → I) : 0 ≤ gapWordWeight w r := Finset.prod_nonneg fun _ _ => hw _
  have h := gap_read D hd hs
    (fun i : Fin n → I => fun t : Fin n → F => ∏ a, x (i a) (t a))
    (fun i : Fin n → I => fun t : Fin n → F => ∏ a, y (i a) (t a))
    (gapWordWeight w) hw' (gap_tensor_decomp hx n)
  rwa [gap_tensor_square w x, gap_tensor_square w y] at h

/-- Equal total squared lengths give a single power as the bound. -/
theorem gap_read_power (n : ℕ)
    (D : J → Matrix (Fin n → F) (Fin n → F) ℂ)
    (hd : ∀ j, (D j).PosSemidef) (hs : ∑ j, D j = 1) {X : Matrix F F ℂ}
    (x y : I → F → ℂ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : X = ∑ i, (w i : ℂ) • vecMulVec (x i) (star (y i))) {A : ℝ}
    (h1 : ∑ i, w i * (∑ t, ‖x i t‖ ^ 2) = A)
    (h2 : ∑ i, w i * (∑ t, ‖y i t‖ ^ 2) = A) :
    ∑ j, ‖(D j * tensorPowerMat X n).trace‖ ≤ A ^ n := by
  refine (gap_read_power_pair n D hd hs x y w hw hx).trans_eq ?_
  rw [h1, h2]
  ring

end QuantumCommon
