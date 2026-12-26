import SchattenCycle

noncomputable section
namespace MultipleDecisions
open Matrix Real ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {d : ℕ}

theorem tensor_positive {P : Mat (Fin d)} (hp : IsPSD P) (n : ℕ) :
    IsPSD (matTensorPow P n) := by
  induction n with
  | zero => exact isPSD_one _
  | succ n ih => exact ih.matTensor hp

theorem positive_power_unit (d : ℕ) (s : ℝ) : matPosRpow (1 : Mat (Fin d)) s = 1 := by
  have hu : (1 : Mat (Fin d))ᴴ * 1 = 1 := by simp
  have hv : (1 : Mat (Fin d)) * (1 : Mat (Fin d))ᴴ = 1 := by simp
  have he : (1 : Mat (Fin d)) = 1 * diagonal (fun _ => ((1 : ℝ) : ℂ)) * (1 : Mat (Fin d))ᴴ := by
    simp
  rw [matPosRpow_eq_of_unitary_diag isHermitian_one hu hv (fun _ => 1) he]
  simp

theorem square_tensor {P Q : Mat (Fin d)} (hp : IsPSD P) (hq : IsPSD Q)
    (n : ℕ) (s : ℝ) :
    squarePower (matTensorPow P n) (matTensorPow Q n) s = (squarePower P Q s)^n := by
  induction n with
  | zero =>
    rw [matTensorPow,matTensorPow,pow_zero,squarePower,positive_power_unit,positive_power_unit]
    simp
  | succ n ih =>
    have ha := tensor_positive hp n
    have hb := tensor_positive hq n
    rw [pow_succ (squarePower P Q s),← ih,square_as_fourth (tensor_positive hp (n+1)).1
      (tensor_positive hq (n+1)).1,square_as_fourth ha.1 hb.1,square_as_fourth hp.1 hq.1,
      matTensorPow,matTensorPow]
    erw [matPosRpow_matTensor ha hp,matPosRpow_matTensor hb hq,
      matTensor_mul,schattenNormPow_matTensor]

theorem square_fold_tensor {n : ℕ} (C : StarSubalgCompression (symSubalg d n))
    {P Q : Mat (Fin d)} (hp : P.PosSemidef) (hq : Q.PosSemidef)
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    squarePower (C.compress.apply (matTensorPow P n)) (C.compress.apply (matTensorPow Q n)) s =
      (squarePower P Q s)^n := by
  have hP := spectral_positive hp
  have hQ := spectral_positive hq
  rw [square_compression C (matTensorPow_mem_symSubalg _ _) (matTensorPow_mem_symSubalg _ _)
    (tensor_positive hP n) (tensor_positive hQ n) hs ht,square_tensor hP hQ]

end MultipleDecisions
