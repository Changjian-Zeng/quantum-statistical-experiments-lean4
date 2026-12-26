import arc.UsePower

noncomputable section
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {D X Y S : Space d}


theorem reg_scalar (x h : ℝ) (hx : 0 ≤ x) :
    (if 0 < (if 0 < x then x ^ (-1:ℝ) else 0) - 1 then
      ((if 0 < x then x ^ (-1:ℝ) else 0)-1)^h else 0)*x =
      (if 0 < x then x ^ (1-h) else 0) *
      (if 0 < 1-x then (1-x)^h else 0) := by
  rcases hx.eq_or_lt with z|p
  · simp [← z]
  simp only [p, ↓reduceIte, Real.rpow_neg_one]
  rw [show x⁻¹ - 1 = (1-x)/x by field_simp]
  by_cases k : 0 < 1-x
  · simp only [k,div_pos k p,↓reduceIte,Real.div_rpow k.le p.le,Real.rpow_sub p,Real.rpow_one]
    ring
  simp [k, not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt k) p.le)]


theorem reg_diag (pd : D.PosSemidef) (h : ℝ) :
    matPosRpow (matPosRpow D (-1) - 1) h * D =
    matPosRpow D (1-h) * matPosRpow (1-D) h := by
  let U : Space d := pd.isHermitian.eigenvectorUnitary
  let v := pd.isHermitian.eigenvalues
  have hu : Uᴴ * U = 1 := unitary_conjTranspose_mul pd.isHermitian.eigenvectorUnitary
  have hv : U * Uᴴ = 1 := unitary_mul_conjTranspose pd.isHermitian.eigenvectorUnitary
  have hd : D = U * diagonal (fun i => (v i : ℂ)) * Uᴴ := isHermitian_spectral_eq pd.isHermitian
  let w := fun i => if 0 < v i then (v i)^(-1:ℝ) else (0:ℝ)
  have hu1 : U * diagonal (fun _ => (1:ℂ)) * Uᴴ = 1 := by
    simpa only [diagonal_one, Matrix.mul_one] using hv
  have f : matPosRpow D (-1) - 1 =
      U * diagonal (fun i => ((w i - 1:ℝ) : ℂ)) * Uᴴ := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
    rw [← Matrix.diagonal_sub, Matrix.mul_sub, Matrix.sub_mul, hu1,
      matPosRpow_eq_of_unitary_diag pd.isHermitian hu hv v hd]
  have g : 1-D = U * diagonal (fun i => ((1-v i:ℝ) : ℂ)) * Uᴴ := by
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
    rw [← Matrix.diagonal_sub, Matrix.mul_sub, Matrix.sub_mul, hu1, hd]
  have pf := (isPSD_matPosRpow pd.isHermitian (-1)).1.sub Matrix.isHermitian_one
  have pg := Matrix.isHermitian_one.sub pd.isHermitian
  rw [matPosRpow_eq_of_unitary_diag pf hu hv (fun i => w i - 1) f,
    matPosRpow_eq_of_unitary_diag pg hu hv (fun i => 1-v i) g,
    matPosRpow_eq_of_unitary_diag pd.isHermitian hu hv v hd,hd]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul, ← Matrix.mul_assoc Uᴴ U, hu, Matrix.one_mul]
  rw [← Matrix.mul_assoc (diagonal _), ← Matrix.mul_assoc (diagonal _),
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 3
  funext i
  simp only [← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (reg_scalar (v i) h (pd.eigenvalues_nonneg _))

end QuantumSpectral
#print axioms QuantumSpectral.reg_scalar
#print axioms QuantumSpectral.reg_diag

