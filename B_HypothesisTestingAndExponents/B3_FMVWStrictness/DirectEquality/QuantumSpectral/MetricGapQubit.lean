import QuantumSpectral.LengthReader

/-! Normalized qubit latitudes, including the poles. -/
noncomputable section
namespace QuantumSpectral
open Matrix
open scoped MatrixOrder ComplexOrder
variable {m : ℕ} {a b : ℝ} {X Y : Space m}

def latitude (a b : ℝ) (z : Circle) : Space 2 :=
  vecMulVec ![(a : ℂ), (b : ℂ) * (z : ℂ)] (star ![(a : ℂ), (b : ℂ) * (z : ℂ)])

theorem latitude_continuous (a b : ℝ) : Continuous (latitude a b) := by
  have coe : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [latitude, vecMulVec_apply] <;> fun_prop

private theorem latitude_phase (z : Circle) : (z : ℂ) * (starRingEnd ℂ) (z : ℂ) = 1 := by
  simp [Complex.mul_conj']

private theorem latitude_real (x : ℝ) : star (x : ℂ) = x := by
  simp [RCLike.star_def]

theorem latitude_state (h : a^2+b^2=1) (z : Circle) : latitude a b z ∈ flatStates 2 := by
  refine ⟨posSemidef_vecMulVec_self_star _,?_⟩
  have hc : (a:ℂ)^2 + (b:ℂ)^2 = 1 := by exact_mod_cast h
  simp only [latitude, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, vecMulVec_apply,
    Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul, latitude_real]
  have hz : (z:ℂ) * star (z:ℂ) = 1 := latitude_phase z
  linear_combination hc + (b:ℂ)^2 * hz

/-- A scalar square fixes the modulus of every Hermitian eigenvalue. -/
theorem traceLength_square (hh : (X-Y).IsHermitian) (hb : 0 ≤ b)
    (e : (X-Y)*(X-Y) = (b^2 : ℝ) • (1 : Space m)) :
    traceLength X Y = (m:ℝ) * b := by
  let U : Space m := hh.eigenvectorUnitary
  have hl : Uᴴ * U = 1 := hh.eigenvectorUnitary.property.1
  let D : Space m := diagonal (fun i => (hh.eigenvalues i : ℂ))
  have h : X-Y = U * D * Uᴴ := hh.spectral_theorem
  have k : D * D = (b^2 : ℝ) • (1 : Space m) := by
    have f := congrArg (fun M : Space m => Uᴴ * M * U) e
    rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hl] at f
    simp only [← Matrix.mul_assoc, hl, Matrix.one_mul] at f
    rw [Matrix.mul_assoc D Uᴴ U, hl, Matrix.mul_one,
      Matrix.mul_assoc _ Uᴴ U, hl, Matrix.mul_one] at f
    exact f
  have c (i : Fin m) : |hh.eigenvalues i| = b := by
    have q := congrArg (fun M : Space m => M i i) k
    simp only [D, diagonal_mul_diagonal, diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      Complex.real_smul, mul_one] at q
    have t : (hh.eigenvalues i)^2 = b^2 := by
      rw [pow_two]
      exact_mod_cast q
    rw [← Real.sqrt_sq_eq_abs, t, Real.sqrt_sq hb]
  rw [traceLength, dite_eq_left hh]
  simp [c]

theorem latitude_square (h : a^2+b^2=1) (z : Circle) :
    (phaseState 0 - latitude a b z) * (phaseState 0 - latitude a b z) =
    (b^2 : ℝ) • (1 : Space 2) := by
  have hc : (a:ℂ)^2 + (b:ℂ)^2 = 1 := by exact_mod_cast h
  have h0 : (phaseState 0 - latitude a b z) 0 0 = (b:ℂ)^2 := by
    simp only [Matrix.sub_apply, phaseState, latitude, vecMulVec_apply, Pi.star_apply,
      Matrix.cons_val_zero, latitude_real]
    simp
    linear_combination -hc
  have h1 : (phaseState 0 - latitude a b z) 1 1 = -(b:ℂ)^2 := by
    simp only [Matrix.sub_apply, phaseState, latitude, vecMulVec_apply, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_mul, latitude_real]
    simp
    linear_combination (b:ℂ)^2 * latitude_phase z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.reduceFinMk, h0, h1]
    <;> simp only [Matrix.sub_apply, phaseState, latitude, vecMulVec_apply, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_mul, latitude_real]
    <;> simp [Complex.real_smul]
    <;> first | ring1 | linear_combination (b:ℂ)^2 * hc + (a:ℂ)^2 * (b:ℂ)^2 * latitude_phase z

theorem latitude_length (h : a^2+b^2=1) (hb : 0 ≤ b) (z : Circle) :
    traceLength (phaseState 0) (latitude a b z) = 2*b := by
  have hh := (phase_positive 0).isHermitian.sub (latitude_state h z).1.isHermitian
  simpa using traceLength_square hh hb (latitude_square h z)

end QuantumSpectral

#print axioms QuantumSpectral.latitude
#print axioms QuantumSpectral.latitude_continuous
#print axioms QuantumSpectral.latitude_state

#print axioms QuantumSpectral.traceLength_square
#print axioms QuantumSpectral.latitude_square
#print axioms QuantumSpectral.latitude_length
