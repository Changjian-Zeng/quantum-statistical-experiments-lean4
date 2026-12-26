import QuantumSpectral.TensorMomentContract

/-! Unit balls stated using the norm itself, with a separate left endpoint. -/
namespace QuantumSpectral
open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder
variable {d : ℕ} {p h : ℝ} {X Y B : Space d}

theorem moment_norm_pow_iff (Y : Space d) (hp : 0 < p) :
    schattenNorm Y p ≤ 1 ↔ schattenNormPow Y p ≤ 1 := by
  unfold schattenNorm
  constructor
  · intro e
    exact le_of_not_gt (fun a => (Real.one_lt_rpow a (one_div_pos.mpr hp)).not_ge e)
  exact fun a => Real.rpow_le_one (schattenNormPow_nonneg _ _) a (one_div_pos.mpr hp).le

theorem moment_norm_iff (Y : Space d) (hp : 0 < p) :
    schattenNorm Y (2*p) ≤ 1 ↔ (matPosRpow (Y*Yᴴ) p).trace.re ≤ 1 := by
  rw [moment_norm_pow_iff _ (by positivity),moment_schatten Y hp]

theorem moment_hs_iff (X : Space d) :
    schattenNorm X 2 ≤ 1 ↔ sq X ≤ 1 := by
  have u := moment_norm_iff X (show (0:ℝ) < 1 from zero_lt_one)
  rw [mul_one,matPosRpow_one_eq_self (isPSD_mul_conjTranspose X),Matrix.trace_mul_comm] at u
  exact u

theorem moment_interior_iff (Y : Space d) (hr : h < 1) :
    schattenNorm Y (2 / (1-h)) ≤ 1 ↔
      (matPosRpow (Y*Yᴴ) (1 / (1-h))).trace.re ≤ 1 := by
  rw [show (2:ℝ)/(1-h) = 2 * (1/(1-h)) by ring]
  exact moment_norm_iff Y (one_div_pos.mpr (sub_pos.mpr hr))

theorem moment_zero_support_obstruction :
    schattenNorm (1 : Space 1) 2 ≤ 1 ∧
    ¬ ∃ Y : Space 1, (1 : Space 1) = matPosRpow (0 : Space 1) 0 * Y := by
  refine ⟨(moment_hs_iff _).mpr (by simp [sq]),?_⟩
  have e : matPosRpow (0 : Space 1) 0 = 0 := by
    have u : (1 : Space 1)ᴴ * 1 = 1 := by simp
    have v : (1 : Space 1) * (1 : Space 1)ᴴ = 1 := by simp
    rw [matPosRpow_eq_of_unitary_diag (isPSD_zero 1).1 u v (fun _ => 0) (by simp) 0]
    simp
  rintro ⟨Y,k⟩
  rw [e,Matrix.zero_mul] at k
  exact one_ne_zero k

end QuantumSpectral

#print axioms QuantumSpectral.moment_norm_pow_iff
#print axioms QuantumSpectral.moment_norm_iff
#print axioms QuantumSpectral.moment_hs_iff
#print axioms QuantumSpectral.moment_interior_iff
#print axioms QuantumSpectral.moment_zero_support_obstruction
