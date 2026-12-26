import QuantumCommon.SpinImageRotate
import QuantumCommon.RiskTensor

/-! Diagonal filters on the two-dimensional factor and its symmetric powers. -/
noncomputable section
namespace QuantumCommon
open Matrix BlockDiagMemory Real
open scoped ComplexOrder MatrixOrder

def targetD (A : ℝ) (h : ℕ) : Matrix (Fin (h+1)) (Fin (h+1)) ℂ :=
  diagonal fun i => (exp (-A * i.val) : ℂ)

def targetFilter (c s A B : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  targetD A 1 * spinBits c s * targetD B 1

private theorem power_filter (A : ℝ) (h : ℕ) :
    tensorPowerMat (targetD A 1) h =
      diagonal (fun x : Fin h → Fin 2 => (exp (-A * spinCount x) : ℂ)) := by
  ext x y
  rw [tensorPowerMat_apply, Matrix.diagonal_apply]
  by_cases he : x = y
  · subst y
    rw [ite_eq_left rfl]
    have hf (t : Fin h) : targetD A 1 (x t) (x t) = if x t = 1 then (exp (-A) : ℂ) else 1 := by
      generalize x t = a
      fin_cases a <;> simp [targetD]
    simp_rw [hf]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one,
      mul_comm (-A), Real.exp_nat_mul, Complex.ofReal_pow]
    rfl
  · rw [ite_eq_right he]
    obtain ⟨t, ht⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [targetD, ht])

theorem target_filter_diag (A : ℝ) (h : ℕ) :
    spinSym (targetD A 1) h = targetD A h := by
  have he : tensorPowerMat (targetD A 1) h * spinLift h = spinLift h * targetD A h := by
    rw [power_filter]
    ext x i
    by_cases hi : i.val = spinCount x <;> simp [targetD, spinLift, hi, mul_comm]
  rw [spinSym, Matrix.mul_assoc, he, ← Matrix.mul_assoc, spin_lift_unit, Matrix.one_mul]

theorem target_filter_sym (c s A B : ℝ) (h : ℕ) :
    spinSym (targetFilter c s A B) h = targetD A h * spinMatrix c s h * targetD B h := by
  rw [targetFilter, spin_sym_mul, spin_sym_mul, spin_sym_bits, target_filter_diag,
    target_filter_diag]

private theorem power_scale (r : ℂ) (h : ℕ) :
    tensorPowerMat (r • (1 : Matrix (Fin 2) (Fin 2) ℂ)) h =
      r^h • (1 : Matrix (Fin h → Fin 2) (Fin h → Fin 2) ℂ) := by
  have he : tensorPowerMat (r • (1 : Matrix (Fin 2) (Fin 2) ℂ)) h =
      r^h • tensorPowerMat (1 : Matrix (Fin 2) (Fin 2) ℂ) h := by
    ext i j
    simp only [tensorPowerMat_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [he, tensorPowerMat_one]

theorem target_filter_order {K : Matrix (Fin 2) (Fin 2) ℂ} {E : ℝ} (h : ℕ)
    (hk : Kᴴ * K ≤ (exp (-2*E) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    (spinSym K h)ᴴ * spinSym K h ≤
      (exp (-2*E*h) : ℂ) • (1 : Matrix (Fin (h+1)) (Fin (h+1)) ℂ) := by
  have hh := risk_tensor_mono (Matrix.posSemidef_conjTranspose_mul_self K) hk h
  rw [power_scale] at hh
  have hp := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hh)).conjTranspose_mul_mul_same
    (spinLift h)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    spin_lift_unit] at hp
  rw [spin_sym_star, ← spin_sym_mul, spinSym, mul_comm (-2*E), exp_nat_mul, Complex.ofReal_pow]
  exact sub_nonneg.mp hp.nonneg

end QuantumCommon
