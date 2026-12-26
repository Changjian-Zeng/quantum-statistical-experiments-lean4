import QuantumCommon.Core

/-! A single input effect for a family of weighted output projections. -/
noncomputable section
namespace QuantumCommon
open Matrix
open scoped ComplexOrder MatrixOrder

variable {F Y S : Type} [Fintype F] [Fintype Y] [Fintype S]
    (V : S → Matrix Y F ℂ) (P : S → Matrix Y Y ℂ) (g : S → ℝ)

def wavePull : Matrix F F ℂ :=
  ∑ s, (g s : ℂ) • ((V s)ᴴ * P s * V s)

omit [Fintype F] in
theorem wave_pull [DecidableEq F] (hv : ∑ s, (V s)ᴴ * V s = 1)
    (hp : ∀ s, (P s).IsHermitian) (hi : ∀ s, P s * P s = P s)
    (hg : ∀ s, g s ∈ Set.Icc (0:ℝ) 1) :
    (wavePull V P g).PosSemidef ∧ wavePull V P g ≤ 1 := by
  classical
  have hP (s : S) : (P s).PosSemidef := by
    simpa only [(hp s).eq, hi s] using Matrix.posSemidef_conjTranspose_mul_self (P s)
  constructor
  · apply Matrix.posSemidef_sum
    intro s _
    exact ((hP s).conjTranspose_mul_mul_same (V s)).smul
      (show (0:ℂ) ≤ (g s : ℂ) by exact_mod_cast (hg s).1)
  · rw [← hv, wavePull]
    refine Finset.sum_le_sum fun s _ => ?_
    have ht := Matrix.posSemidef_conjTranspose_mul_self (1 - P s)
    rw [conjTranspose_sub, conjTranspose_one, (hp s).eq, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hi, sub_self, sub_zero] at ht
    have h := ht.add ((hP s).smul
      (show (0:ℂ) ≤ 1 - (g s : ℂ) from sub_nonneg.mpr (by exact_mod_cast (hg s).2)))
    rw [sub_smul, one_smul, sub_add_sub_cancel] at h
    have hc := h.conjTranspose_mul_mul_same (V s)
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul] at hc
    exact sub_nonneg.mp hc.nonneg

theorem wave_pull_trace (Z : Matrix F F ℂ) :
    (wavePull V P g * Z).trace.re =
      ∑ s, g s * (P s * (V s * Z * (V s)ᴴ)).trace.re := by
  rw [wavePull, Matrix.sum_mul, trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.trace_mul_comm (V s)ᴴ, Matrix.mul_assoc]

end QuantumCommon
