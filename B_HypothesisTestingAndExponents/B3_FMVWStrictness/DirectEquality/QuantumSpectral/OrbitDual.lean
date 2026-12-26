import QuantumSpectral.StrongSquare
import QuantumSpectral.TensorTests

/-! A scalar homogeneous polynomial supporting a positive tensor test at a point. -/
namespace QuantumSpectral

open Matrix ZeroInterDuality
open scoped MatrixOrder ComplexOrder

variable {m n : ℕ}

private theorem support_vector (Z : Space m) :
    ∃ V : Space m, ‖(Vᴴ * Z).trace‖ ^ 2 = sq Z ∧
      ∀ U : Space m, ‖(Vᴴ * U).trace‖ ^ 2 ≤ sq U := by
  have nn (U : Space m) : 0 ≤ sq U :=
    (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self U).trace_nonneg).1
  rcases (nn Z).eq_or_lt with h | h
  · exact ⟨0, by simp [← h], fun U => by simpa using nn U⟩
  let a := Real.sqrt (sq Z)
  have ha : 0 < a := Real.sqrt_pos.mpr h
  have hsq : a ^ 2 = sq Z := Real.sq_sqrt h.le
  have tr : (Zᴴ * Z).trace = (sq Z : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self Z).trace_nonneg).2.symm
  have norm (U : Space m) : ‖((a⁻¹ • Z)ᴴ * U).trace‖ = a⁻¹ * ‖(Zᴴ * U).trace‖ := by
    rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, trace_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  refine ⟨a⁻¹ • Z, ?_, fun U => ?_⟩
  · rw [norm Z, tr, Complex.norm_real, Real.norm_of_nonneg h.le, ← hsq, pow_two a,
      inv_mul_cancel_left₀ ha.ne', pow_two]
  · rw [norm U]
    have upper : a⁻¹ * ‖(Zᴴ * U).trace‖ ≤ Real.sqrt (sq U) :=
      (inv_mul_le_iff₀ ha).mpr (sq_cauchy Z U)
    exact (pow_le_pow_left₀ (by positivity) upper 2).trans_eq (Real.sq_sqrt (nn U))

/-- The polynomial is chosen at the designated input and is dominated everywhere. -/
theorem trial_dual {f : Space m → ℝ} (hf : Trial m n f) (X : Space m) :
    ∃ p : Space m → ℂ, Homogeneous n p ∧ ‖p X‖ ^ 2 = f (X * Xᴴ) ∧
      ∀ Y : Space m, ‖p Y‖ ^ 2 ≤ f (Y * Yᴴ) := by
  obtain ⟨T,ht,et⟩ := hf
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ht.nonneg
  rw [Matrix.star_eq_conjTranspose] at hb
  let F (Y : Space m) := B * matTensorPow Y n
  have form (Y : Space m) : f (Y * Yᴴ) = sq (F Y) := by
    rw [et _ (posSemidef_self_mul_conjTranspose Y), expectation, hb, word_mul, ← word_adj]
    unfold F sq
    rw [conjTranspose_mul, ← Matrix.mul_assoc ((matTensorPow Y n)ᴴ * Bᴴ) B,
      Matrix.mul_assoc (matTensorPow Y n)ᴴ Bᴴ B,
      Matrix.trace_mul_cycle (matTensorPow Y n)ᴴ (Bᴴ * B) (matTensorPow Y n)]
  obtain ⟨V,hv,bd⟩ := support_vector (F X)
  refine ⟨fun Y => (Vᴴ * F Y).trace, (homogeneous_iff _).mpr ⟨Bᴴ * V,fun Y => ?_⟩,
    hv.trans (form X).symm, fun Y => (bd (F Y)).trans_eq (form Y).symm⟩
  simp only [evalWord, F, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

end QuantumSpectral
